import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s41260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816751) (lf 57349) (lf 57349)) (node (lf 12550660251) (lf 1080943082922541072) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021037) (lf 1071979317867429924) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 1044926383753330726) (lf 1843297) (lf 1843297))) (node (node (lf 40134926016521) (lf 3195173) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766215) (lf 13690830876) (lf 11342766215) (lf 11342766215)) (node (lf 7047028745) (lf 1098994320709419076) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 9002812838871671652388) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 3539291) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15906349229) (lf 7527172400960118521908) (lf 15906349229) (lf 15906349229)) (node (lf 7583948873) (lf 8707529812508821061644) (lf 7583948873) (lf 7583948873)) (node (lf 9298226494919463764140) (lf 9003074055346641010738) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371454885892) (lf 116559171977244) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996995733) (lf 1004384090159480844) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385289) (lf 8707601871202370748430) (lf 5973385289) (lf 5973385289)) (lf 134705544077493))) (node (node (node (lf 1597579) (lf 3195139) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 112159850332176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 950363986388828202) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 882803394237464626) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325701) (lf 3375405) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 102265185058846) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181295691) (lf 8707529810309797806088) (lf 7181295691) (lf 7181295691)) (node (lf 16175145161) (lf 8707745998485074772004) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124972175) (lf 3260777) (lf 113810124972175) (lf 113810124972175)) (node (lf 1958031) (lf 139651399532616) (lf 1958031) (lf 1958031)) (node (lf 12396644405983100600336) (lf 7010501415318493364236) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17114718439) (lf 1071984267280367720) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080579607) (lf 12080930868) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 1062972117002059788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 801728704534691860) (lf 761883) (lf 761883)) (lf 2007225))) (node (node (node (lf 10000343173) (lf 3244301) (lf 10000343173) (lf 10000343173)) (node (lf 123156108132496) (lf 918817891967795224) (lf 123156108132496) (lf 123156108132496)) (node (lf 112713432342661) (lf 1044951123972915250) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 134153036365940) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033271307) (lf 3522875) (lf 5033271307) (lf 5033271307)) (node (lf 8560118005452542083208) (lf 112161460944936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 846766899026231304) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1044938478783889446) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3309941) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 846774595876175884) (lf 119311307415701) (lf 119311307415701)) (lf 1974509)) (node (node (lf 10330573028832560988168) (lf 14227767331) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639465) (lf 116011094409236) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 6789167512429386874900) (lf 1728715) (lf 1728715)) (lf 16980598971))) (node (node (node (lf 10134560903) (lf 3408153) (lf 10134560903) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 131951596797976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912860231) (lf 1098994319904112696) (lf 6912860231) (lf 6912860231)) (node (lf 9003074085041038983332) (lf 8707610890496253411364) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 3244369) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 131952938975276) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 8560117987306438590472) (lf 7449731143) (lf 7449731143)) (node (lf 110016824868412175078228012) (lf 1071960076816597034) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 8855446073854818779212) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 8781713105571002810380) (lf 1827033) (lf 1827033)) (lf 13724904574675183108148)) (node (node (lf 6789122479188201341064) (lf 918844288233209928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559979) (lf 129756533358700) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369885) (lf 747687708834709540) (lf 8389369885) (lf 8389369885)) (lf 16980598973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089213) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 7527028265980833103888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 138551150198964) (lf 1004396186532397094) (lf 138551150198964) (lf 138551150198964)) (node (lf 1013431976714764448) (lf 801734202898137130) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 79791760605864921497911300) (lf 3326245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 16107044892) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 1099008066416705644) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 8560118002699601379364) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 113262180548666) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583948817) (lf 801728703997820940) (lf 7583948817) (lf 7583948817)) (node (lf 69826572574823) (lf 1062952878501363768) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 138551552344092) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 1004396184787566604) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 846770197963816974) (lf 5973286937) (lf 5973286937)) (lf 974951))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 105014166282383) (lf 131951059927056) (lf 105014166282383) (lf 105014166282383)) (node (lf 614467) (lf 1062965521945559082) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1098976176351641650) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3227955) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335497) (lf 116558836432926) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980235) (lf 801728703729385480) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 9003074047650059616292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892706443) (lf 3195245) (lf 13892706443) (lf 13892706443)) (node (lf 16040583335) (lf 131955086458956) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 8781388846397831544844) (lf 1745107) (lf 1745107)) (lf 1974385)) (node (node (lf 10268893331) (lf 12482797626) (lf 10268893331) (lf 10268893331)) (node (lf 4228325427) (lf 122606285078542) (lf 4228325427) (lf 4228325427)) (node (lf 614427) (lf 882793497827508244) (lf 614427) (lf 614427)) (lf 1908921))) (node (node (node (lf 11074117765) (lf 3211535) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 7822176175558769311768) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 1099000916571226162) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1044942876427747396) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 131952670539816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871693) (lf 6567788562548890320904) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 6789203553321033809962) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 3187075) (lf 10805715087) (lf 10805715087)) (node (lf 63225878437907) (lf 139654083887216) (lf 63225878437907) (lf 63225878437907)) (node (lf 9003002018649834406084) (lf 7231952416195958210572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577896691)) (node (node (lf 101715094462613) (lf 15033172003) (lf 101715094462613) (lf 101715094462613)) (node (lf 1405154423310975000) (lf 1062972117538930708) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1663131) (lf 8707664924895688933396) (lf 1663131) (lf 1663131)) (lf 16846315707))) (node (node (node (lf 13355835527) (lf 3375389) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 7822320290746845429784) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893181639) (lf 116011631607876) (lf 13893181639) (lf 13893181639)) (node (lf 7449927751) (lf 846770199440212004) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932933) (lf 3424597) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234469) (lf 7822320301741961707564) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717255) (lf 1044938476770623496) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307900154029) (lf 9003074050948594499626) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 10200834072) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987412517) (lf 1004379691844468744) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 738678309348737038) (lf 1728711) (lf 1728711)) (lf 16443662549)) (node (node (lf 7969822190145161576584) (lf 927853686511222860) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916399648923) (lf 950352990869733412) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 103365100175396) (lf 14832804045) (lf 14832804045)) (lf 16980484317)))) (node (node (node (node (lf 1335429) (lf 2089185) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 8855193839290336739344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 1004407181648838694) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 882798996190953514) (lf 876647) (lf 876647))) (node (node (lf 84122371432583) (lf 3309863) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 954873077803057180) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296258756) (lf 6789032397843495747592) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145191) (lf 855787294299766820) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961593097067841052678) (lf 3539297) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1564843) (lf 138550948364346) (lf 1564843) (lf 1564843)) (node (lf 7584096333) (lf 1044923083876270092) (lf 7584096333) (lf 7584096333)) (node (lf 13503584176538450182222) (lf 8707746009480191049784) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136283269) (lf 13087522846) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 116011094343692) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368537) (lf 882808890587643918) (lf 14564368537) (lf 14564368537)) (lf 17114783987))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 7822320286348798918672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 1098994318964588586) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1044936279357980728) (lf 1990819) (lf 1990819))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342749833) (lf 139648580960286) (lf 11342749833) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 1044923083607834632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 6789203551122010554406) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892837519) (lf 3285391) (lf 13892837519) (lf 13892837519)) (node (lf 1417361) (lf 123159127523406) (lf 1417361) (lf 1417361)) (node (lf 1744981) (lf 6567806579146423091212) (lf 1744981) (lf 1744981)) (lf 7584194665)) (node (node (lf 10671546503) (lf 13690830883) (lf 10671546503) (lf 10671546503)) (node (lf 7986470969) (lf 103363623149582) (lf 7986470969) (lf 7986470969)) (node (lf 1810643) (lf 1098966279941685268) (lf 1810643) (lf 1810643)) (lf 2056315))) (node (node (node (lf 13221798021) (lf 3490065) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 7822230218754297856024) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 855785089840693304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1099005863165591656) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 7822338313941447966760) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960629901) (lf 6789167505832317108232) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930661) (lf 7231952432688632627242) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 133602810945683) (lf 8265060189303468556360) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002017000365523092) (lf 9002839847275296391180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 88520954912905) (lf 16107044899) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416524441) (lf 122606687879206) (lf 12416524441) (lf 12416524441)) (node (lf 6510321741) (lf 8781478922788425629716) (lf 6510321741) (lf 6510321741)) (lf 68727732084845))) (node (node (node (lf 1122313) (lf 3490077) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 9371900836136794882072) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165191) (lf 129757338894444) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 8781415881189735350308) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 3408215) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059301) (lf 109963242962996) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978770998050958) (lf 9003074032256896827400) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127590605) (lf 9002839868166017318962) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 950357387037261832) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023647) (lf 828750301896310798) (lf 2023647) (lf 2023647)) (lf 16980549861)) (node (node (lf 1946378259) (lf 83572547584016) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 950360687451242532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1062939682751217700) (lf 794719) (lf 794719)) (lf 9335178535360133824700)))) (node (node (node (node (lf 1335431) (lf 16980517089) (lf 1335431) (lf 1335431)) (node (lf 10551960965571011592206) (lf 7600869285471334072336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 950360687853895722) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1098971778305130538) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111943) (lf 3244331) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 1144046255204073500) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 720654014831771656) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145189) (lf 1071960076413943844) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365063) (lf 3309923) (lf 87420906365063) (lf 87420906365063)) (node (lf 1368207) (lf 116561655005256) (lf 1368207) (lf 1368207)) (node (lf 6510157841) (lf 6125057699778824273932) (lf 6510157841) (lf 6510157841)) (node (lf 16175194343) (lf 1044942878306795588) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822230218758660702340) (lf 11543085091) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 950367282910494732) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777865) (lf 1098981672701820942) (lf 1777865) (lf 1777865)) (lf 2023657))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954577) (lf 8855355968876922372112) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115941660810297348) (lf 103366039068722) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 107764757299268) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399556) (lf 3277113) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416524425) (lf 7527082322370501181480) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710733) (lf 6125057697579801018376) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 8560118003799113007142) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973581) (lf 3482023) (lf 1140973581) (lf 1140973581)) (node (lf 1974417) (lf 123159530176596) (lf 1974417) (lf 1974417)) (node (lf 102762089264516544363790356) (lf 8560054939110678544396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175194345)) (node (node (lf 10330428896601853558792) (lf 13825064995) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437512781245633052694) (lf 122606285127700) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1827027) (lf 846766899831537684) (lf 1827027) (lf 1827027)) (lf 8523833403))) (node (node (node (lf 2617319431) (lf 3277077) (lf 2617319431) (lf 2617319431)) (node (lf 29140078370853) (lf 112160387203096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1044957721445335096) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 6567788577942053109796) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 8707664918298619166728) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792233005) (lf 855787294702420010) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 1089970077883973778) (lf 8855365006862502707272) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974919) (lf 1062952875548573708) (lf 974919) (lf 974919)) (lf 68727329300565)) (node (node (lf 119309428007061) (lf 16912769148) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751532957909018) (lf 12617777235) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369941) (lf 1062952876085444628) (lf 8389369941) (lf 8389369941)) (lf 1711436586065690716))) (node (node (node (lf 40134925950983) (lf 3440927) (lf 40134925950983) (lf 40134925950983)) (node (lf 8412526037914533249156) (lf 11543085084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 1071979319612260414) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7231925407792333471780) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 3359067) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684992677) (lf 123157382692916) (lf 12684992677) (lf 12684992677)) (node (lf 6510207053) (lf 720657313635139596) (lf 6510207053) (lf 6510207053)) (node (lf 9298240007368016167116) (lf 1071960077353467954) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46731190509573) (lf 1335324) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740197) (lf 1004407179635572744) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023575) (lf 1062937482520002574) (lf 2023575) (lf 2023575)) (lf 16443547829)) (node (node (lf 3959644179) (lf 900799095143366672) (lf 3959644179) (lf 3959644179)) (node (lf 9224218816401005428890) (lf 1004407181514620964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843423) (lf 801732003874881574) (lf 1843423) (lf 1843423)) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 90117) (lf 17114816703) (lf 90117) (lf 90117)) (node (lf 12550627475) (lf 1134986279256293392) (lf 12550627475) (lf 12550627475)) (node (lf 139100905971885) (lf 1098994318561935396) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348696) (lf 1062940782262845478) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 13825064988) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 1062977070374420584) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 846777896021721124) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15906218125) (lf 7822320306140008218676) (lf 15906218125) (lf 15906218125)) (node (lf 5302198289) (lf 738678309214519308) (lf 5302198289) (lf 5302198289)) (node (lf 9298240007367613317292) (lf 9003083062545895768114) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980840616371656237060) (lf 116561319460892) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460787) (lf 122606285062156) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385241) (lf 9002749776382260445198) (lf 5973385241) (lf 5973385241)) (lf 9298262528114529304756))) (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 88521357615247) (lf 113259361976336) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796044446) (lf 1004407181917274154) (lf 139650796044446) (lf 139650796044446)) (node (lf 1925351) (lf 1044932980823097394) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3391789) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416524455) (lf 109961766567966) (lf 12416524455) (lf 12416524455)) (node (lf 99740291179273090748661770) (lf 738678308946083848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145129) (lf 8707908128071660404772) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892722831) (lf 3309929) (lf 13892722831) (lf 13892722831)) (node (lf 11476983951) (lf 113263388508236) (lf 11476983951) (lf 11476983951)) (node (lf 12396716463577138528272) (lf 7231862344203410636812) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16040911055) (lf 1071986466303623276) (lf 16040911055) (lf 16040911055))) (node (node (lf 204823) (lf 13087703092) (lf 204823) (lf 204823)) (node (lf 9002839869819446395028) (lf 1071979316256817164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007699) (lf 828750302298963988) (lf 1007699) (lf 1007699)) (lf 16443580633))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 1008894837821472912) (lf 86871619387416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377215173) (lf 1062965522482430002) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1062953976402378814) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3350935) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 113260972589096) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 7231862342004387381256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 1062952877293404198) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 3342709) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 138553498501216) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 8707664920497642422284) (lf 121510330671253) (lf 121510330671253)) (lf 1974505)) (node (node (lf 10330573028832560971784) (lf 14228414548) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825639449) (lf 1004407180440879124) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 846770198366470164) (lf 2056403) (lf 2056403)) (lf 17114816755))) (node (node (node (lf 11208302727) (lf 3424537) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 138548666662936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181895) (lf 1099000916973879352) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 9002758795676143108132) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3342673) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351104630041640972) (lf 138550008840236) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731087) (lf 8707691939896383438856) (lf 7449731087) (lf 7449731087)) (node (lf 132507057873101) (lf 1098981674580869162) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 8855446074954330406990) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 9003074034455920082956) (lf 1777863) (lf 1777863)) (lf 112434676543674628493180980)) (node (node (lf 7969714099905612644488) (lf 927851487487967304) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105016045559963) (lf 129757338665068) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 765702107344224292) (lf 15101305045) (lf 15101305045)) (lf 139105067245757)))) (node (node (node (node (lf 1106053) (lf 17114833137) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 7600815242275805528080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138551150198956) (lf 1004403883113906214) (lf 138551150198956) (lf 138551150198956)) (node (lf 843877) (lf 828755800662409258) (lf 843877) (lf 843877))) (node (node (lf 79791760605869319544422404) (lf 3162407) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 16912449564) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 720652915320127496) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 8707691955289546227748) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961376916589078724614) (lf 3473761) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884109) (lf 116560715481146) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510190665) (lf 828750301762093068) (lf 6510190665) (lf 6510190665)) (node (lf 69826572574799) (lf 1071960077756121144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190661) (lf 10603487262) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 950357387305697292) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272277) (lf 9002812826777043746830) (lf 15101272277) (lf 15101272277)) (lf 2023667))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 8191075032088930599054) (lf 138548129792016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 1062972119015325738) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 103366442352696) (lf 1925315) (lf 1925315))) (node (node (lf 110512261177481) (lf 3277107) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 123155906297886) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772278987) (lf 828750301493657608) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 9003083054849314373668) (lf 1925227) (lf 1925227))) (node (node (lf 10671480967) (lf 3244397) (lf 10671480967) (lf 10671480967)) (node (lf 16040386703) (lf 138552156323916) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 9002749775282748817420) (lf 1728707) (lf 1728707)) (lf 62129856946281)) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 3825623079) (lf 1004393985898496014) (lf 3825623079) (lf 3825623079)) (node (lf 1007643) (lf 1044923084413141012) (lf 1007643) (lf 1007643)) (lf 1777849))) (node (node (node (lf 13221601413) (lf 3244303) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 103366441721912) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1062957274937262148) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 138549740404776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629957) (lf 6789149491433807593480) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 8707664936990316838954) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319405306755432466) (lf 139654889193596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8117540287063797563540) (lf 8560117989505461846028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515)) (node (node (lf 88520954929289) (lf 15033720928) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973658265) (lf 1098994317488193556) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056347) (lf 9002812830075578630164) (lf 2056347) (lf 2056347)) (lf 16846250171))) (node (node (node (lf 11208417415) (lf 3391773) (lf 11208417415) (lf 11208417415)) (node (lf 125906229469349) (lf 7822338305145354944536) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 127557510332520) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 7010528450110397169700) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3490133) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992683) (lf 7822338316140471222316) (lf 12684992683) (lf 12684992683)) (node (lf 131405532684431) (lf 1062952875280138248) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 846777896961245234) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190509587) (lf 10939990040) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 950340894362599432) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 747685508603494414) (lf 2023635) (lf 2023635)) (lf 16443662517)) (node (node (lf 7969822190145161560200) (lf 1008922877850550356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001394393267) (lf 1004396186398179364) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353237) (lf 855774099891798052) (lf 16980353237) (lf 16980353237)) (lf 16980484285)))) (node (node (node (node (lf 1597573) (lf 17114734817) (lf 1597573) (lf 1597573)) (node (lf 1279072873654419468) (lf 94567664025616) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228341791) (lf 1044957720237375526) (lf 4228341791) (lf 4228341791)) (node (lf 942183) (lf 1044928582776586282) (lf 942183) (lf 942183))) (node (node (lf 110510650499207) (lf 3326247) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 954875276826345500) (lf 57727112241161) (lf 57727112241161)) (node (lf 972888033719779464) (lf 846753704886501384) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257865) (lf 882808892064038948) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365067) (lf 3162467) (lf 87420906365067) (lf 87420906365067)) (node (lf 1400975) (lf 139650460008506) (lf 1400975) (lf 1400975)) (node (lf 6510190609) (lf 1062937482385784844) (lf 6510190609) (lf 6510190609)) (node (lf 132507192090831) (lf 8707908139066776682552) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810731505810817156) (lf 11275624488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 122608164110348) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 1044938477173276686) (lf 15101272265) (lf 15101272265)) (lf 17114783975))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 8265042144118633463824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 1099000916034355242) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1062950677867495480) (lf 1597603) (lf 1597603))) (node (node (lf 7379454313395251101828) (lf 3408183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637749925) (lf 9371900839435329765406) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1062937482117349384) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 846774597621006374) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600770206283894702214) (lf 3342703) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1974445) (lf 131955220676686) (lf 1974445) (lf 1974445)) (node (lf 64327403610133) (lf 6789167508031340363788) (lf 64327403610133) (lf 64327403610133)) (lf 1657386792662171752)) (node (node (lf 711652314142883974) (lf 13691543628) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228276263) (lf 116011094360078) (lf 4228276263) (lf 4228276263)) (node (lf 1810635) (lf 6272631656766815633428) (lf 1810635) (lf 1810635)) (lf 8523849851))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 1004407182856798264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1071986464424575084) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3211591) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 98967589650476) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472097464516) (lf 846770197561163784) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 8560118005998136262698) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 720655664502898824) (lf 3441021) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 8855355999663247949896) (lf 133603213598867) (lf 133603213598867)) (node (lf 729171) (lf 855787292689154060) (lf 729171) (lf 729171)) (lf 2007157)) (node (node (lf 101715631349909) (lf 16107462768) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716906541208) (lf 116009886548010) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389402717) (lf 9002839851673342902292) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347548))) (node (node (node (lf 13745036271623) (lf 3522845) (lf 13745036271623) (lf 13745036271623)) (node (lf 6641602578041397330052) (lf 10603446300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777927) (lf 134154580099188) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 9002776810074652622884) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998018190) (lf 6789041407241773760524) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590573) (lf 855787295239290930) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190542357) (lf 1080971123154092056) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 950360685572194312) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 103364831592462) (lf 1826967) (lf 1826967)) (lf 16980549845)) (node (node (lf 1946378251) (lf 7526956208386795044880) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 1004403882979688484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1071946882005975076) (lf 778319) (lf 778319)) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 1974497) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399830) (lf 8264952072126085890064) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 1004403883382341674) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 828760198708920370) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432581) (lf 3260715) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 92369580261406) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296242312) (lf 846754804398145544) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241481) (lf 1098981674178215972) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956871) (lf 3342691) (lf 9731956871) (lf 9731956871)) (node (lf 1958055) (lf 123158724870216) (lf 1958055) (lf 1958055)) (node (lf 7583899665) (lf 6567779557548658819084) (lf 7583899665) (lf 7583899665)) (node (lf 17114734831) (lf 1062957276816310340) (lf 17114734831) (lf 17114734831))) (node (node (lf 954862087049461892) (lf 11544059948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 1004410478438940684) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 738678309751390228) (lf 14564270233) (lf 14564270233)) (lf 2023609))) (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 123705863905425) (lf 8855364976076177129488) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681115943859833552900) (lf 116011094655026) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 127555966599272) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3359035) (lf 1138699) (lf 1138699)) (node (lf 15637881001) (lf 7822230227550390878248) (lf 15637881001) (lf 15637881001)) (node (lf 7315497029) (lf 6272631650169745866760) (lf 7315497029) (lf 7315497029)) (node (lf 15906726059) (lf 8707691956389057855526) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 3178869) (lf 1140973577) (lf 1140973577)) (node (lf 11611218065) (lf 131955623329876) (lf 11611218065) (lf 11611218065)) (node (lf 102762974726248130400632852) (lf 8781415867995595816972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1974511)) (node (node (lf 10330573011789929414664) (lf 13825761358) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544570589206) (lf 950350790772703252) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1827019) (lf 8707601874500905631764) (lf 1827019) (lf 1827019)) (lf 17114833147))) (node (node (node (lf 2617368583) (lf 3293461) (lf 2617368583) (lf 2617368583)) (node (lf 55528894341157) (lf 113259898847256) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302198343) (lf 1062965522885083192) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 6789149506826970382372) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 3490125) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 113261241024556) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 9002812823478508863496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 882808892466692138) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 8855446071655795523656) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 1071960074803331084) (lf 974871) (lf 974871)) (lf 68727329300533)) (node (node (lf 101715631349897) (lf 16913031292) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532957843482) (lf 14161510560) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 1098981673104474132) (lf 6241820701) (lf 6241820701)) (lf 1711436585663037532))) (node (node (node (lf 13745036271621) (lf 3490079) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412526040113556504708) (lf 12080021532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 1099000917376532542) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 8560090981101837107236) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 3391835) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611185293) (lf 131953475846196) (lf 11611185293) (lf 11611185293)) (node (lf 7583948877) (lf 6051198665889813790732) (lf 7583948877) (lf 7583948877)) (node (lf 9298240007368016167084) (lf 1098981675117740082) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 548892) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 1062972116733624328) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002143725928598) (lf 6567779558648170446862) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443416757)) (node (node (lf 3959644171) (lf 918813493921284112) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 1044957720103157796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 828753601639153702) (lf 1827023) (lf 1827023)) (lf 14093884494345342271550))))) (node (node (node (node (node (lf 155653) (lf 17114783983) (lf 155653) (lf 155653)) (node (lf 12550627467) (lf 86871082516496) (lf 12550627467) (lf 12550627467)) (node (lf 103916332548268) (lf 1099000915631702052) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101304993) (lf 1071947981517602854) (lf 15101304993) (lf 15101304993))) (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035920284480454790) (lf 14227767324) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 1071986468652433516) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 7010591500505180471332) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 109963645616186) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096335) (lf 747685508469276684) (lf 7584096335) (lf 7584096335)) (node (lf 1957999) (lf 882808893406216248) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 123158389325852) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 1004392886252634124) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 846767998940528654) (lf 6510288969) (lf 6510288969)) (lf 2023543))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 105014166282395) (lf 116557896908816) (lf 105014166282395) (lf 105014166282395)) (node (lf 565315) (lf 950367284923760682) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1062947379332612146) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111941) (lf 3457325) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342766217) (lf 112160789856286) (lf 11342766217) (lf 11342766217)) (node (lf 13893214411) (lf 747685508200841224) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 9003056033251550101540) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671480971) (lf 3342697) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 116561923440716) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 8560027917512914272268) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 1099008064067895404) (lf 17114718415) (lf 17114718415))) (node (node (lf 253975) (lf 12482723875) (lf 253975) (lf 253975)) (node (lf 9002857884217955877012) (lf 1098994316951322636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 679963) (lf 103364831641620) (lf 679963) (lf 679963)) (lf 16443580601))) (node (node (node (lf 13221568645) (lf 3326221) (lf 13221568645) (lf 13221568645)) (node (lf 123156108083344) (lf 6641584554839210524696) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111478853765) (lf 1062972119552196658) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 1071961175657136190) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3547567) (lf 5033517067) (lf 5033517067)) (node (lf 10994736881380184383522) (lf 116559507521576) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871749) (lf 8560027915313891016712) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1071960076548161574) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992841) (lf 3252619) (lf 88520417992841) (lf 88520417992841)) (node (lf 3959840787) (lf 139653010145376) (lf 3959840787) (lf 3959840787)) (node (lf 134705007206549) (lf 9002812825677532119052) (lf 134705007206549) (lf 134705007206549)) (lf 1990771)) (node (node (lf 88520954929301) (lf 14227767363) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825541145) (lf 950367283447365652) (lf 3825541145) (lf 3825541145)) (node (lf 1728667) (lf 6789203541226405904404) (lf 1728667) (lf 1728667)) (lf 17114816747))) (node (node (node (lf 13355786375) (lf 3490073) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6912794631) (lf 116011228954686) (lf 6912794631) (lf 6912794631)) (node (lf 7449944167) (lf 6567806592340562624548) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351139264859291684) (lf 139649520484396) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 61028197556239) (lf 855787292420718600) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639757) (lf 8707718980185845383210) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 9298239993616737894484) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 720657313769357326) (lf 2023641) (lf 2023641)) (lf 13724936101521842143284)) (node (node (lf 7969822190145161576596) (lf 954873085252239432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001528627387) (lf 134155385176180) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305037) (lf 801730904363253796) (lf 15101305037) (lf 15101305037)) (lf 16980549869)))) (node (node (node (node (lf 1138821) (lf 17114833121) (lf 1138821) (lf 1138821)) (node (lf 1279072873654468628) (lf 7822176171160722800656) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1135011022429913260) (lf 116011094556710) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 876645) (lf 103365502828586) (lf 876645) (lf 876645))) (node (node (lf 79791760605869320014209030) (lf 3211559) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 17046683676) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 6051162634893771505672) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960348811304) (lf 8781478931584518651940) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9961593089371192508422) (lf 3490145) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 123157785346106) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583932489) (lf 103364831576076) (lf 7583932489) (lf 7583932489)) (node (lf 69826438291535) (lf 1098981675520393272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 10940039198) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 1004400582834143244) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368585) (lf 846777894545326094) (lf 14564368585) (lf 14564368585)) (lf 2089207))) (node (node (node (lf 1409359877) (lf 3326211) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 139647641436176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 1071972721200316458) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 855785095008075832) (lf 1925283) (lf 1925283))) (node (node (lf 110512261243017) (lf 3309875) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 131951999451166) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 103364831543304) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 6789167522324991524902) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 3342701) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176328683662) (lf 139651667968076) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1990867) (lf 6789149493632830849036) (lf 1990867) (lf 1990867)) (lf 7584211053)) (node (node (lf 10268893319) (lf 13423108168) (lf 10268893319) (lf 10268893319)) (node (lf 4228325415) (lf 950352989393338382) (lf 4228325415) (lf 4228325415)) (node (lf 104576584825608356753915930) (lf 1062937482922655764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 15638143161))) (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 98966247473176) (lf 417827) (lf 417827)) (node (lf 125907840311429) (lf 116011094704184) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 1098986071956291652) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 12550774955) (lf 139649252048936) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 846767998537875464) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 9002812842170206535722) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 102816485367955) (lf 7600977402648716738632) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406036) (lf 8707691942095406694412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880243)) (node (node (lf 101715631349911) (lf 15033172035) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622761) (lf 116009483894820) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956932425629850) (lf 846777894947979284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9372081034555501134010))) (node (node (node (lf 13356032135) (lf 3440925) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 7822347312344609701912) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 129754989428819) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 8560054952304818077732) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 8855392013067104190508) (lf 11611234445) (lf 11611234445)) (node (lf 1071978770998051014) (lf 1071960074534895624) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091597) (lf 7010591508201761865778) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801122323) (lf 10201096216) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638464533) (lf 950352988990685192) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 765699907113009166) (lf 1728663) (lf 1728663)) (lf 139104664576181)) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 950357388916310052) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 882795697656070180) (lf 16980353229) (lf 16980353229)) (lf 16980353213)))) (node (node (node (node (lf 1138823) (lf 2072817) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 98965710602256) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1062972118746890278) (lf 8523341883) (lf 8523341883)) (node (lf 942147) (lf 1062942981286101034) (lf 942147) (lf 942147))) (node (node (lf 92919001325703) (lf 3162411) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 1008919572671741980) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044945627757707400) (lf 7231754255613330292744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257833) (lf 1044938478649671716) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956875) (lf 3195235) (lf 9731956875) (lf 9731956875)) (node (lf 1958059) (lf 112163608428616) (lf 1958059) (lf 1958059)) (node (lf 7583932433) (lf 1071944681640542220) (lf 7583932433) (lf 7583932433)) (node (lf 16175194347) (lf 9003074058645175894072) (lf 16175194347) (lf 16175194347))) (node (node (lf 954846693886673028) (lf 13087604776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 950363984375562252) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843417) (lf 1062952875682791438) (lf 1843417) (lf 1843417)) (lf 2023669))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 88521357598865) (lf 8855337954478412857360) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926090784102505085681668) (lf 950360688390766642) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1098979474886524984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 94569274638376) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 1071944681372106760) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 8560090982201348735014) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 1384593) (lf 138552290541646) (lf 1384593) (lf 1384593)) (node (lf 64327135043605) (lf 846770197829599244) (lf 64327135043605) (lf 64327135043605)) (lf 132507192107241)) (node (node (lf 1253401) (lf 13690830915) (lf 1253401) (lf 1253401)) (node (lf 7986470951) (lf 1004407180038225934) (lf 7986470951) (lf 7986470951)) (node (lf 2056413) (lf 6567779561946705330196) (lf 2056413) (lf 2056413)) (lf 8389615723))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 102264782405656) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 950367285863284792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1099008062188847212) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3244363) (lf 13624500363) (lf 13624500363)) (node (lf 15772115115) (lf 102266124582956) (lf 15772115115) (lf 15772115115)) (node (lf 990904631520952460) (lf 846774595607740424) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930605) (lf 8707691958588081111082) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 9298077857433082495048) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 974937) (lf 882808890453426188) (lf 974937) (lf 974937)) (lf 68727329415253)) (node (node (lf 119307817394325) (lf 16107044931) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 122606956314666) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 882808890990297108) (lf 6510321693) (lf 6510321693)) (lf 1711436586065756268))) (node (node (node (lf 22541129293831) (lf 3359007) (lf 22541129293831) (lf 22541129293831)) (node (lf 8412526040113757855906) (lf 11274616860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 134155385405556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 6789203550022498926628) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 113261777895476) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092016033906830) (lf 846754804666581004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 1044938479589195826) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46730922074117) (lf 107212987154460) (lf 46730922074117) (lf 46730922074117)) (node (lf 11363716797751741530132) (lf 116011094310920) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023623) (lf 855771899660582926) (lf 2023623) (lf 2023623)) (lf 16980549813)) (node (node (lf 3959660571) (lf 7822104113566684741648) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 116011094540324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1040479) (lf 1098968479770247204) (lf 1040479) (lf 1040479)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1204363) (lf 139654890127584) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 102264245534736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 116011094589482) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 103366039699506) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454789) (lf 3309867) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766245) (lf 94568603549726) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 720657313366704136) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 8707718976887310499876) (lf 15638241449) (lf 15638241449))) (node (node (lf 113809185431687) (lf 3178857) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564815) (lf 131954818023496) (lf 1564815) (lf 1564815)) (node (lf 7584096273) (lf 6789140486433576091660) (lf 7584096273) (lf 7584096273)) (node (lf 16175194319) (lf 1071964476071067716) (lf 16175194319) (lf 16175194319))) (node (node (lf 954862087250813060) (lf 13087637548) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 1044957718492545036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777817) (lf 747685509006147604) (lf 1777817) (lf 1777817)) (lf 16577798329))) (node (node (node (lf 4630814725) (lf 3178765) (lf 4630814725) (lf 4630814725)) (node (lf 88521290481808) (lf 8855446040869469945872) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747322053) (lf 122608164421682) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 129754989854828) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3391803) (lf 1006739467) (lf 1006739467)) (node (lf 15637749897) (lf 102265856147496) (lf 15637749897) (lf 15637749897)) (node (lf 5167947789) (lf 6567779555349635563528) (lf 5167947789) (lf 5167947789)) (node (lf 16846282987) (lf 9002839861568947552294) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140957193) (lf 3195253) (lf 1140957193) (lf 1140957193)) (node (lf 16174653585) (lf 138552693194836) (lf 16174653585) (lf 16174653585)) (node (lf 102762974726246480931749908) (lf 9002776796880513089548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16175177961)) (node (node (lf 10330573028832560988180) (lf 13825065027) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11437512784544167936022) (lf 950352989795991572) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 2056415) (lf 9002749779680795328532) (lf 2056415) (lf 2056415)) (lf 16980599027))) (node (node (node (lf 4765048839) (lf 3326229) (lf 4765048839) (lf 4765048839)) (node (lf 88253503491431971867082756) (lf 116558433779736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912811079) (lf 1062972119954849848) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 846768000416923684) (lf 16443547813) (lf 16443547813))) (node (node (lf 42332338626571) (lf 3359055) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926403964965) (lf 116559775957036) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097415308) (lf 846777894142672904) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110016824881924623630630956) (lf 1044938479052324906) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 8265069198701746569292) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 1098981672567603212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727329169461)) (node (node (lf 119307817394313) (lf 17046986878) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104749883086422042) (lf 14966816928) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369933) (lf 8707745989688981749780) (lf 8389369933) (lf 8389369933)) (lf 16980599029))) (node (node (node (lf 22541666230281) (lf 3522847) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 12482723868) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 1062965523690389572) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 8707664933691781955620) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 3440987) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (node (lf 5302231057) (lf 6789068428839538032652) (lf 5302231057) (lf 5302231057)) (node (lf 8855504637150434525356) (lf 8707746006181656166450) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83418980732527781374738436) (lf 1597468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025331) (lf 1004380791624548364) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 6789140487533087719438) (lf 1777753) (lf 1777753)) (lf 139104664461525)) (node (node (lf 10671579283) (lf 927820693310242832) (lf 10671579283) (lf 10671579283)) (node (lf 103916399665325) (lf 1062965521542905892) (lf 103916399665325) (lf 103916399665325)) (node (lf 2089183) (lf 103365234393126) (lf 2089183) (lf 2089183)) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 90119) (lf 90119)) (node (lf 837756402512576650) (lf 92368640737296) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1135011022429913260) (lf 950352991003951142) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272225) (lf 1098969579281874982) (lf 15101272225) (lf 15101272225))) (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 15033171996) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 1099008065611399276) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040680) (lf 7231952429390097743908) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 112162668904506) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510206993) (lf 765699906978791436) (lf 6510206993) (lf 6510206993)) (node (lf 69826572574827) (lf 1044938479991849016) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108257235091) (lf 131954482479132) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 950352989259120652) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288921) (lf 6789167509130851991566) (lf 6510288921) (lf 6510288921)) (lf 1040503))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 123154966773776) (lf 88521357582479) (lf 88521357582479)) (node (lf 581699) (lf 1044951123436044330) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1071954578587369522) (lf 1892547) (lf 1892547))) (node (node (lf 92919001391241) (lf 3162419) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749927) (lf 113260301500446) (lf 15637749927) (lf 15637749927)) (node (lf 15772262603) (lf 765699906710355976) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 8781713118765142343716) (lf 15638012073) (lf 15638012073))) (node (node (lf 113810124955787) (lf 3178861) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040419471) (lf 123158993305676) (lf 16040419471) (lf 16040419471)) (node (lf 680003) (lf 8707601870102859120652) (lf 680003) (lf 680003)) (node (lf 9372026984762366017742) (lf 9003074065242245660740) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 188423) (lf 12483584058) (lf 188423) (lf 188423)) (node (lf 9002857885867424645268) (lf 1099000914021089292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007691) (lf 855771900063236116) (lf 1007691) (lf 1007691)) (lf 1908953))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 92369177608216) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 1098994319501459506) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 1098982773421408318) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 123156577386536) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713566560397) (lf 8707601867903835865096) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1098981674312433702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956873) (lf 3449251) (lf 9731956873) (lf 9731956873)) (node (lf 7718002739) (lf 138554572243056) (lf 7718002739) (lf 7718002739)) (node (lf 134704470204565) (lf 846777894411108364) (lf 134704470204565) (lf 134704470204565)) (lf 7852679219)) (node (node (lf 84122774184073) (lf 14228676692) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 1062965520469164052) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 846774596413046804) (lf 2056395) (lf 2056395)) (lf 17114816699))) (node (node (node (lf 10134610055) (lf 3522841) (lf 10134610055) (lf 10134610055)) (node (lf 99517413531813) (lf 7527172385566955733016) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 122608298721342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 6789167521225479897124) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 3391829) (lf 24740957888517) (lf 24740957888517)) (node (lf 1351139264859242508) (lf 7527172396562072010796) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 100949364644899552838074382) (lf 882808890184990728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 8781713122063677227050) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944596496403) (lf 13087408144) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140480991253) (lf 950336496316022792) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 846758103335731214) (lf 1777815) (lf 1777815)) (lf 16980549875)) (node (node (lf 7969822186296669536392) (lf 1135017070347386952) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399648939) (lf 1004393987374891044) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 828752502127525924) (lf 16980386013) (lf 16980386013)) (lf 16980549821)))) (node (node (node (node (lf 1204357) (lf 2089201) (lf 1204357) (lf 1204357)) (node (lf 1279072873654468620) (lf 8264898028930557345808) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138551150149804) (lf 122608164323366) (lf 138551150149804) (lf 138551150149804)) (node (lf 827459) (lf 855777398426681386) (lf 827459) (lf 827459))) (node (node (lf 79791760605869320014209028) (lf 3227943) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 918844280247222300) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906121) (lf 6272523563778688778248) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960214593576) (lf 9002839860469435924516) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9961593097067841052682) (lf 3514795) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1400999) (lf 131953878499386) (lf 1400999) (lf 1400999)) (node (lf 5167980561) (lf 882793497290637324) (lf 5167980561) (lf 5167980561)) (node (lf 13503521126143666995278) (lf 9002866893062316474424) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117110136316053) (lf 10603749406) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859493557) (lf 950360685840629772) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777877) (lf 855787292823371790) (lf 1777877) (lf 1777877)) (lf 2023655))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 7527172381168909221904) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 1071979318270083114) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 882806692772347960) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416524453) (lf 138549069316126) (lf 12416524453) (lf 12416524453)) (node (lf 15772246155) (lf 882793497022201864) (lf 15772246155) (lf 15772246155)) (node (lf 7315742795) (lf 846770199574429734) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3162479) (lf 13892706439) (lf 13892706439)) (node (lf 1417385) (lf 116562057658446) (lf 1417385) (lf 1417385)) (node (lf 1728659) (lf 846767998806310924) (lf 1728659) (lf 1728659)) (lf 7584211049)) (node (node (lf 10671546515) (lf 13423370312) (lf 10671546515) (lf 10671546515)) (node (lf 4228325399) (lf 1004396184921784334) (lf 4228325399) (lf 4228325399)) (node (lf 1827037) (lf 1071944682177413140) (lf 1827037) (lf 1827037)) (lf 1108019664322756792))) (node (node (node (lf 13221666949) (lf 3326223) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7379508360984463310872) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 122608164470840) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1062977066146562152) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 3293509) (lf 10403045515) (lf 10403045515)) (node (lf 11611234443) (lf 7822320299542938452008) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 8560036922513145774088) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 846777896424374314) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 133603213615283) (lf 7822338331533634011208) (lf 133603213615283) (lf 133603213615283)) (node (lf 9002984002601856041108) (lf 8781478918390379118604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846315699)) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 122606553661476) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 8707691946493453205524) (lf 6510321749) (lf 6510321749)) (lf 2072701))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 8855392002071987912728) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 129756533588076) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 8707628904894762926116) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218155) (lf 102266661453876) (lf 15906218155) (lf 15906218155)) (node (lf 999912930287337614) (lf 1098981672299167752) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057627309) (lf 8707691962986127622194) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15944596496389) (lf 13087473688) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325255864357) (lf 1004396184519131144) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 801728704132038670) (lf 1827015) (lf 1827015)) (lf 134706483601589)) (node (node (lf 2080612379) (lf 684626310076760080) (lf 2080612379) (lf 2080612379)) (node (lf 102816351084699) (lf 1004400584444756004) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232471756) (lf 1044925284241702948) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139104664527037)))) (node (node (node (node (lf 1204359) (lf 2072801) (lf 1204359) (lf 1204359)) (node (lf 34636696870927) (lf 7379508356586416799760) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705567) (lf 950357389318963242) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 1071950180540858410) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3195179) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 1080980466318344220) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 8707493781512778776584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 1062952877159186468) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431691) (lf 3228003) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564839) (lf 113263120072776) (lf 1564839) (lf 1564839)) (node (lf 7584096329) (lf 1098966279404814348) (lf 7584096329) (lf 7584096329)) (node (lf 132507192058063) (lf 1062953978281427006) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087250813074) (lf 918841537642201128) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 1004407179904008204) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272217) (lf 1071960074937548814) (lf 15101272217) (lf 15101272217)) (lf 16577896681))) (node (node (node (lf 4630618117) (lf 3227913) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954585) (lf 8265060158517142978576) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 1004403883919212594) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 104466222415934) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399558) (lf 3522871) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 1098966279136378888) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 846777896155938854) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 3457393) (lf 9346855575561) (lf 9346855575561)) (node (lf 1974441) (lf 139651802185806) (lf 1974441) (lf 1974441)) (node (lf 102762974726248130400632900) (lf 7010528436916257636364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175194349)) (node (node (lf 31337759285257) (lf 13691805772) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437512784544570687510) (lf 1071979316391034894) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810587) (lf 6789140490831622602772) (lf 1810587) (lf 1810587)) (lf 8389615675))) (node (node (node (lf 1006706695) (lf 3227925) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1044951124375568440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 6272640672762163413028) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 109962706092076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062962225558880396) (lf 8560090965708674318344) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722466349) (lf 9002839863767970807850) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376486105250) (lf 8265069196502723313736) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 729111) (lf 1044938477039058956) (lf 729111) (lf 729111)) (lf 68727329415221)) (node (node (lf 101715094446217) (lf 16107724912) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 122607895838776) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 1044938477575929876) (lf 6241820749) (lf 6241820749)) (lf 1711436586065756252))) (node (node (node (lf 22541666164743) (lf 3408159) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412490009117514285188) (lf 954855485616750620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1062972120357503038) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 846774597486788644) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 3539287) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 116560312827956) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231113) (lf 8707502790911056789516) (lf 5302231113) (lf 5302231113)) (node (lf 139104127393965) (lf 1062952878098710578) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 286748) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447603) (lf 122608164077576) (lf 103916265447603) (lf 103916265447603)) (node (lf 1630359) (lf 882793497424855054) (lf 1630359) (lf 1630359)) (lf 16443547861)) (node (node (lf 3959676955) (lf 9663905808) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150619963546) (lf 122608164306980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778271) (lf 765703206855852070) (lf 778271) (lf 778271)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777367054) (lf 109960827043856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 122608164356138) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 855781796473192498) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499205) (lf 3326251) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335525) (lf 98966650126366) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 846758102933078024) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 9002866882067200196644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671497359) (lf 3211625) (lf 10671497359) (lf 10671497359)) (node (lf 1958079) (lf 138551887888456) (lf 1958079) (lf 1958079)) (node (lf 12396716473472877428808) (lf 846766899294666764) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 17114718443) (lf 1062977068025610344) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 12080021539) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1062965519932293132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 765699907515662356) (lf 1007709) (lf 1007709)) (lf 2007273))) (node (node (node (lf 9463472261) (lf 3195149) (lf 9463472261) (lf 9463472261)) (node (lf 123156108132504) (lf 10200776728) (lf 123156108132504) (lf 123156108132504)) (node (lf 125907840344261) (lf 950367285460631602) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 130854501482606) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3506491) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160329) (lf 109962437656616) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315496973) (lf 6789140484234552836104) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 882808892198256678) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224988445433233416) (lf 3277173) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131952939434128) (lf 139652204838996) (lf 131952939434128) (lf 131952939434128)) (node (lf 134704738771141) (lf 6789203536828359393292) (lf 134704738771141) (lf 134704738771141)) (lf 16175177961)) (node (node (lf 84628054252196339615170568) (lf 13826023502) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 950360686377500692) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 846767999343181844) (lf 1826971) (lf 1826971)) (lf 16980599019))) (node (node (node (lf 9597689991) (lf 3375385) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044227608610) (lf 123155503644696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528711) (lf 1071979319209607224) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 8560036937906308562980) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 3211601) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 123156845821996) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 7010591485112017682440) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 1062952877561839658) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8855365009061525962828) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 8707718963693170966540) (lf 1777875) (lf 1777875)) (lf 13724936101522781798452)) (node (node (lf 119309428007049) (lf 17047249022) (lf 119309428007049) (lf 119309428007049)) (node (lf 105016045559987) (lf 122608298491966) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241755165) (lf 9003074038853966594068) (lf 6241755165) (lf 6241755165)) (lf 16980599021))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 13422362652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 1062972120760156228) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 8781451909986754379812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12684992653) (lf 139650057355316) (lf 12684992653) (lf 12684992653)) (node (lf 6510207049) (lf 846758103201513484) (lf 6510207049) (lf 6510207049)) (node (lf 9298240007368015970476) (lf 9002893911361545863218) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 83418980840614172431630340) (lf 109964249595932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 950340894631034892) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288981) (lf 846766899428884494) (lf 6510288981) (lf 6510288981)) (lf 139104664330421)) (node (node (lf 10671579275) (lf 1008885487810871312) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021045) (lf 1062972118612672548) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826975) (lf 882796797167697958) (lf 1826975) (lf 1826975)) (lf 17114816759))))))
set_option maxRecDepth 524288 in
private def p41260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256c477855ca16f1e443c98634a16b16ac81c50b38b221532858c07f038142be0b981bca0ff17dc20c907ea15b038c68950ab8fee410c30150a98bfe107c79850a7831e1532852c1211ea5428e33a86a8a1433ca4013509f824a009a84ec7b32071426e0b8820ca13301fc0dd50978ca609d2803c20d200e256283fc7b320fe3caa84ac5eb0a99424e0918f52a123175481b508f823e09127fac5291fe9423681b81a11222086c43ec8c510f9422e7158e4106de37a2844c5e50c1122d64a388b4a10f17542c39037037a42164849083928e218a840c78f0f1618d283fcf3b207141f62ff841b1e6141ee2ff90798836401283bc7c50f8618d283ac0470326007408150738a5a1f0c3a8485b8a52216a838c5fd0f8e107c403506f824213ba836c5290bd21532835c5290a99152621e8548a0d3129426a50678c9a1bea832c5290a912436487890ca0c71ad439a8ffea0c305741aa505f83ea083282ec20d20b7403c430505983de0684805821a9e833d040de40b9836211b42bd40b7816e002c05c4f6b8cde19347b550578ed21ddc82ac71f0e4218d2829c76b0ef218d2828c1732037149480d504f8f6e1f5a826c5f11e5a24144ad88751e55412e2ce81e4a0930f0c1db501f8bea180c482895b10ea256480f504783fe044c115504586863ce2811c5830a4a408a45bc8c5116d410e482904192b6256281fc7b31e5a241481ec95b12b240e281dc137041540e62fa878708321fda81bc5870c0540d60fb87b70bee06941a1841307b222f44a88877043540ce2348498a06325444a7502f92a623a429d502d920e3cb2815c8eb121e25543eb50299eb63cb2474c94711d13d96292857f0a763d947965027929e40964a8895ca04714ec0de902191ce2544430501f8436156c3fb501d8f9e102a80dc53b203323a44a3886d0419405e3eb86031eb73d6c4a750158a521ddc35f8634a0271d4c3eb47718ece1dc431a487b921e21ea808cf5d0419403e4a8886aa01b1ecc3eb500b841a402643a900792b621a2802c1ab1e611c0e2fc870284c300f4130488b8bd210f42a5467d8112222c4a488328cf719f433d857a80db094433e806ca00718a4316816106b54006023810290cb243c4324fff8c9a1bf27fec25301960bdc16b42c5848e0f5c16e82c49ff7050c07d410581a61732080c101001a04127fcc59d0f1a1eba7fbc2551ff1225e3598ff68c23016c123889704fe182c308825f1fda3fda44bc247111622344a4894b10fe225c12f860d1fed3fe60ae83891f113fde06182c69feb178c2a64ff38b321a9c3d74ff1884a130421d4fef8b9a3ca426381029fdb3e3c43f48cf9206233a7f5cfa710fd3fa60818fe7899213442e64fe588d612627f1c2a305093f860ae8fdf808e064a7eec4c70b993f6e333868a9fb30bb416b4fd788da009a7eac4250a6a10e2691c2551a453f4e2c6857a9ed71cd4354406d80da0a124a1c04f1ed520be41789429fa31ad437d4fcf840a080c013483f929620fa40fc81f00113f3610183f4904320840044fcb8cb21bea7e4c93d1296247a22bc42b099e115a7e3c4250c8e14d421d4fc5849e01341ca827a9f87215c4a288409f83132c26285cc914f25244534867838220c641888669f7f171c26c4fbd8ec606047ddc82b12813ee63cc857a9f6f01a42bd4fb58856115a7d9c66f0d513ec6212843b0ec63ebe466893f926224fa7d6c747104f2334413893f0ec13eae29887609f53093c024830504e53e0e1278f82925b20bc4964fa79292222a7d2c24f00a2197c13c488f924e1b7a412c825111d246e30b882f12353e8e216806909d619e423a42c58d620b127d0c6f91f3f1adc35c85cc9f3b093c3a5865d04f6003c1ac4f9b911a3e664a588969157209c4554f97866e2ad27cacf8f10793e4e21580510cbe114a7c8c42b00a2197c22a485b8b1e153a415c82b10b53e3e4a4889489bb159c3d744d789ba16cc26b4f8d8b361262421c90310853e2e42088cb928a232a7c4c74b06b53e1e12780510cbe09da441c94511053e16322803904c91b1636280d505ad3e0e32e874b06b6003c13d4917904a245c30b4f81912a252449347038bc6162c30446ff8dfe186c3814f7f8496016c13f4f7d92b621d27bdc0590cce09fa7bcc5f90b2618227bbc5f90a52162c2bd4f518bf23d427bac5fb1e953dce06582ed01f52e5e24484830af52e565ca8b970af53dc635f87269edf1f2c3e486349edb3cd4119849b83fe009a24ac49b0ac612527b5c42b0a8e196c22b46bf8d7e1af42e64f698b36079a7b3c59b03d13d96483868f92a2239a346c68f0c161a327b1c1ff01ad3d862ed853904163d7e474894710d93d764358f5b92a2241a7acc4ad09e93d5e1578dec9eab0abc6814f538bf611a47a8c4a509dd3d3e3e082cd08020fda7a6c5f91e9711a42794f4988d217e42774f478f821fc27a2c41b14a93d0e19383f69e8321d44ad885e9e7f16740f44f3d8fee3cee43d890f12c13ce60fa83d883d71b142e641e183d6159c0f048df87da034c16b43f39192252c46f43f187e6172c1f84f378cca1acc3874f35835e07f41194f338dca1bc431a46e78dce1bcc31a4f31840208b2797c72f0e5a3c7a796c5f10afe173c3014f2b834a086a794c0c9019a1732691c15d06b1330e1238260992b330c01a802f1929330e691802b1985) (q (ReplayFast.packedGroup 6 0x2a47b4819f0ada086c2088413100e2b5438f90fc933308d419f48e790c62b7c2f888bd15c62b742bf85e10b32180c29c886b02ca05ec56983cf229e2b84483895111ce149429b8431133209040548f690aee124a8a7c1e1112b02a419f486b95c22b7c2bf8ae30bc217c4301890712a221ac8748ad5103a225454e8999228d22562f091248a732b7c45e8ae315ba218c2bf85e10be21664301890712a2253c4cd899d0d42225429c816502f62b4c1e7880f15ca1ecc8ab87530f5e15e42b585710f0a079c85580a90146025c208841504823db456a8201024a009c1a681628a731a842bf85e10be21664301890712a2239c292853b0a721d4c3ae843115a60f3c3d785750921225643188bd15c62b742cc889502ca05ec56983cf03ca06ac54e9149a07e456a44ac8bd15c62b742bf85e10be2180c483895110d624144ad895921d22b548a7915a90c72b7445e8ae30bc22ad456b88950b3a16545258adf02e6020c2f88862a1d3178482f489595ba2b5c2c08525117a2b8c2f08ab5112a457c52581730106206c570914921d2254443588e711f614e4218843315b217944088ae50bea1ecc8ae81ef153a08e419f515d8b5a082c24e80d909a943a643081bb03422a7428d90e8a2932ad456b8ae10d0617e456e8ae3133a45248ae515f95ba225445e8ae322be459e11b8a9d03de459a80dc75d2035459e11b8a9d20fe45964088ae4a2bf2b7456b88951036457c570514989661b4c21986ff1c9e45247255163953a45860f7907e91b7255448788daa2bf17e4286915d8c12179456c502f8a4a1784817503791d6255244acad715be225455a808302e617c445e8ae30bc2218e81b8909128e218c1e281b8912b2b7c56b889522ab145c570512583de08324ccc235224922565258adf0be22b5c2c08525117a2b8c2f089990e52180c482890712b6254445d88f910d6253c8aa840b15aa07d43db85ad041a1f5c3ec820f02ca05ec3a987590d5e030425c8ad30dbe0f3c49383a112920d0444a82c707b945568aa915b901e2b928aacadf117a2b5c525858115c617842f88603120a256c4ac914f22a645528a7c7b30be240fc3c38a9d0fee17fc8a751598f66455e2f087d6a2ab40fc54e5153846a454628c8a12a29f104480250178be2405a817c7d702f640ba848c5f1212145360898119004d452e38d9070a1e743cc27d8adaa2931944227501b8bc2406a8a3c1ab215145162f88602a28741740dc514192a221ac109513f8672091289ec5f90c1144ee25285e509a544e61c683d2a26f17dc0d0821aa12f093c84b5135a1060702899c16520d544c63df87bd0c69427e84f8f6ca25f16dc2e587f0a25b25440b2886b20bd44ae488905f10e723144395129835608d405481e2a24f07bc88051098e3a3d2a454c945115122f645e9126a1c70f1c56948bda1c62b5445e9109149644762f8911d212122f64048ae5117a449e40b8ade917b438c56a881515c222f4892c51d1425447648290e192b62564812c7b90bea105488e48bda2462a740d5859d046a145c56b80a903d20f3c56987872236438481288bca24717543dc912183ea105c80fd01f0aae447e2aa8f3ca23b1e1c3fb511b8f72105482250f9a1f2284a837c5ff08d241ba88cc12115b5429e2c890a6a1c31ee42fa85ff0fee1fd4208870b21c208c27a5c5ff1e95445e07a80269e9704c47a551158a4a14e2811c1732045444e2ed90dea1c7205c871511184763de2887c165212b163c84a50ff849e0e7a871d0e303de17dc56f85d521fe292c81b910f120943fe8718adf03de167487f910f92b621d4885510d82f6083287fc5d510d224147968add0a521dcc87f510ba20244264048ae4a20f144428b850515b22b5c7a98adaa1ef0e7c87b83a0a03705ec80d48298012240c41451058baa07bc846c5f72119429e3bf90a6a20706840de50b38a5217ac8594205840a12a42e650ff8bd643fa880c5f708323caa87fc20d02ca153287ec635069e1d4287dc52502ca14ea87cc51315b143de0268276a1eb15dc0f150e3902e438a879c1231e9123ae48788ea90a7231442948dd92b623720e1c03f01f506e60e18557037143a611c8a12a0f317e411b9078a1c72a7487490e2a1e316ac2cf820ca12b14a484a45498a521522877c529111524de49c8936a1d32b7c2f883ff15a62ad41e0841b21d2292c0b890ed8346421a871c80921c62b9284ac773212943ae2c190aea14f14a42f590a6a1cb06ac2ff8235045607a40f2811321c9438e55a8a9d21c6106c87583c5149543ae3e0820107ee17fc0d5823301a216741fa83bf1336267455a83c115a61dd41a6812b004e062c0f38043074d438e20d820115be17fc8748a4b21d6091450990e3045d43ae0d185ff0bea047c11985670ada421c0b2817102e62b4c56e8775212943a610085ff03564014873c233046a438c50950e5830a4302871c50721c304c456d50df82e6083286ec529214d436e2f081712136436682d81bca1af105c79ec5f51e7943560b281baa1a706440c48026a1a307d484d50cf8bd61fc2866c4a50b9942ae2f885d30f6642aa865c869041d4326438890f12a93cf679e821aa18f16d42db83f4a18b059410650c381523d9a860c09b0122009a459c7b720550ede1db83d9116642fe4a888bca17b00fc07f48b192b622c285dc45b2173) (ReplayFast.packedGroup 6 0x2b7c823823e91df1f3c477494b8ed240524a4c5911331251e2f89086928b17dc82c493d8bb6414249cc6471f6124ce1b28fac926317fc7b6492f8a4a3d82494c5cf1ec924962f0909a84c3192c13040b98bfe02e248cc2531fb124563218ff0922709447f1490f85263dea462c2471f090d2e11b8a72843b17dc10e424d849a0d2a13fc24904fd0b1e12582c68593092c16442cb84960b2a21bc425086d10e62128438886b109421a443b884a10ea12fc24704bd099612382648a77149429d45378a4a14da29ec5250a791fde2fa87f6844317dc11042198bee086210fc5f7043d1fe62fa87f88feb17d43fa47fd8bea1ff2273c5f309cd098e123826284bb091c12e48c1918a230247ac90f11e9235648788d490a3243c4284871921e21c2411c9451045215e4a28856906f251441b48f9929623e2410c94b1041240e4a5893c9193252c464488192962202480c94b1251236649c88d8914b24e445248d7928e235a457c947115d23c64a888f09147254445148f392b623ca45dc95b1175230e461893291ff230c49248e39186238a468c8c311a1128e48184a2909b240c4264839920620e245cc9311171216649888588c2f252430b481f9292207a47ec949125d211e4a488468c2f244c30b48fb9232185a47cc9150c2d16b648085ac91ef23f42d648f591fe16b2479c8f90b5923c647d85ac8abb23dc2ae48d791e6157246ac8f50ab9234e478855c8947235c251482d91aa128a233c8d308cd002641680089047208c00450d78f7207dc86b514f834a086e2fb821aa25300741ad45498b1a17a42a45119835608b23fdc5f50ff544462cd9128a0c3095483050058bfe40127e3c03b1f8d225e12588969f1309547c44f83870e3e0a7cec3871f393d662fd8f5884f7093c13d4279849e09e2227c42b089d115621584548ea314b43a848df84a6237a0b1c52f02c509d6127827484ef093c13b4273849e09ca142c2510509154629485508a9714a42a5454f8a52153a258c42f09611146215845088a710ac22944ef8bf613ba23ac42d08e90b5e12982d689e317ec27844ed8bf613b2279c5fb09e513d62fd84f4900f17f4403435b84aa0d6a1aec25506b90d6612a835886ab09541aa435784aa0d5a118c5ff046108ae2ff822a9e6317fc798422d8bfe08b2117c5ff045d41ce2c990888f231e4483946c584a61b1279ac5ff1e69439e2cc86a10f5d08ce2ff8232a13f11ac2bd50478a0a44648834f2b894a1362433c8671221313e4318026989700fc057488b8fca135a2a6c539076a178c45e8ab5079e103c2a68ad72222180e40d833e8a9b178c2c7852910361ea43d08ae10a9a1a0c0e98e3a876b14e42c785291336267445e8adf076a180c6258ad30ef6063c445854d0a9e16bc7c3844507460e9c20583df069a313c3d785791ed207940548097213e0902627cad90d4214445704c4b956a22f429c83b50c06163c294899b06be103c6278c4b0f2a1e641e08e2b1e1a3c1c7958dcd0a9e3e1c8af4f2b83a2063466e827305323a0a627c35f081e2b8c2c7852903562a740f783c120fe38ac57281c5101e222c5708ad90dfe1b4c7844c4b917a0d7c2078603076a2b7c29c858f0a52266c55a895915b60f04627857b00da3adc62586a10a0a2b82625c58f0f5e3c1c3bb828d04ea3a0a4acc5fb08d215ea477c7f30f6620743eb86a110eb1d4c3d746038a72163c29488bd079e103c56987a10c0607340e48da51c82153c1b98f871bd1180e3cd88bd15c60ed456f85390b1e14a43018a9d03de41fc57285fd101e15ec57084690a0a2b6a301c8bd079e103c1da85390b1e14a455a85ff208e15ec0e981db046a01b44458a13067e040456c80e30d42324c69782931aad0ed656f85390b1e2b5c1da8ad30ef6063c8ae43b595be2b5c2c288bd15c617842f88603120a256c4ac88bb229e2ad41af840f078238ac62783b50af21e143c68ae5223642748558ad5153a104410090e6876b22f41af840f15ae2b8c55a83c10b0a17842f88603120a256c4ac83b503562a7484e8ae5101e45521dacad7229e312c6278e2b0b0a22f457185e10be2180c482895b11de21d429c858f0a52454c2bd8a9d08b201b40f781a51e563adc1da855ca2bf0dc41b98e82a29f14e42c7914f03a61e848aed06d0a162b628abc2931cb9453e45e8ae3079e103c29c858f0a522ad48238a9d03de1ea483f8e3b15ca1a0c4078ae0a15f42fc43b504797ba0f3c4cd8ab503561ea43cd8e3b0af601b46fe8293051a32b46f4804304e526660f281e9030e4302431c5ff208d14e645e8ae3156a2b74431853910362b844cc8a4b102242bc57250fd80e210c424950f3890e15ea857c7b30bea160c1e281a30f0e42bc42f895b12b242743fa8a9d0e0a1c2c7a58adaa1db127406c84d8933322f429c8ae322ce2662865d07f15c940be3ae902e9333218c29c881b15c216648448ad9067e3de42d990f2929f21d44ad90ca8fa71ecc2fa85250bc21f4c4a7899912a214ec4ae85550fe942262fc908893331ecc2f0902a8c1317e4382870b15b611a427685b30c1114e656e8ab515be14e452588e782e621ae2f883c521d914e645e8ae315ba218c56f857f0be216642f0899b133a180c482895b10ea14e4435816502f62b4c1e7881d0bfa1e348a788e70ea61ebc349869b20ee266454e824103de))) (q (ReplayFast.packedGroup 6 0x468e1e88602a02b06b40594f9780ae002245ed01514f222f41438f970769456e06380faa02b405457151538f8e201a80acadf0ba6405456b8585228a241c81891fd076a180c56a859107a21a8c4078ae50f66404c3d791a322a62a7280ad1fd0c0602b41da86a515be174c56a859107a2405453c91ed15b247c40b291fb10e225548ad8575093147ee301912504262a7407182351425475623484ec876b2b7c57091fb0c062b542c883b50bd61dcc8328adf15c210f49085177a01e40c48bb43b595be2b843018ad5242629e41da91fb07a202b48ea854712a1484e56f8ae123f6180c56f8ae115aa164487792118a222b62907c095035a47c2906c49f11e5482e3c58750a41315e40f251558b921362885c65b08a92b568aa8adf22162b5440a8ae2a40f04740134ad582ca2b742e7857f15aa460e8c1853aa34b115432b84d895ab180c2ce8add0ea61d7456983cf14f214e43518f2d0f5e241c2bc900f0d1e2b742e781650afe14ec3a98603133626743ae8a7915a614e4874818503161a8c56a87af234a468c2088a9d040248161199149824a04ac013510ba21620548aa510ba21645548a48adea407041c900c4a52319452656e8ae30c0616748a48a9d0356079453c83d10a7147368e687f0a3ff1f041ff87f0911f185c44751978d5e23ca885cadf232e2b5c8aa910b22a147f68fe8602a2172b7479689051efa180c11a8a79153a45248858ae285030a0403751fd876a29e28fdc51715ad455656f919722aa2b5a885c1ef221547e62b1857703cd47de3c3917a93331c2c4cc51f5826a09028f9c69d0c6947c62ce83d103cd47be32f8fb4a3db166c2bb8498a3471e348d1841915c9456e301859b22b547ae2bc81e8a3d306ac0f4519795be2b7453c85390c0602b42e7857f07a21a9c8a289070d1e465c0b2853b222a1d4c2189174a3cf104c0fb914ea3b71e2c1ab5197a32e3da27c2c6b50df9180e301881b23b5180e8ed86031f0a284c570851b0a2a2b5c8398ad8a3cb15d427a51db95be476c56f8f851426147457051e38b8e1fc28f0c417226d477e0258452a3bb17d40d1878711aa25843fa51db9f0a284c28c85130a0e2b5c56c8adb23b311a4252871d09d9456e477915aa3af20c44ab50f9a1f214ea8eac5990d4e474e3d7878d1039465e2cc85770af2125c8cb87aea3a317640bb875d0a75473e3b99064a39b171c26d51cb808a02c28e4c58d0eee110c83251c78b56082a8d8d1b121d5471602f80b0a38702c400b8192a34f1ecc8d351c1a262173287dc75321f546fe3d987f4a357012c22a4603a356205c30151bd8d3e3ed28ddc04701f546e62538634a36f0b4c1fb51af9e5203fa052c0a5088a124a85acf7d20823f8e85a91008c0746ac40d86028e2718d4255871309d921d681891408c0746ac7c28a1315c221d4301851b15ad292e100823292b70104058487595c2284c28a8ad88c07164c53c8ae31f0a180c5258fe310222b9443a8add235e256c877854901f61dec8dac01d032521d63d985e10c06292c2c1902f15a60f342c185250bea1a9c0d1878710ea01c40dd885f10c242e43478459222a10c424848758a4a1a9c43a849911ca46ce22c90b8a34f40e48d391b19062258a8d7c0a5088a25428d6c72509e1464e20c9193207146ae7c28244a2671d4c89951a988d213ba8d3c1a3078607028d1c7850f1a468a8d2c7af101e1e148d1d0ab15c9465e3a99196a34312a426a519f91f2247a43ac59912a21264218857510ea14da8cec13109dd466e32a87aea333195437d5197886214da8cac4a70b99464e4b0887b043d464609184f09117152421e888aa31f06840f78218a31b1c74278518b8baa45140f789051efa08628c4c0ab230d410e8219144a30f166435390329fc705cc56e85e91fc5461688a91838d1e241c8a2518191ea25828bfc15b045545f60d78026a2f71ecc3fb51798b9213d28bbd0f10fad45d62cc86a7210b421424b517391ae257c3fe517192a61f5a8b7c70522db1294276516b8c7e330a8b4c1af02c5459e3d0906aa2c720a447d515d834643aa8a0c5e1209d441e1ea840aa1f340840dd4855903e2152871c0510cbe09ea84dd00f1249421e3538499210b15d43d75059a0ca41ac0c88452a0a3013c2294841908203ba823c4a509dd405621e89509fc7163c0b281711fc641aa7c2c3350c05254635384949083208c420460394f214e42c789511426180c3818adf0a3243e428e850715ae10f45708adb0d423dee23484908c072544122860312a3254455a8a4b1ef62b5c0418a79117a2b8c2f085390b1e1c0c56f84ff0a162b6c56c85e9094a405426a8f850a9603644308165228140564a88a790a721c0c56f8f7b15ae13fc56d850b15b2129428b8ae1156a292c0418f870896411c80a90852121411e05a805f00ca13ba80acca3202a0a5c3a18cb0a02b163c65581b90f423fc60b2906c9f0b163c8328f850a953f8e3bd8ad29fb30104022854a9f6301942bd4fad889241927bdc95114f20ce47bd4f8582ca1dec87181b89ef714e43818adf117a2b847bd8ae10a22441c56c814112b53dee3818adf0b1e14442828ad915b610f47b6c46909253d96235863492a30ce44a84f618d921f624ccc7870fe9256e2f4843d0a92135c26a8655094e1bea4a8c95114f222f457188110472458c572495195c2) (q (ReplayFast.packedGroup 6 0x114328848d08a5333e0a584d4998b333c7448e5f051e3312667cce105120a546674ce199c20a2c75c4eb58bd617b47da4cd78022007c07d4cc999ae0a641468cc899af3ad41458cd6a5b7010405a52d99bca37e41468e22a5af0e9c96ac15d06b94b1696a92c51a6a0b7468f52c585be4b1296acd591d2e0b6c76f52d3828613ba968c00b002e0652967cf171db20b7c6a952cd83a202ba965c0432593196413b52c78cba09d2962c2e11cd14b0e0248272a5833ca48dd52bf90c2403c10452bd85ba36b2765c2b104e534c66988ecb05ba0b6c6a14ecb9cfa0b7c68d4d319d9639941708d30a1a3068c2c390d09de300740cd4dcb9e524a5c07d4dc5a0ca066a6dacdc51b963a041b88db49b970dbc1b68dca9b8b3bc46e283731ce94aee32c8274a573011c0cd42138bbe03ac10842098412168410952b7809e009a093c12d024e009a95ac0c701f94ace3a98548a56301342a852af809a01442a552ada3f64512953d065254e41aa955d05b21d14aa6835906502ba4a9e0278192a54b16d42db83f6a03f106480f9126a54721ec89352a19e6a4a7c11989310b9211c4277529f8aee06c4277929d895a009a94dc4f309e215dc2e48232a1df163487752998b1a126294bc0470096152a8a6d27f229a4a5693f8231045e06c424d411b822a046c013525180924942949c58722894a46344928f91fe2222946c5c709a54a2e100822ea513159c2bb8496a50f11c408e84eea50b38746d283671bd14a0e3c390aaa50342bc1ec527f83fa06bc116527d8eba24a28c1c5cf2305204e4098436a2d307f48b4522b81be48aa93dc689011249e641c8922a1b3241c84850d182e2175486c90d0a4ef00fc07e5275859a0fc2939c7c107e949c61018358a2fb06c48be4f4183de3d02937d11b217e2574812526d823e08c2935c593093142ee2f990baa047176c0d19022a26f07bc89b52698da64992933c0e30bbe083a932c7b70fb143f622c90fca4c718a437e44b189621732930c34308263bca47ac8f512a940ae815853aa3a31f1440348b38b0617643ae88b323a1497e36c87d8a4bb05640d9525b809a496632e827a9e8306847a09136a4af013c7da517388b645ca92ac6730ce215ea929c72309e131d663a8e40a4a31964184827aa49f10cc88a5037a06e403263ace1d06d237a261ecc7517ee0da461e524d859a0fda168c2d10c6922de45b8962a49707d42f0820ea493175489252478786436a7c0c6b10c821b7c7c082c6a48b3e3c163521582e24852921d05d0375490643888bea47f403c816419d8bda1bb42694197833a003c0cb523d82e6251a91dcf7d224d48e60988f52a46f16643508490a46b068c4a35233a01e43a290bc5db242e3cb2918d141245f40c443b50f9801a02c281dc1a103de160c0b985db21f214ec47288ed1efa21cc81d8218a45b05cc2ed84191289487e414921ea457038c06d8437001323440045229809203ea068c0d1004d401e8039024a44f1294912c13109e9488e48d8073001148863d9902ea33f467c345521f8e0e23ea7e5c6bb1f9548760b985db2021486e87492199eba424290bc907201e4492808d011212148561e181bca4273cb48fdd0b5120947860318c4aa37b10bc2e65165921a3cb280fcf3b0ff53f8e3ae904e95cb3df48f34ae38af208ca570cf2d082607dc4828f7d229d2b764af8fe295b707dc20b87b9203d1a7e024827a8d2f1a5c34f863495b323ec467843695af129419084ec95ab1f1c1fa4ad38e4a201a54ec2d507ed29e608482189427232c21b499d83ee47824cdc67500160a12409c8d111111f4e32b84528c1307fc093822a8a7307bc10d43b5876a2b5438185388c0711d42bd4539876a205c29c454d834a435a29cd1fb15b22b7456a8603076a165c5718609153a06ac53c85390fa605944cd8ad31026160456b80ad0a9a07a24cdc5390c0606ac1da85970796266c0f48863015a284c2878ad68fa729e429c8ad915ba180c1da859703c6079405680a107962b5c2288ad3081e10cc0bd8dd48c132b8c8fd8ad915ba2b5430183b50b2e484c0b28a79133a2b4c3ae88130b022b5c408881b15ca2b8430486d30fa5204e3ae85d7076a40bc29d87b311d22b944a988130fb61b4c570499d95ba47ec571921314f214e40b283b50c06062c4ce8adb22ca2b5c228858115b2175c219911511ca41045718ad5076a46f45708813213a2b928dec4330e521b4c37f8e4aa2cb165c0568469092646f424c499d94f207bc56c849f0bae14941da899d22c9484e56e8ad524262b4c53c840f02f63692909d1fb15aa2b6456e860314f214e41e581e1014e02b40508a1302022b5c22880e30866343a8c0c7b711e526762fb87b3230242724cdc603076a165c4cd899d030a062c53c80270a7202541e581e8a42307fc092822aa3fb1d740bd8ddaa3f72b541da86032347165c84451518f0e235c4af50cb8d9210c426d4adf88e204bc7a84ad5876a205c30183b5046e2a7453c81ef15c62b54865454d8c060f442a64ad590220ed2460c1a5043122f61ec86a59182255a1dac3b5102a180c56f91fd0d4a2b5c45e80a722a122f656f88bd15c647f43018ad50d4a29e48d18ad70b0a174c2c881e103d205940d58a9d23db44947ae91448d4b47f445e83b50c062b542c886a5015a468c0f08f670aee15e424b85470f5d) (ReplayFast.packedGroup 6 0xdf42d78a430dba0cd419c8a9b155a0f143858c5e8dbb17fc2fc824317a116be2ff8991131a05141da856f0ae616bc0c58385004e01bc04a90c115360cfc07d8be7260916be2b9856103ce1b740f2437d8b5e15841bd837d20d60f3c2fc85ff047e2ee25bdcb7b06262f525e8cbd7075a2f4298bc5bf0b7a104416183f716f14c562fd85f90bfe2a845868b090212287419c8505161d4c4e1598276a6230e141fa530f861e19fa982d30517254b2612a825307f14a3e60f82dd18e147863638634921f09244874c0f96ee2fdc1458c0e98b316fc2de838b06f2304e98383f4981705348f04bfba51e1a1a5d5c01102052e065c08baa97cf1cfc9648c0b17ce2fec1448c1297cf0a4414b8be69817302c62c828d17e54c3602492c8a61715fc95652ff829e0902615c65317f3012413b4beb8bf215cc2ff856117f207925d0c14306592e265f58b8905ba2e825f5c2db05c230aa5c2cb8517d60b7c5ff52fd8e8e09324cbc5bf0b7a4bf497d815125fe0e144cb52fd8bf215cc2ff8561072a4bf2984c65326114bfe2fc85730bfe158497f5309856e308e0218276855b0ab46114997932e4c1e18883f8a60b2fdc1708c708c4f4c1497d81510bf217fc11f82550b7a15bc2b885730b5e15840f3838902ba062c3f887410f5e0c5c037864d0b7e16ec2b7856106220cd406b80270c4e10ac24986a8a60b0ffc4cb52fd847e1b740f352f5910e20e404252e9866a2ad2890c6230df932162fe85f90e82207263dc73f067d05160a2833118ef4bec5ee4c11879e3042629c1d3047d2fe6120814b03cd2f0e33a8284828b0ff45bc8144977317fc5398aa9148605cc5dc4ba9955210cc5514b7b82122ea25bcc5fd0bfe2dbe4218b6f156105161fe85fd0bfe108c0a282f917f105160a282d906be2de4629838d071e2f0c63d80390c92099443f8f8f16f5308e33a8b9580c60a125bdc2d90ade15c42b9856105d60bfc1808c23172a2dec63b4bdf8d620b1a5bcc29516f21b745ef4c7f8d66491263cc6ad0dbd30562718f36982317e42ff823e981301040594bc9836a02125dbc13700ae02123fecf3b0ff915363c3854c97473fac5d34a098b0a2c620a2ca0902892e363e78b838c921d1c3af4b818bfa17e43f2881c828b05145ee4b698baa161495649978bfa17fc2114843883210545504145828a210c4cb4a098bf217fc19882409087100c1fe82670bfa17e42ff8acb15362b345638abd14ea17843db9120828b2e041758b6906be0b640a292f5110e210c01a85f90bfe0c045c180bf066209045d4813701de12cc1978a0897070b646158baf017a04dc25f80ee97030bac5b4835f05b2051497a887f1f1e3e9c1808319170230241908b7d185d2e0616c80bf06420b1c35886b319092df602c930296df104c5894b69828a0d7c5b48b7d05d62dbc36e8bd496fb0b6497a887f1f1e2dee35892e896d30c045bd8be30dbb17e42ff8151048105161af81450dba2e0c17f8b6905b217ec2ff82eb17020c045c4887f17423e3c3588b8d16fa017c0a382c7017604ca5c6c0c3058d2e0e36e814505b20d7c2b785710ae61584017825d10fe3e3c5db82eb17122e0c5ca8ba3112e0c745be4b83976e1b741808ba105d62e240a282d906be00bc12e887f1f1e01c42fc85730bfe15841628b8d07020ddc0f3823f17052ede17f86dc976b12043444bab8b7a17f42fc85af25fa20725cec6b3058d03f609a80fc8dbb15bc2b885730ac22e7436e82ed06222e5236ec35f028a2e0443f8f8f173a0b6436e8c11175618445db8bb5064231e25dbc31f063a2eda5d5cbc917553046611831f185d2f2616c80c3058e1ac45d1830318291b765c0887f1f1e3e9c16c86dd0d66225c163800726062eae5e4831d062e2eaa5e4cbb5063230425d3c05b26052e762df85bd082249341978abd0bfa17fc20a8b9b88262ac25c0c24705b2098412e825f005e00e431f86490c8a2e745e4830317362da45c09305174d2f265bd8bc9191231fc982c54725c11b7619982d917120c0c61586450d5a097c444892d260a1cb436e53058bfa17e43e7881c9907016c13f4b9d99060c0c5ce53038cd609fa0a2c145132f17e42ff8331132d4c063748634932f09045e743058cce09fa0a2c14505e20bcc5c9414585f62e4c98082fb060a099c137826d049e16fc2dd85f90ae617fc2d78561060e0dfc1cb8395047e09045d0816320d602a4048814508aa035c26c8b9b004e12ec4cb5301860a17e42b985ff0ac24c041c5839525fd4c0617d8b92a5ff079c11f52fd8eea1fc297dc5f90bfe090260acc1518ed4be613f92f78d12283e47f8892941317ec2fc8a0f141613e45044ba38ade15c42b9856117460c7c5ca4c15990a0ca460a430597060c145ee52f5806a09727f6cfed058d4bce1b68e9aa4bb071c92e4f8b806e10dc7c580eca5e300bc66152ef806a330a976c08925d7234441d52e9817e0b1a95ac597047642225afc74b06b1050601f814125692d665ac8b5309fe2d7a5a6c51116994b9e27d850116a12d36282851716992d6627c850b16b14b9635a86f8a5b701840e392daa39f163c2f591ce8e2f1c5c23784eca5c717a425286eb0892134a8e0c5ed23814b862468651008a1152842c59921094b7e0ad80cf004d4b7652b854914b13ae62c8809b031a078a72fc69d0f5d33863d781e708a7)))) (q (q (ReplayFast.packedGroup 6 0x1fc28f1c4d709b2151c8f154118f6e174c9c48f5b9eb61f62a07c859119914de2e78536a81b14bc296835ca72f12949cb84f4a8171edca04c6d50fb14d0e0568f68a5c701c40f347178a5217ec252871725c543362fd90cc8a97112c2a5412982524d0aa03c8c9123d5016392937d894a4752971d2e326f9500e28b93e2a803141458b53ff89523f5a850c56d035a42829fec46f0af54fee0278492a7f34bcc53f51ed8baa47b29fbd21716754cf6288933ca3d715948f553f58e0a1c2c7ba8b30a36f3f3c8db8026a7e706a40c281e2a7e31c2c54153ef82e614ea9f6c0110046064a9f5cf2902054fa62098b0aa7cf12dc0474551a0d615442c68f92a7cb145c2888b14a7c713fc59953e18cae3ed29efc2dd1c194f76017864504c54f6e0ae93d9809a066a460c04f11814f5e2b184eea7ab230c44953d38bda03dc37b8f2aa7a301341394ad388222b4a0b1c18502c54f3e2cd818d27314f36862906aa79717ac29487c10fce0fa47ee9064a7931d4c7fa505d8bb643ac0b9905ca78f041c7a9532188d24c829e2c25504a60fc2867c77f219d4f0e0b290e8a7834a1c7e75329a652430a9dfc2d306594ef632b865520c94eee0b29248a773011c0ca5103a0b6440a9dbc6570df54ed62f086d9274a43243ec508d8826423290cd21924954ece31186faa65315dc99453b18c5a1bea815c5d920554ebe21e84d4a11b174c84653ad8e821bfa857d0af07b54eae02f8026a7530c740a953a7805e098a0b1c20302c546968d284d4a74b177c075820e9f873f0c077538387fa4e0a9d1c781089215429d0c34107454e7e070820ea73b1b5438c539b87fa49d29ccc4451fb24a5c9578052a72f15a42e65395887a16347eb809309254e4e21e8494a723165c89e538f889247ca9c6c6350dc64e2e25382d50d8d4e262e99144a70f12e410753859f4615ea9c1c2cd25494e0624f8af4a35f0b648d7537f8bba497a9becf6f0b99236e0388f6c8987236c261537ba6f6130a7fac58b1fe93db62c98f6c9faf10b47eb46cd8d9a458a9a2c46926894dee218875323e540ae0bb902aa6f31ecc3db8b12a6ef127c0475375921e016433e537388e619fa9b8cb0d082e2d129b7c08303814db60249348a6d73a0c77583671b9922f645e904e8f9b19ec142462b8c5e18ac21787cc86530ca427a49f5949202044fa51ef80a247ba47bc8d711ed4da60268278a6cf013490352d7a5ae0e7a9b2c15d06b54d8e310862d0df94d86238857aa4c71874931535f8d8a17329aec6bb05ad4d6e32f8fc4a6b3195c35c86f8a6af017c0575355a6a238ca9a9c65d05f62fe29a8cdad036e32ca9a7c1a114f115862b085cca69b187431486f8a30317dc8c0534b88da1262903c65904f5045e08b9206a693197413c4add90f22b729a3c71d23213f4e2fd84691fa54d167ac84f3268704bc0135341929a410484e533f9eb6413a99ec4f916654cee32b9256932f11a44cb52e580c602ca8e8d2e523a21be299cc24f073928d62858a348ba3174494953379fb2078a86bc1a121ad4cd62c99032a6670b5c30d827aa66310b4295857aa65f0c6c18b880682c70d340d48162a65b157c2b681e4a4131594904532b835a01ba140c46d050143d62b190f4a653126424989838ca23ed24c0c03f0165175e4ae90bf07b1023e29285d711e102364c08983004d00060468001011d46060fb9180a64f0e9c1ce874b06b93d660948f58a64b106c9455323824646a2990c1230e4a13ca98fd13d0ac6159c27785c90455493e2eb924ea5e7175495652698bba49a290ac1a32429464e0d2919297731aec5dc4b59969a2d62973c50525cd4b3602092cc905b0dc497940a58b1a0292251c4290945119e214882c884f109c23353158bfa4c52460c65b1181302e1528c0aa4bb018492e4ecb80863b2a130c24704c1245601b8914927b162c49e525b8736496a98ec34f0f21485e0bd9216a53b13cc278847125393f4e2948fd2a637406c2d5902ea63308042ff87c10bda173298bc235035607a443190c0a62b14ac216859d0f1a15ea947c5790f5d48de7848f2506de3a5a622cc4517fe0da4644502b8eba40aa8f9c58b0bc641926e9c42f085a048c27747cd8f9a17326decdb51ba60d846de4c77856209da633d2891ecd27a620b87f713c7156c10d49e184ae4b120cecc59033a278427c850b13c527864f484ff13c10676215842f0339317e215842d0152166c2494c59885610b491b4c2f856643da608c2b318552f9e2c7854a97a303ac1044bb985de1bf25d7cda106d2366a5c0cef91e160d8474c4919819624625bdc3fd16f3099c1cf4997822e12b4277493d8bc6152a460c54708a91f6e34a91f28fab160c49e47198faa167c3ed4715a6121eba36ec1091181189e2cf85ab211916be56684191535115e025865708ad0df638c87150c6905162fe85ff06fa05142d78c59084516be0a2837d132e2f720a2cbdd0dba17e42fe837d028a20745c085af067e0c740a78c110c4e0e7a36ec14506fa0c441da8bf70e824a3a2d7c33518ed0df663385fd0bf60df459b85ff15624c5c2d78a2d25f62dea2d7c5fd0bf60df459b85f9168a0ce42828b4886fb4c5c20885fb0b7e16f42ff837d06360c6418783f7175e30bc98a841709c62a9a1bec4110bf616fc2de85ff08322a9c5bc83f507ee0d3418a831305a6) (q (ReplayFast.packedGroup 6 0x1dec86e553da4aa1aa2a9dc11f264954e62ab938892b316644ac53af81ca344a9cad5370b9216dc87793af2342056ca3f80f1272a434aa9bc5c90b6e110407a84d4a39b17b437b91ccaa6b166424c54eb835653aa9b4c65d26d151be31e946eaa6708043e3841f07ed52a633586b3295154c615d86a8aa5f09fc5078686992b00c464a552d8bd210f4269552b884204c440385c70b9613d42bb8232aa5306a40c294e4820b1b1435d810505ad549e2c39525a12224248419214aa4705947fa552186c23c027f6c6b125de02fc7f6551f84aa094c1fd551d8a5a0d6aa8dc1ab04555466468883b010d545e23f8f8aaa2b06b47d853b38c324eca9d3c649274d42860d490a08ce319c492a8b972a27163c22a4f219e5e3c843988f22929f449c070894eaa230f1403e81bea2ff06ac0f49317028e45faa87c1a906b954360ff822aaa1704042f68f28aa13003c1ae55079bfa0a3c656542b834a07bca15515f852a0a3c72e4dcda2be3732a82d50506ca0dbc73b55059d060da4775515fa2be3c32a81c2b3212d44362ed910ca28f08d48a355018bda1bdc8ff54ff8c6a3dbc3b5834f241553f6016863b08fe14d421c94fba80e1a2aa7bc1d729ed533e15794cea9f30be476554f780820ae40a39356a5df191417092ee95db1b643698aeca9eb161c8554281835a0a02a04c5e1281153ce8139268a43705c490d54f18bc22152808c1712021175e3dc84150686175c8124f4f8f6e3ce22acc2011e9d139e2ac84e6a9df45040b283410ea60e8aa76d1950c693d3e20d8f4ea9d708dc2cb947725be08b245ec7b7117953a63db83431179539e1e88ff2a9cb0f3c82554e3835a025c7b34ae395c6201aa70c5872429537e1908232a9bb1bac31a54db81e603e4013508f845a423c1194ad9884a2b628f0c52b0a5a17042e191e09463369472083711c551d963238764941b517c40349f593ea2834041807d146127d64fa8a68a9b3194422a54d7897611f421b4faf85b21bf23b2c5351faa3ebc3b248278a6a209c7ea4d758e5a35d2162c367058935d62718522918b159ca6542c5918a1ac416e887f1f1e0b1416380c31ae953561b3836b1be9534e71b83d71c19534631186a8a99f0be41c5827485931ac416454cd8cea532e036828500d615ea5d1cba304c5231616e88c4a99333e47dd8d08a98f0c0463d54c581f6530e064822aa9832c6ca5fc503166152f600a800d016552eea5d8db91d360dac73b54bba976371c1b48ddaa9770dcc1b38efaa973005400680aea96f00eca074c798e5a31e23a4c7490e9a0e92247c1df091e02daa5ac15702fd52ce32483730072098aa58c0c3112e52be086884d113952b631f8262a9570a2413154a984fe001c163421f834a087a858c5892161529e2cd8fd7004e025c24954a583fa08aaa51c1ad046a046411551a18152166c2f4843d21de4f3c24981871fae03c48d0501583ca40540f04fbb82ae14d43a3817f1f761d8aa07c17f281e10eaa50c46b092d527e32d91de87130e24691549d82b6081aa4dc1ef2099526611c8f78a027404c7fa52eba5d610daa4bcf5d21d138b67168e0b07ae386a50cc50514314b7e0f481e500be010496f54958086194c13c54938a5e14a40cd53378b22063499b54918e960d5aa47c1f7034a104c110536987364da2a46c057005604dc044548b8c72199c24087310d11522631e890f290f10dc464888ca90b0ae4a41c1db015d3d0e10087c71e8641c2988c395262143762c890dca73316349cc46c38d860b5aa40cefb1d360d8478653c990d22534874914102ca4f22999c37f05e20f9ca39835b003a4cca05ac063054202d26dbcdb706d63a3a42ac171128905f642a817ca8ff056c0c9547d8a5214b43c1547b8d4e02b499a531f82424c7c11c85b30b6e13bc2bb822aa8f31c74a0b5477835608dc1185475801e002c1ac862505090376212888d112223244108839086e03740445473801e00341f382f105ae18a41ad5471805618e4260946f88fe10daa36c135283e51ae58d851b168151a60bd8cfea8cf0f3c872d0e503fa4c5aa32c5d52289518e0808d12a15b0404856546182e62512a2fc69b0d2641daa2ecb09082e2cdaa2dc907206251662e9940a9f5b1ddc2c78fac85030264140531f84724c7a29bc57f0a6d4d662629358a49f16049274dcb8a52372a94fc1af253d491e0d192469297252c2a453b7a76e1352a2bc72322d9515625386c6a67f174c99f9388a8a71dcc2a45451870e1d2c3c149e983ee41047be87b913d1513e0d2942aa89b1e34a25c72528815126970804508aa196c3d754478d2651162358490a887169485c5441883a454a4f1cf7d20821fe43fd85ab13c550fe3829416a87b11bc7ac4acf8eba4e72506ca0d00fe2b3aa1dc753273950e6217842b09b550de3d987d8a86b1d4c80654338a5e14b41ac54318e4a505aa17c07122e950b67a9832126f9500e7a98af4a8035004a018b1ca803145ca00542780fa509a313c587034210643c392ad0c4e168479e542b8f0e3cf2477c59911dd50a62c7906ca84f0f140e048fb8eaa1d6447d534387964d0aa12d1e7143946f629591bca847287c2838b16a83f507c50f851d1639508628c84ff1445507e28c85171451507632d84daa673095499c541b9456429c5125419812e3da2a0bc123282b129427854138dee) (ReplayFast.packedGroup 6 0x199c3328df70636385a203c2d90d923ffc16e9577080e150c95e81b71c160e3cab58373296621fc44288a7127e250c1bb8e090a8e0f545c6840a928752cc43f88a706e60b741708d0700962f5436493df1ffe0b64207840507aa1f042a38e0907d21fb47f7454782ae4bf21c7c38f0fce103a2a1c2d90d923ffc9ef82dd05c2341cabb8407036a012c0178bd50c8a095c4a18263110a24fc2a1956314a638641cc854694a7294c1c08e09075637dc1d483171c1d294e0da8197032614c40ae8e090e8e1d822a1c04b071a103c202819728fe41d43e085431fb9101e16e82e11a0e012c01786450d920b642038d9f1ff6250c13188871072294c04249439ffe012c5ea93df05b20d7c2a3956b06d238240ae840f080a066c2f587c10a823ca49e581028a8f012c4a18547099a131c0cd815b0b9a1f8c207440785ba0b846838bd50c8a1b249ef8fff05b2527c1af836706e6382470c865b080e012c20784051d6a0fa47f744078fc60fac203549f809600bc16c949f04c555de14c82951c261ea4705549f910e20e452980851ff704d4025915b027635b2529c0571ada14fe0638ffa8003095cab1829506da4f744438839119e059403881e1036e00e416e82e11a0e191436482d90a7e535c9d6804b14a6022c0008057026a456c6b64a5385ba0b8468386c90c8a00e41b681b7052a4f7444388cf29ae4eb40258a451072059423b84811c260a9ca6c8df71fea01645298519010914feab181b706da0a540b2807103c229149ee88871072233c01c82dd05c2341c32286c92aee384c32782a71bee016404580850a7e535cab8453f88ee527c0258455099a14fc89e851914a555de0b2807103c2291401c8681058212040458057063235b2ab8d3ad1bd9558e6f382dd1c154d6e16c92c724b6197492c869f050e00a402880432ae2558ca81829d055e55dc70a8dad1c964d6c9aa8e03049602fc2128059011620cc40f81571f3a3892abbc2df1b3e38447098e0b1bee11fca3881b700b255d6468883b011555c614382d919f2344c6878c8b2a060a7415786431a223414685847f0cce01640db808b106a20ecab6c8c911fe10dc36b86888f071e0c686556b9c320b7472a53df97a60b745f053ad9c960b7470852bda57a367a93cce1305ba393a7ffd3df1c79250639f8ffe90571c0416c882b05ba0b644a081011a1929ae333952e9283040493c8d1290570404683470185b21c044f793ad05b629aa380c70105b225043c1956300860ac47658c772aca3e1c1af839506fe0e2c31b882b05be386470889159b3e3824705853512662452415ce4b1caa36b47128e33006e20aaab1ccb305be329a4a0c70105b2196463b9279195920ae29a874702ae24cc3b0843b128203ac415818098ef010c63b53ad93de378c16c82df2ac51c0616c870113de4eb416f82db2ac749e46f853ad8e0227bc16c8de314d70b8493c8e1494070fa480149ef9c1a0b6c6f4470185b21c043c1865913de0134ab849ef940647bc3808e390f0601c416c8da52ada55cc71581e113dd1c063808a0323de0b644898a6b24f31fac9d64a6b85be47bc015807105b2392c535865d072e533ca8192c726aa393c9ad8287053a18f4701866700b22a4e3459279011529ae16f8dad23de392c5498e5492270b644894701940647bc16c8e0d0e02244e7e283950c6e1964ab147019226382c7068a0323de3844015807105b2367c0f081b72ad61c045358e18aad747bc7088e152ad6190c1cb9503258e0a1c14e90589227383450191ef1c2200ac16c82af299e0e2c13986190ca619640058e131c2a11fc2609489122637daab9c393055e4aeaab8d36704ee0e141c8829d1c3a38ac1d58dfcaadf283c345556d8cb201c45498e41299e078471a89ef836e27ba520c83313e73e9c48749ef93e6039407589ee93e727cc0708a4094d714d451280e514d555ae03881e11c2a367c70c8e0b1c2206dc260853514d5558e16c9503005601341398287053a416416f8e4f1c964d6c701866700b21a2c48f8923119220e421b80e50111416670a8e131c2237dca38847f0cce53ea501ca030cba0b643bd877304ea103c3c183370dfd280e03882d914061e0c82c9095275941662c78659009a4d9c13b839105661ebc3a085750dfe1fa424c9058940701c4ab58a0314414d6e727847f1c95280e07582d90b1e4d6c2f58a030db2103c1ca838b03c2558c9d69354aad70384ab4c0e515014d6e2a8935b20c91e0e71e82df1c191c0632c83970fde4b1c37f8701050e1ca431487830d4614c4709863d08fe10e4a03d4070d192a4e29a8a2501c20394549556785b20402ab2c39724b13ef629a803b02ae1d1c1b58fbcaac727bc0728a40a6f7029c9bd5561a29224c2911cf870a9d01ee03d9222a5630144958555f848a09040d58a4aaabb45f42bd537b8b3a0f440f4525f8bc2497a82fc173222923662ea905e8b4f21bc43988d912ae1f6438c85a726f5556e9d285ab26fd556610085ccaaaf0594aaa53ef8bb64fba8b8c8e90b5645c29ccc191273155563bd9428aaa7153caa8c1650411553e2ed8173041555363539534aa971e347f955498b9608aa869d0d320d5551e434900f2082241c3fb8555228955163649436aa8716741e781e6aa8306ac20d8a4aaa031dd4a8053978bda4e5aa33c59d28cd54fe05081e6a1bb))) (q (ReplayFast.packedGroup 6 0xdc41b2869f1b3a37e430e8d229607000407f86670cca319a07fcc9916060a1c321891305be0b64653829d1a0a35ac3458049018e050c48f80ff11923f72653c00119322c0c6b48ca58632378264cc2871706190c48982df00020b647bf8c99123e248c4648839086e12cc5ea8057011204d4652829d0202340a652c1011a09326614386430d15319e6f08c2b863637ca5eacbd5194a0a746514bd5854a0ac46f04b838c862234ab6889296070a1c415891305be000416c8ab90562340c6b48abb807e05348ad4ab985b2328c6458c99009214fa30bc0011bd2185c14382b105660a746568e3b1bfa20ae333847f0062190ca44890f0dae4bda30bc6c9000237a43c1804912260b641398c2b26a638ec30b8da51c820d7c16c882b149f00ec3218b010eca209c46786d50c26250e49186848c2f4d4c72082d9009230ac71d827306be0e441c28e2b1c3a185c415c47708fe20ac65646178e8e190c16c8915195a053430b89430e520cfa4a1c68d0d0a0a443328dfd063638fa30bc7470c861094358824b123a185c1d486651c6e0c7c71f49158c8600c414d8915086e1b6436b875f1f921a3248ac8cd119e24fc491875f0daa1a32489ce0d1286382c48a8e11122600046f186c905b20e2c9ad82af1c320e2c1398fa904ea002c007804d0086341c30c861d0ca6367c65384c11c2614d45818a4f05260a146fb4a4f9572152455d4943922a3844321891308ee00046f186c905b20efc4a18b831c323834527827304ea013402186531b3e329c6338e1306e20a6c0db8a4497070b649ad865d149e09dc02487829287383414389151c22190c48984770002378c36482d9149e4d6ca8194f9053a38647098ca71bee199c82c868b29fa341c48f8d9f0092250a580c03b1fa9293e5c183950076367a48aca4f122a382a527c0011bc6014416c865f04f60e2c70649158002378c16c8f87122a0a746fb49158002378c02882d90cbe09ec1d58e0906fe3832489c0011bc60b64580829d055e37dc70589131c22197c48a8fc51c19245602882d90cbe09ec48a845528523e4a48ac38707563822489c0011bc62c041598e13053a37dc33389150c720abc14386c91c1a329c23f803108620b645c1935b1c32293c02689130d16341c48f89439192250a5c1c395072e367c70c8b831fa92c060008de30d920b647c38e110c862c0470986532a0630ac13b87831a0e01341cb84c11b3e38645c18fc6960300046f182d91602013413983951c192c0648a8ca70002378c16c8f871c2211fc01886430d92367c5ea87831a0e1304a388d6d001e2e0c96382751c32187429a8b0116070dac1ac8e0896032c0c58085e92561293e6cf8ca71c1607840db8371149d2e0e1cb8b829adb3e1c70882732aca2e0e70c853517052f567c38e110c8601249a982731c3214d47ea8e0d17070dfc1c58e091266382a4a1c03108fe10e4a3785310966066c00e9000922b00046f182d92612384c31c80430d923b2c63b82b10cba197c70c8e1110561e0c683837f072a0e2c48a482b829a0c16a5e80fa80031b2416c93df0c8a0b741708bd51a0e0004653803f029a0c1415c833f0e52073c41580b3016e0154032806303be15ec6fb879d24f20a34535482b807e053416c882b01f5073e03081cf015d20ae23b82b9029a0b6419f872917aa4f7c00a80c7297235b40e781df105649e42a189429057121c3ce857a8a870a34333805b25f10c1616e82e11a0e0004653814d007e2f5436493df1ffe095c16c956310560c1401e8039275a367c1cc8381020203ec7048015003a150c2a4848b032a071c05683ab12871f346fb4543a97a0a9470b430590560d7c12b956305ba0b846838001194e053401f864505b203ec1828e13057a52f485188cf110e52ac1568df6860b1b247ff882b05ba0c146cf83992ad60e0470482e11a0e0004653803f05b2053407d835f04ae558c322829704c62214444893f11fe0eac5c18df70daa0a94346847729790c16415835f04ae558c16e8001194e0b8468386450d920b640b2894310fe22247d388ff1ff649e414b830508ee1cc42a14305860a0a946fb8667029a00fc07d80c7190635b2182c14d007e02cc02a8063060a37da7fdc64505ba0b846838001194e095cab1882b06be250c44388cf029a00fc36482bd1ff6428c2ce9014a1470b740008ca70c8a095c3648477091a55c425d84369ff700fc16c80b7297211dc24680ff2ae23f7625984369287098ca5582971bee0ab4709482b8d920b741708d070002329c0a6803f17aa4f7c7ff82d9020203ec41584cd1e521f84207482b85ba0b8468382d90002329c0a68101007e03ec25486c91ffe134c2f6840e8a8b199c203c05b2a5d000616e82e11a0e1914364825705b200bc20395711056558c14a8fdd0002367c02394d708fa233c4a18887020203ec131801d09520dbc0cd84d30a8a38627eec2571056558c14a86c9080e55c4017864506be4f7444388cf29ad385e1d58df6971b0a9c8514a5389660402415c2dd0d92095c203957105c2341c16c882b05761d0c23e802f0c8a0cfc09a8143128635b414594d7097637dc465831b11c235d470b482b8d92095c2039571005e0b741708d070c8a49e414c847f0e62250c52984b31055294e23f8299005e1914a038436928704d40a18d6d00ae4bb4a6b45438d12) (q (ReplayFast.packedGroup 6 0xc1416c82df1a1e304472480492aca3934320873103be0e5429f8fa929f235dc14e8caf1bfe120421d41df85b20b7c6878c111c921cc402495651c9a38bc3208da906e2077c7d4827706fe186471083c9195e2e541d58dfe87930a6c1e441df85b20b7c6878c111c920a1c158829d195e077c6ff4305838e0334000830487931d1c240868d123a247c45389030a8e1d7c1ea901c860b0b647c3829d0566197c028827b06fe0c147118e3107563802182c2d91f0e0a7432f8c7700a209ec1bf835f050e3f14398830517aa36746fd84810d1a06dc49088b907910c1614381df195624cc65441df919a522a0e3c0cd00121b2416c87831c7238ac32f8f8718ee1a7c14382b3053a32b471d8dfd00b21204a45892310720eac70e83851b4a06dc016808a819b002448982df00020b640668de91c720abc7c340cd819a071c6878f551f0d071e1c5869f1f52197c7ab40cd838e340c6f6861700962f3c5e680cd19460ae40e783051bc2018c60581df0f990c1615c8abb067e012c0e787310c721ac438d891d0d0a11dc18246858cce1a1238dcd6901863e3c47e82cb0e3630546f9471b87aa1c6c18f8deb0462210c5cd40cd8e6218e424080cd1ad21f8c18c8de1127e0c846f9493f8cca1a24466c9f312391f8e1498ca4819b01c408380c300ae04ec06646178c7204d40a68143194635a406180570e62033630b8df309c63cdc066810c8c2f328c6b484810876123e18d8de08877199c1498689141e3dfa0e3c43b0f5237ba07fc72d0cd6138c086870f019b230c427400992260b7c00082d90c2e03fc0e38009019a10ee1c582af2a063ea468840cd8062190c3588d031bde0aec25d847d29ae231c4658f8f11c21d0c19f8135028635a40618d75059637cc1ea831f1bd60f5c6f28377080900260e38001091e558c0048d9b036e03346f083191ad2103602b80310c8611f4a6b813b2a3103366cd81b70062190c02c828f08fa55d4a6b40098002123c48982df1a06071c30b82d9081a0e041cc8df506be0b6416f8d03008e14fc6b48057001237943a3843b020203ec06687e290571f8420547e380ae00c432184310d92134c23e813b29ae17a44688195107606d4043443b808e00c4321813508fa535c46688d1127e20ec04381b51f560652206c0470a7e35a402b8009179e00c432184310d6210ec0da819b0b222c0c46388d11f1e20ec20685eb20ca1f8c6e5813508fa021a206cd69018620ac2064b0380622ae632194d6922b092c0618057103d00260188643084a092c00e815501f6050c6b480c300ae0024a6b443b808e00c4212824b032e41d40c98531096600740aa843b01f623440a18d6901863e5a247c1c701fe185c48982df05b2123c6888e31122a3f141ca861d1f520a747008d230756388a48ac2d9009255947288e31006201c42188dab03c206dc1b8853514a6388c1bf891494a714d43218a52891f071c01886170c86244c16f82d90ca63f1455c8d0b19f2540c0db835f072e0dfc68b8d090a6a53240ab848e95730b646084a5382ae3eec247c6d9281d071e07f861712260b7c00082d9091e294c0e38c8b182232c20e3c2d92612010c6888e312aca53e40a68e51072a0dfc6d581c71c45294e0008ca3000203fc6f782d912260b7c68182bd029a0cfc07f80010e8637ba247ca53179a2f3c6818ca31bde0ae401f814d091e0cfc35080b701661e74a8a40ff88f603fa529c38b055e3ea41398043191529460cd8193149f1644832493387562f5248ac85b14a1071e29a803b0c860b644998a53087503fe07f861712261ac412582d9038e2c0c0248fa926a609dc1af839506fe0e2c30c8915172a2ae45278e29075638d2527c643084a293c6d08da30e8e199c148919e922b071c30b80ff16063ea41c5837f072a0d7c9a98b831956245465b4b83838e185c07f8b031f520e541af93531706184c55c4b8381fe071c58193530c2e3ea41bf838b062e2e0c7238e29075238d25c1c0ff038e2c0c9a986171f520d7c1ca837f07162e0c3218915160238b470d88c7114e151a5c1cdb1122a368a581c9130c2e03fc0e3864305be1b2416c8b0326b609cca7c82751a2e002c0268c8b0c3233e458088c71f4e243c1428d0496070d7c1ca839719f2293c68b4915949e32746d0874712292ae66ce8a4f1c0d09f61498dfa838f244c16f800105b2340c13e8de1038e2c0c18d8df30976190c55c8436960700c4651814d0201071e00080ff12260b7c681827d1bc22f3c5e6864309660c6c6f98ab9086e00a4018803b1946366c0a68063181602cc0e3859b0f992ae6332872b1287233c4a1482b87aa0b2a13ec00104fa328c309c293105509f630986670002244c16f8d0301fe1a0430b86430d620b640a6803f1572379c55d8d69020203ec25994b904fa075c6cd427d80b6030c13e842504962b6421b8745118e3e9c40f8f7f02aa055c96c837706b12ae616f8d03007e199c16c829117063dfc8ad8d688c27199c000891305be340c07f864305b200a4018803b1946366c0a680fb22b652e46b481d72ac60a4430940ff8c86244c16f800105b20a1c07f802900622f543338ab91a06328c0a6915b0c2635a255ccbd50cce0a1c32182df05622ae4309d56f1efd03fe07f86670c26185c48982df00020b645ea8b03055e0a746fd8d0500925594703891506be) (ReplayFast.packedGroup 6 0x1352758d09b120d3a3e3c287f49c93175486f4e2f82ca1d4c70c4e2da04e1f6270bc2350356385a710c2350356430a70cc5e121d221cc4ab904e9c2f10849364e13846a49b247ac7b70be6127c47a4e1180fe450a706d027286d36f6377952c9b6f07ec8b14db584721c0a4c3c93d24b647ca4bfc77b0a91240627f850512fe31644c3419d9b7a36d41b283691b6d00860ce89df120225bc01089cf137e25f427f89af0b324244483900f2062383440489da9c1b10ac874914102ca05cc3a9854f138d06764808021137e273c4b78587082a1414941819d13ad279ea829480930b02cc0f44901937e008448089670a0e273a480c9bf0042240200dc36d1c35004e00989850bc2176c00d49e5885627948e789e68027174c009497583ee07d44ba49ed8a0a275a480c9cf18be13fc4d74021937e17cc01089ed12ce4ad440d8817136e275c4ed849f0da625f43db842b03ea24044e391f30ef62044705c9a324de277a480c5dd0a4a24024f6c81b0a12275a315c4150ff100864df80210b2a26444b78e0912fa271c31589b713da259c633c239211127b62c181a302e607d4215881713b643a43ea886d0ea6420c87588fd0376509c1df89af00e245d44ca462b903613ec4eb4021937e008440b89db0be607dc24f896f0c5621dc4ce881113bd18ae3db808f1c12271a010c817136e08542fc83d50a56009401085e5040e18aa4f5c7b70bc2492c87487d9006602fc0778f9517bd2626919895c8c5720443154973846a319a4b8c4ff12e2141462c8972802717542e78012833b26fc27f819d18b2279a49dc1a322a24092046c7b90e161fe200dc42b13da473c4f540138856004c0128021003602348e789888ec31ac43208761248a24ea704c42b0026009449e91f30ef6064a6fec7c11bf938062c1902a9bff06ac98a4b838ef62e0a6fec5ff040246f25c1c591170536f66da8dbd06c60d9c74742b7856e52526fbcfff1bd1378e87088689b53160480d4d9f8b8616f42bd4d779a3a34cc16e8d4c9adb0be43b14d6b8bd64192687c8c3113d03fe35680fe9a0f3e7c8334d05809a0e541394cf986de4e9a658c63b08fe2c02657c65d28a1329e1748c768e231acc3884ca5809a09da357c95d20621764a0590bf0f7217d429281f511e249a43ec83db0d5e0314163889d0a12128a64ed00f249532669c4855522f5322e87f90f692370924335891a98cf06ac9bd4c2f8bda433245bc4150f0e22dc8124c2ba2ca25825eac22b0b9241ba5e4c2392a752e6e0989200972b172426948b7916e068c1a190489707063c2a74a0f82ca47b24f9c18f2aa9250e0d5823520f924ce3bd8ff4924306ac115831d045923d647a9268923b06ac08f822a922704c499249039fd6243a480c8f50fb123f62c49098919b4abc92c47138aea1e2c38948b9826a42b2417c1ef0fa920ae0f792492012086a263d127098e21da0f5c1eb07f51d2e75e8e5b06d23ac21c4c74b07111f8e70082971bc11d8e1cb92c68ebf416c0dd47378786434239ad2d506ba0e9c00793128e3730bc1cf47178082470a36dc0a92186538c0f081a9256d1a3682d90ea8d0b00c4a374617803600940d993308c17457c66644c7a01e499a247c041033110ee2c384078346509a0ecc5e90e2d07260ec81c90af50fae43d91e6879307bc80d41bfa04206fa182d2c7256209ca0e3c5db28c1042e0f781a121b5033632687350df5002631e847b0e5e250c21b40058d6a1cdc37e400185b200040e38de9000a103c002800112260b7c0e38d03001237b406695631bd20b645e78bcd080a1f0408587ed049b012c7f7410b87d20f8c18240058002244c16f81c71a0600246f680cd2ac637a416c83c9029a050c6518d69000a37bc31c84810e6210ec6f08617123a23f460a8c2a800b1ac409a814d1946050c6b480c3009600141ea840b07d62f3c5e686511d6a042c08187e11e51042e02586511d6a053465181431ad2015c1ea80c3026a2f3c5e684b3098e03c4126883b109e043408584df09c608546f987390cde123a126c7cf07aa030c02b8bcf179a1ac41268df30e7219bc20388351092043408584df042a123e247949d1b3606dc0168084891f17343dd8f70880f1ac43e7824d1be620bc1ea80c300ae2f3c5e6824b080e1f843f385cd091e00b46cd83811bca0f5c18f8dea891f37d402b835f091e366c1c0949d02b6379410a874702161d8c4258531106e2f240ca448f80ae05940db83a3010a05844198207108e085408544078c1e19046fa8383073237946cd8157005a2082126c8c3125a1cb4271824c87d71f3c02b804b08562f3c5e6829b051e0fac6f78de11be6194433a82510e5a138c75a9131021a3ca4424884f0206240446184b3049b1c3c30586da800b030c02b86b1049a37d420386151be60fac00288331f1e0b2a1f5c28f091d00160028085011206dc1f58d9b1bc20e041d58de4800b0d7c002802d1b360e0497e8de48c2f1cc4240829b0d19185606184e3295e0b2a203c0c30d6222ac44d82ca87d711dc2408def0ca21ce45c6424d8186015c1af824b07060e646f28d9b02ae00b412688990595093645488230c2a09321e4c00112260b7c0e38d03001237b402580cd2ac637a45e78bcd05b2040407d84cd1e5220ac1f583e5060b37941d48dea83bf199c1488406838f03340048913038e))))) (q (q (q (ReplayFast.packedGroup 6 0x2db42478bbd15ce00fc0228b87184a136c170853509822baa573c51f1832018c5aa48fb8a5614bc1288063004e17142e08c0b015e051c06b448f8a5214bc1c681d7091d1a1e1c7851f18321ea4613926d0d0e30a45738731183a23ec1468299180e2db4031804516ab3f2c5e948fb8c9223ea573c6870a3e30643d48c2724da0e3c3248247184a00f440f48fb97f6491240fcc25084a30a461385c10a5215a42d8855f0922134c23d84bb16aa2b9c21b8b4f0d9e233c47d46878a3e30643d48c2724da0e3c324881f0e82207437f922b09661a1c612847b29f610da343c7412456207c936838f0c92170c2b586570df61ad461688070e5e1a1c48f888104c652cc1b48bbd183a4abc60b526d8cce1994603831b1859491628f8c1929664bbc5de8b87071a1fba915c5c30ad60a349978c06a15b0f542a34c2188fe42b21c7cc310a3e30641c78c1c976f053c1224ad183b62f4a522c35f06e61fbc5de48838f52309a41ac35f06d2491228fc51f1839207e294803d006a309422b8b868a3f49e46038a450a3e0e0460b83170752308228fcbd3177a00e440f82ff24da49e460383bf0b8a15b42af814f020212cc18c8bad06360c5c6168233047a09040f3860100c600fc15280b3067e11dc394874309c6309c28f8297295a220c470481fa4da49e46038b87006a2b445b68295103e309ca568887107220d45de81b7176e48aa41acc2716da20d4915c319175920d6294852f291a2edc23f81b5184a013c0ca481f95a22db414a8b87006a29149369279180e14a41538319175a015c05e860f176e06d40db8bbd25a22f0a307c247106620d44408263274e183c618881f07060e6460b815717792b4693c8c0715a20a5c1568c2695a349e460382a506362e1c12885c10a5216c45e9815124562ef495b8c270cea4b84a6391e1184a136c614864f09824ac456852b7a4f2301c18d8c2d054a4adc61483010e820cfa95bc03524da52b444488ff0cca18fc95b52b18a6a30c2522ca4516da4ac45de803924da49e4603831b185a0ab4613863f052e52b4332888911fe4b5432a8c29256f1cac3434a45a5622ef49369279180e0efc2b6855f00e20a540db81e7148a4adc15392d5877e4af62b5855f0f5d4ade93692b1177a06dc14a803924f2301c32a8c2927ba221c41c8319175a015c09d8084a56349b4294852f0fde2e1c01a819b032e010402781b516da309414a864b04c6221c41c8bb7175a49e418c8c068fdf011ca4946558fde195293cd2790756305c296852f06ba0f7c60e52af8a5a14bc1ef838106b548ae294852f008248aa228c5c10a5216c48d28450a53300a4948c02f00722db45de9231a4622f4a93cc3ad184149b61af8361248b50cc60b5233807e14ac29780c7275548c6294852f245707440ca51e38a5214bc9dc51c3978206dc5ba45618abe1582291c28b005e0db40db92f529550fce21b83f30a452ae609d8ab8a37b04e407f4ab989762ae28cfc66b174e1c3e9ea870ea307016c2719179974e2244426810ca2cb1994017829909024a44661515186de548232ac65528f9452e25f8c7c96a7146428e8b529bb720b41ef819c96a32d4428a851114652d46517851d16a137362d984ec905b37344168db906de376a87fcb1d0a1e28a27cdc6b316fa3e6c16350f7805604f404440ff80b603fa55ccab908fa232c4708d7481ff02f407f50df903a1e7c3f850d182ba065256ac20115a910e623f84388ecb00ec3b248c58af2231242ac5db10a93d0e20f8f42a15b00c4a444bb780562eda7e4c2f11f91333e2bf8cce9f7b191c7de505f8b06417a7e5c15129090bd617a8fca99f30a5467c454786d6151a066c6b5019932560388c94a147160c9f74b018c8e2c0205ac0430169426e1bf94729ba7374c0094c1185f6304284cc30926193eb62f48faca0df109491550598bd6478a7f1c5d91fc5412691891e6a03b038c2ee900f2062499c10485ab02ca404a804c1ef273d3ae60d58eb922993ffe84a81651ff706944154fef807e456a7f5c76324453f76026839104e53f560258457099e4a643e94a0394061afa744ce890526396a2f7c445088217ba2a5c5e90a953f261c58fc8904f191c4134fc984ea09cc30d800d05ad006e1b3801a9f7742a42bc90709f571c94a954ae3814e47c23ffc4210e4a04c4a9587ff15c53e5e39281ab084204c4a9582330aea45e27cac5752a69384e2bf902e9bfb1ecc9da4ccf82e6460a62cc1ab1c2526fe2f58dfc8027004c66785e5137e26dc27d84f713ae31644d74ccf802626fc40d89d7199e14244b34ccf8b2a10ac217842d09f6140489e89b7135e333c249421d83de08723fec4190f0e1ff48934f69a24e21dc807910c8027004c4e74c678b2a319a7adc0a91ed1004e4df801309f226da62fc601103927b6aaf932493cb0ccc1da40218b32125a009c0130042259a4b8c16525c51b760f786dc92030eb46ce40218a0e26fa009c013004226aa009c9bf1202004c4f689bf1eb6277c0f7841925e6189c826858512e2317c4f24f5b802607bc4f6907f13bd004e00989909eaf17a45f349ed937e203c4f64013aa7626fc4f68f37085608d43008013085e14ac98c89bf13be25f44b789db0f663d5c483900f20621f6436484d709a603642f4820902e6271a7abd09112e13d563d98f5a9e6f1e348a54ebd8bca) (q (ReplayFast.packedGroup 6 0x384c4b7896b14862974847858f0aee06bc95387a10f3e1ddc7758635078219fc1418a46982f29b41168bbd03ea29344088af9243a2bdc2c78c0794de43625f4c17b02e229725f3c00d23692f4ea518c4e977b1f1c5de880f161d2ef63e385c7100220445868517160a14148ea8b089777147450e4a6d977a29d45dd8a3f0b3a29ec11687c714fa1eec20485cb0b6a200c5368343078249847758a730f42446477d8a710eba2a125deca7b12fa1f1c53e89790f7610243e187c5101e1f6c544880106ae0d0c77a872f1df12eee3e187c50f761f1c0da8a7b081225e453e897d17760d5c1e983430fb63bd4400880f1df21cbc5444bbb94f61eec3e38409045a29f44088a870b0e25f44bc878d036a1f0c3e287b10b6a4cfc8158753150a163c3d7906525521f6c7d2950492070f0c4814bb58ce21aa25b6c17715090fae0fb908c845b1eec5458b6d07d606ac3dd85cb100608b411a8237175b28ac5a1880f170f14745a343eb8f760fac5574b018ca2193c83243eb96021eec3e387b107d62c425b6cb6d16021eeca93881116852db63dd8a6287d7104c1f5904496ab10ac98a81c517cd2d3e00780b296031eec57e4aeb90220902574c33504892b9e87492411e9d28465088ec095a343040f14ab58cf211d2549c1ab046e08b2538c1d322cd29be2f087b10b6a403c818820d22661f5a536c7c30f8e0d5a522d3b70dfd0fae1f588be94230a6472e49f58a5e5472481c3431dd523ee20d920491530f3c3d748a7879a397a441c4c118d120d65e38c870a6a31f21c5d2cb0715207e2e085290b6213648f7452b84a614b429586bb0cb218d240cc3fd07691a1e25e914a8c8b2264454854687172dcc1c58b7484cb19d4132451f8756303227ac8c71f1e2f7a247c3ab17750e3e2b587ae848f010c15a948280c714a4297856d0abe066c0f3402d80c62fa4123802c84cb0c6c8f0402d80c62fa401682650ec63072132c06317d200b414e82af180e30641d58f9d182d00b60318be90ad6157c618802d04ca0abc181c2b30f5d09960318be9009a15ac2af8fdd04ee194c3d7402d80c62fa41818c19005a309c32994cf183900b65de806317d20c0c60c82af1f0e309429a826516da00b429485690abe1a0423f849715d20e3c0da848f170e012484c827318520d7c1bc8a53182d123e2948ae90b8216c406c848f09aa2d3a247c0eb15210e3e2b4855f04ca1a0424b8b6d184a11fc2e085290b6227d45e9814f170e135425e8b4e860709945b68bbd005a018c5f485290ada157c1df81b703ce0c0c143829d0566301c61380590cce18eca7e8c251f2211dc549430384ca2db40db806317d2093c2e185c10a5215a42b58f87184a14d4524828f0536301c6138653063219d418d932f071e30b427a8a7114de1c2c536426580c62fa4123826500c62fa42b5855f18ee4c24154c65d0f5d09960318be904ca3b2c1c58c1c84cb018c5f4824785f23072031c0630d0e2ef2031c0631862147c3d08c18830701149f04063891e091c16c803916aa309c31f837304ca21fc7d383030a3e30640c18c2500c6301c15c8b55184e199c14682a919062eb2154c303008a147c3228c1880c70c0c022851f18320aa40318ad1015d060e12382d900722d54613863f06e6099444388cf110a2164181851f183214d47e38b0108ee0ae42598529144a02dca5e81b50306038c93b8b868d0f0c0c02092308c8b2b449ab460f88ee02da1c7c73f0e724782181cb6d005e091c28f8c190c8a0e3c14382bb0546183c6138c07110e222402c883911fe1204a4590f718520c0c5c34645805e1ca43a08c290c8a1d0c61382990c1e222447f873b185a19945da438f891e0e3a307c24705b2147c3438c18871f2db4017824705b2147c60c838f0c1e1a1e66186490c7e30c43d28c268c1f17042b4887f110e3e9c41c860f175a13bc02b813b1416284428080888c1f0c8418c8c2d16fa301a247c331048d0e3e5b6851f071e3062123c51f1832123c1238b6d071f0a644414247a532123c1438687071e192428f8c19048e16c42af860f067e1d043a18819184e44f4936828d03b6207c603804511f5183e2d8855f02a244f2247c51f1832183c017803916da2ef42478c1c8c1f147c60c88350f52309c30788a7067e0ae41518b6d180e243c4468881295a0d7c2078c1c914f0e3c28f8c190e8230a460e9245081e102c43f838d06ee0f544538bbd0a8e305a307c68712062e1c97482e10c1e1d04614460f8d0e240c5c3851f183220d43d48c270abe0b846148c1d0dfe42240a88149081e2db45d6835f0902523405e80570c1d20d6343851f183220641da922b170e240c19f82b916da0aec41a8c26920716c42af814f227920d63438819071e192428f8c19067e0a8c41a8903180d1a1e28f8c190d0e0a8c60382bb184e2b9c5b6838f0c9200bc57588351207240c13146878d0e2bac55a922b170e2b9c5b6802f071e192428f8c19148a098c43f888711123e9c41c88ff24f2301c3d48c27063249b45d6805725220cfc3948bb4a52304d42408088a4f3243c4414ae795d61a1c1c786490a3e306415c8ab524562e1c0a6803f067e2aec39d8bad185a2b9c52292911746301a915c2e118521fac60e4aeb96aa2bac60e4b558a3e1ea460c4aeb8d0e1fac614838f0a3e30642e085290b62309c1468299180e) (ReplayFast.packedGroup 6 0x2cfaa18c7ff14ba50c4a308b3b2122242484189072062202459e87b728120ed4a398a2508760cbc5625473a122241c81887b728e35024a37c3310769518652e87ff286b447459f543194ba1ffc88e880f167d50660fa939ea8171c34356888e8fff2a1458587ff28165062371c6e329b950663008aa920f6250c20d955f144a04c4a09c507165d49b6200926ca81f1a6ca7f42a98ca60aa2a05cb2503de504ca05880f0f1a2ceca208725281d504ea0c85d50f0e4ab480f85850e0a2c6440a937d16761c2c597540b967e41fc59e51e5894a1c948f294408fff504ca058a5d0ffe2c2a559c78d100d1ffe5928a85156608043008b3d0836423ca1887fea22f03c488b47ff84022cfc3ff8f3728de2cbaa18c5772122242484189072062241482085d50f0e1ecc3fa870528622b14a1a8b3b1332489c5975435a86a1a8e2bc8567079a1a8c3d754318e0a10ec5129417165e1c2c19c8b3a95672a14a308ab328622cfc39087c7138e270c3c683cd100e1c9438f8b2f20a63fcc27f8b18a8635184848890921062cfc562843b144a50c4597833928df141459d4ab38822107455954618c4e2aa2a28c57714952ace8828ab2a84f0ff41669532a8272c9452e8b0b102a504ca0cc809167d504e31387c10bda180459d8aa90402106c847856d219a503e2828b2ea8172a1452e90911212420ca708af6a80f03841045133815244ca9f7cf1f1d2a0b846ab4ccb851a332a9f0c5dd0da638b63d98e2d20714f7e20b808ca7bb165c11b81ab03c54f562f290cca76f17fc1ac835528661d3caac53ad86b252ea8abd15719812fa61468eb696db2fa45b68a3ea75733fc6ec82df1b85338e16f8ce28e3b106c38e508d8786291a081d287094a040a38ec71d253535de8468ed51aee0b6c74553a7a61a4ae294bc529252e4faa9bbcd6306d6350a081c00b002a040a93dc0590cce49ea2b2c5630aca19fa9bac7c107f14d7e2d985b701ad4d6e23f8c82a69310b421784ed00253f361a68fcc8edb032c16b47498f820d3c3b687490ea11856359861497571c74009837c8d1b07bc0d0868d2a9d007e00f8baaa62717cc9bb530d803a003c08152fd86e237d297cc0170016066a97bc0011c654a568a49294a5eb011c024819ca5df164489452e99de2527270ac0011c293fbe01f8fef29894b8e0988012a25317ac87188cd1ad5426e894909b04f54b6620b81c6840f05841034fe9801e05847f452d5a4764922968d0b510d148ee91d8868a597007400780faa56f27a44344ef1801a3bc2959c0cb20012fb61b28beca5630744957c041032544a630d861d22520b5a857c1f7215e479a94cc65d0d3d4a4602182729bf7393c23d8e4a8f270e4c96347218e421e4ca2047e3a5221f8c6fd5291a52238c41448deea5230a341488de69a231cac6884dab9b5a36bc3958daaa117063c0f04ff78c9200e48b14ef5a5223bd48458ff724f13bd677a92919c5638741b0836506c639046f493691b4949e67158de906da3692936c7c124c317b4a094f8992aa21c41044ef5a4c228c47c4800f1de9498602693650c3a09e245ec1f5117949160d69418a4830d3c3a852318bd2163c832522b8dee135a90dc5952279223e320888ea36b53cc812498993124092573c41115cd452e8a58a9aa32f1044a7451778682459e85f8f4ea29729d45638abd03de41fc566914b101e2b228a5d1e710ee40c420981ef0bc249a428b904d209e2b0455f92b3158944ce2cd9032a25717242db80f5024213540228152a243129426950f7879a02ac8ba47b58f6a465c3ec50d983c23b960d582409d3b082410681b9005607cc0f8807d00ee210264cd041121a3262735c5d522563cb246fc8df26bd39167138e450766381269bcde11bd60ecc6f24d219d3a34dc73582df1a4134de17082dd1a6d3a766af8e9d05b63b92846cd7705be0b8473350519e524002815c3cb2a7d3f162b586bf21013e762f091769df747cc8288ff49df308dc0d594e495ab107c56a4ef5870e4d22321c643006e10da779c04508a13bae32c82fd18ee0bf47c88f8705661262759c2db17e9397e30c912099070a4c6414e138ece1d42661c5ed09b1320e015937498fb19445cb95130af50d461a88750989f00046898e1505b637c2618c58f0af530b62f48f2a9853194c15986a8984f17b426a4c258b32124a60ec659060e3f1260cd2a7032d0f5e6728cd307ae335260bd53904352ef6416936513cd29be2c592a694db534c70e4903a01e43123e1c0f709b10a0ea6c84da845b29b41168bbd0f861eec3e385cb08120a0c48188111006203c1ab926114de2aac5a09119046a1ffc5aaca2714e314245984a6f90060d0c93081f50f62384c4018ef3101e20042ce85c70b6a387460b8a6f14e2241c7759389075a16147598b55155a2a8c28291d5154d2d5612885b516aa16742e185fd035608d433d941f239241da60bce1d15522cec11a851d1449240e40882830f761f1c2048a6d045a2ef460b8902942328446664c1795f216740fa880f182e2a7c8f38413209a21dc5378af6982f2bec57c82350a3a2852481c5cb1006446471b8413153d22ce2bf901a8f8b1b4c5a0428390222ef460b87c70f860d5c3c687bb081229b411687c50b961ec42da8801100649841418a5f155622cc481908f16721e843d581af254d0a0e1a192612436))) (q (ReplayFast.packedGroup 6 0x579640d8a6094df178c294859504021ecc2f085f90a2a29647d6959514ae57942bb81af044e29bc7a8875314b64034813d02713315796100896b12de4ff42818a5aabc7411445d93c8abc32a84558926f153d577e57d926f161d577652a8a4d24de2992aedc1af03fa423aaecc3350481575ea59895cabab080447d497181c225c41044a538076294a6e5c1010bd2372aae3c00d2b8d574e8368f92aba31ecca0455cf8bb6177c59255cd8862417aae5c17320315726a3b92e329d5571e25491a4ab8b1b2479546e38dc6134a837c1f120dd56c689895b0ab870b441fb4eb9846a3ae2413c03b104d4a769a4929c914f1de4453538b8f964e2a3a4c3ff0e911c76098871cab8303dc9154fed85ba3fb255cc031157110e631e84389fd734147f554d3877e279a60ac72f182923162b688c48c3f10b430f52b38f8e534a17bc2f72565190e2608642a4831f249204e138f16384aab9c2fd2ae5417e2ed905eab431644ad047358e6a0d5a06ec02b01b922e625988b88ce3186433851b7a78a46da49fc293127d1c4e3c787128db710ac36d50a18ae64282506c78d14194d169a493448a8718fc2a153978bf64e5a804c5e1201156fe87783990a914e3603881b886fb3dbc1be938cab7b1b642d35443a886217a8cfc4e3233d261e87189868f031e049c755bb87fa4932adcd0252b6f41049e455b5869a45a2ad9c1910a95554679d93de8b4f178407585a72749139e27387f4a7ab4f542388fcea44b178480790312aa2404a568c4a921de10f40c394a68c5f06ac11a886315a1187e30f862f244956c620186e7219d22f62f088bc83d73dbc0f58634ab5f3f3cac155ad95be3f3c9ea55ab84761c0a787d39528893bb605589509d0b3c3c74283691dd9391e7238deb06d2387a08bc1171ee956a6ad38a249fe31d4c7f855a78a261ffaac6c3cf0b3a1dec0c789f317060784904958cab4b0dec3d754c981521a848fc94c889871b6407593b524be16a426155a382ca16148f655a1831a152a938c3f124e20fda3bbc7690eee5672acfd31d2b3b4154a204aed95da0ed2acdd1ff045556663c68faaab2b3824aca5597894a514620d813128a213baacad0ef27da5112ac9c5ab298951162ca843d0a921da43cf94452b05434e2c7877b21a5564602288faab17080420d958aa707106c992812502564e0c869558f8f224152670c58f0ef6063c5c183cf19c1563622987ae99c327cc670558baa3e4812ac1c5291f5a17a4a76cf6f29d9548e0c3818d229146563c790811ede46529fed0cd0f963dbc84093fca79b11142a7494b8bd2252a9bfc77b2a4547fe2db81ed27993e86ac1909481ab26fc1ff80d49f1303ac7c4937e81ab1dec10085290bfe1f0406a85eb239e3f047a3491d846a2472366c529277a3e8206ac7c104020ffc96485ff0bd6080429487c10b9a42548e7804f0ee6163c1ff955b23fe06243e98f9f277a420431a80b90d26009c3d780d506f64dd2074c0e90d99562627780128887110c2a75587a1de38bc2a453938d424e4aac2ce171039560e95381592a3156062a486a8aaff3e7c37d557d8242514482350198bb64062ab8c4312ae155ee2b3822aa98f531c89e497192e204faaa2d0312a8955e63d98e00aaef004c08d556f847606ac431931f002655ba906c5f3241955c624e84d2aadf4304013818b27b943ee87d839e864b0c9478b54c9815254d25bdc3fd16f548965d5842f244a004a304c2e11a1904b60d585ff0c1204b4a648026aadb159ca8c446581b2135a0d3c823122e069c23288d6a03f1e1c80f556b82ca5392ab1c6791ee155660c59558aabf06b404881e8aab71f043c5834f1c255566201826d074d2de62018b78a0d317b483454c9a99254528dcd3010d8f135c26c843f237112be25786c696f7099c5bd90fba1f60e728b8c5db22e154fe84087aeaa7303cc07c917d240954be2f284d8aa5b03847c49408a2e31f548b890a2aa0b05eca82552b80e25532926c20108364932a90c1312a8140de8a49540a0334064927453ba06e14eaa8ec64d17195466100841b211d54163ae8f9ca9fb099ca7dc8772967403c85f94b2a6031bd4980502b831640aaa79c68f249d53be02784d6a043176c875902120bd53a679a8358a9c7052412254e18842537493f8013252953762108fab026215e411854d79b4a38e429a8e40a9a7107c10083fa8013199400450558e4a004c82a54b3a06252caa67c32113d90dd60bd875d06e953262e2822aa98f16dc115527d82f649f2823c121208d53168eb87d8825b18240968026a9673d3ca7790e8a95f107c4f654aba4722cbaa4fcbc9144943b636490eca93b2534a1b5495aa6e3f3a95bc1ad03d1459e8b3895c9bfb4adc9254b6583de37f2576caed0dae2d92a39c0e328e5522e8418406a91340c4807955aa90b1bfc784548183ea4e929a0d341201951ce6f1924aa8631784a0490c9273d3f0e93f914904611ffe7e194310ffe51cc59d851d144a385c4e389c3167e49bca338af6a8e73f0c5928339173648bea098a249f871ffca189481036a51cc7e18aa9167a2cec8f387b7245e50227e1d48506be07d42ea83d515522cf459d93e923ce06943db8877105642bc80790bf041e3d3c01980bf296a14747e1548595522bdc81a8b3ca8e72024a3954838b6a171c26a5481901e51ce5549461a246) (q (ReplayFast.packedGroup 6 0x2c9c57c8b1b16862d144e489cd0b1205c43d985e1248e485423181f103e6218422f845d201e40c47ce82090fb21d5c3ad80e881bf2be45a18b450f66380459c85e101be15243a987d712aa21c443285490ed210f47d685e90b1e14a42ff8171139e272cac38925161a07b4a76869329420f0c9c640df968a1b345a08af91686037c5138b1b0e2e16242318b448e2f116422d90471661037e58d8af91392273406f8b428d9b2be45a187b31c022ce47d6858f139e272c3668549087a1a846de87690922129c7b246cd8dde2be45a187b31c022ce42f48b1b0b121c5c51380f71e561b3238bcb1b0b122be40b889cf13962d0c0da813500fe091438b840904020764366cb3108b6118e2fa81a30f0e27421e3c1b50bf216542318a9f155e2ac40b885e10f66380455485290bc626d450289c5154a206c55686d309f61f64553895510e2219449281ed0d9a3a74551846923122a6c1e381b900e249ac7b687990f521e7c5cb8dcf02b24a9a74eca9f0b1248524e2ca9f136a28143d98e01155226344c885f9036a27145519587272a565455049c590362ab42c485f50f66068c3c39247242a169442f9041217246fc4cc84590e0a45b455349b5836a04d411e881b13472ab428a8aa520e6579a231c595136a118c50a931f0472422440d8af515e613ec57d446388c62bcc28a899f90362bea231c81b15f62bfc57e87b30bc2267c4d18af722e21d644e0847708c648e457a446382e6160c292870b133247744ae8463201e1a3c104820d20de417a4d1c9a1134617e44e2958725c62bba4e2c81b15f6270628d8af0936b16544da89c1138a28ac98f82392112206c59a8b2b09f62d1a4e2c9b513822cf42c18525037a17d40b881a30f0e485442f8861208242e4807845921e208243fa80e30e0a2cac8b6881b166a1c2c5a349c1837a1ecc700926f1616527c3d98e0113822c9428a881b167527063d98e01138a270440d8b3b01be157658c85092955037e3c381a30bea05c42c488fd248e217c43088310b4a07c40f99041201e3e742ae91bf01be08224dac1bd136a3a7238bccad0e2e369274ec8bd07863a746da8a2a9e97143458f4e9d834605c474e8b2b01c60824436908311fa06e458f807100fa2b2c353933509fa2cd274ec201034627640da8e090bf2206ca228b47163e23f442f88612082403c87889992b2e2cd24dac1bd0f6617842f189b51036275474e901d293228843c386d309f61f64511894d20823d2c3fa501da03a287c58a931f09f62c5a80ec7b30bc2162480e931f2816288280ec5890f66178480e8b232817485436994c4a03b16243d9870b08b647742d292469d3b577c5e48a2893ab206c2fc81b51b6a28a49378a1d0402565450f85890f6617842f1921510be21848209031244a26643ec80d92b8a288a4e8d2152886491a4dac1bd0f6617840b883b51036274480e8515136226d43c383c313aa2c542848b2308d23d2c3fa895d12be403c8418e9d037254ac5604f4b8e0a3d2a4eac78703461ecc2fa81710b12275280ec17116520f0c80e8861037201f47f1c32f159127460de859513a23f8ca0595870a9210f43cf849108d2564e2848b08a817146c9378b049fc706d42fc82012b2a565c28d8509162d275690a924710be21842d281f103e6410485c8f9d244a1fd406fc66908be1d5c3ad80df243d274640d87b30bea05c42fc81b513aa2744aef820103461e1caca8b1d0b1223f4923885f1fc6169482090b916661fd422c916e837b2d2c0de8b3f27ab160c98d41bd837a2d2a99bd491255106f60b881a310362d241e185e30bc2165499b8a2d04724224a4c8b2d16421b4c2c481bd2b26436a99bc81b1692145459693372703146c590533793be27742fc958716264b8e10094449fc7178442f8861208240c47ce901d0fea1f643ab940a915f22bc549c817076a2aac57c8b450ab229ba274c4e90af522be45783b494df49bc58648af915e0ccc40e48af94de57742cb95e1046e0dd445e88af1fc6104454985b722793f8e3d985e10bea08dc0d58fe315de2bdc8fb81f50a4a257447893910b6e17941158af302624e027f1d1f724de257458590311f871d748ac48af9fc608dc0d585e3115e4cdc208947725c63f0a7f1c9a724de268245ecb1124de2bf2457d1f7115e41049e48aee915f178411b81ab0b2e49bc8fb89ab134e2574807903122b21d4c7fa95232b350dd657f8b4b13ba2c4c1a193d5167e1d747f188bd12a6104445795c9077e0dd29eacaff16264de44ef89dd046e06ac2f193371f861044af14dcda4de2ac2537ca6f20f22a7c5578ab10f0e1eccaf487f50e0a4f543818aa924421604551881b155a26645538f7908d237329eac7b30f0e41e4af487f50e0a178411d8a0527aa2aa43ae817b244240342c08955154621c410480e3154a206c9be8aad13322a9a9ead079047628143d987870fea1c144c689910a52206c55689990a2a2a9c552916d08de3eb4ad08f6f27a957a63d985e112ba40c480687d90ea61d74554881b155a1b4c55292b50a922814af3c51b154529be5318a4d14ca290c2f087b314de4c940988a5b0e0629743ae900d129a410440d899914c129be5e489f114c61ecc2f08a4d14de29745b6875d24425414806858112ba255452b88710412038c52c881b247229844cc8a5a94df2f244f88a6314de) (ReplayFast.packedGroup 6 0x41941268d76917317fc1e181a305b2101420787c102e206d4513824501c208244369083242a43ac2be8b390ee644a46e58d168b3f10642cf437585b2205c20742e78b22438c4668a4e803f007c17380df14be0dd445c89d115562c9c62cc1ef14df4b449d249d1a1b62be245cc0df003e0dd459380eb05b2289c08089d10482343420787eb11721b5c40a8b4093a30dd400f8a5f05ce2c9c62c8a272a4213f45984375803e29bc5558af905ce0dd44e88b3886eb007c5378aab06ea0b9c6de9094a18712949e090cc94df0dd400f8a5f14de0b9a7e1c8e511da410443991c70fed29be57c90c315f220545378b41046a289ca908a7098b329bc57c4375803e0dd455581ef168641fc173437585ce007c5a18af914be037c1ba8b3902f648847e18555129a2554820887122f6104462c9407144d0dd600f8a5f15f20b9c1ba90db846a430e937907b16190dd600f8a5f2b4216440d580df05b2103c51380e106ea34342ff8dcb22b655221bac01f14be20745cd837521de07449c94375963652fc513401f85ce037c00f881706e9345e3f584639a06345c627836907ce34221bac2d906ea206c37f904508c61a9416c840f21862cf4595817b01d637649d38d58a187573c71650279d2e0d8477b446385b2103c29e95ab08c514f616c881b21850dd61ba92b508c50dd640d85950a7a0dd2452c15d257114f640d86a50a7a28ac51488958bc21d5e36a8e2c8d4b458457e453d903645843ab88bc86eb298435289f0803f0b9c06f8375102e229416c801f153e2abc55485e10f6648843ae8fc302f615542c0894d12aa2a8c82088eb0fea14f4218881b155a1c2c5538f6d28f6225200fc2d9081e165486d92b51036374c98f86ff208a409c075801f1ab1409e5958af3164a2ca459187b3204e3f0a86dc2d9081e206c80590c3820230b437f906f9ab2411682286d50dae2caa822cb470db22ca2805c2371f3b165484448a5902e229455787b30e0608ec5028f9d154a145440d8aac9f3b2abc40d8aad2a5a059487795e6914b08dc381437585b2290c526837514ba065c5b688a5102e298c20792210b02206c52b8a6120e61b547a0c6ff1bb1229652688a510e6255c7e1881714c50dd640b83750e053bee52c84fb14b50dd611c89f114c61ecc1ba8a590a2a57921baca6310362984a96816521de0dd200fc01f261a4e9c3174c2d81c203ac5104acf9d32356c16d8ee0914b08e410480e113e11bf67cf86fc86eb146c52b42e781be0dd41738b4490df17a429485fb094a4a1c6168fcf2afd0b9e532881710de2bfc0f782d91696103c2f082e7167e05ec108887312ae2b3c40d8b4885cf2d2c173870290df03840758a2d256a2cb2173c5970bf207bc16c823b145a0384804886f10e622944ab881b16921b549ce943105ce1d4c1b787b11fea372c0e98d4686eb0dd45a24231a5be08c21bacab114ca41e45328ab1102e0dd206fc0df07693a76805918e8b3f06840f789451e82167c88f445f9ea62c8206fc0df08be3bec8b08e9d02ca05c40b98afd1ed3425457b4f6582e23a7277dc45f01be2d1457f8efb102e2d2a77dc3c3034206d40f7821527aa436c59f85890bc62c847bc8331047936f60b28e9c88bf117c06f8dbd15f22ce40bd8efa9b7b36f484a81651df72d1474ec1ef1b5242d443490f09b7b2d0c8b08b4488bf205c22f4da98832513a549c509165d27460f78f6888bf037c22f87d795fa458457f475b8a2a2c1a36dc5e30b2a3bec58087ae8d4b085409a8515047a17be8448a588aaf27a458543c983de0f24a828da90aae17ba22fc3b508be1a942ca881b08c61d6c4ec8b47117a1f5c3ab8a2b047656ac4e880a9218607842bb8ef10db6124a4e8d2b5136b3d2c595475b876a117c8b086a48d9b27a49e446a594ca2d2c40d8b490d4a1e843d486cd145a4ad4596875b13891b3628a8b2d0a362c84839854903a647f459f46a596922d2c2f08a65136a28b495a8b2d0da62744366937916261f6420986a5208927465a58b49256a2cb4369823b0b2e3c244e880a921861c0c0f085772676124a4e8d2b5138b2cb42868b20936b2d2428a8b2d0a361424590942d166d22be8b08b2a8faf206c3d484630eae45845158b47256a2cac3eb8b1f226613ec59a47d78a1a2d1a3add13309f62cda3abc1ef22c2276c4ec8b47098e42d42848b2b10d22cd4886875716791b365a58a6516920f0456686cd067628b2366c3c1159a06944ef89dd03de145459686cd166e1d5ca3d8b3f1b522c82366c5e10a2a2cb40f78a7910ee403ca82820d167e0594877938088bf117c36683b522c20cc4515475795be17942ca85f90a5256847d695ad1f9e4ff47b7857728ad1c5e2f2830105fe3caa366c81b03de45845a384c7203e142428d8b2b0e0a2cd49be8b1e88c74584531445f876a117c40d8463169117be43b8b21043229e40838f53166d118e28a8b2d0bca0c0417f8f2b0a122cda22fc3311459117685081e881bf2a4c06f43c7902e2be20dcc1b9140e020c50f41b980fe01f455f40e99ede570a06fc8af076a0f1c55580e901be2c9c5a281b9144e0cf440e41b995f249bc58683c316861ecc7008b390b1e05c44e789cb036a04d428a80e3048a2d0410486a110d221b443990412106255c8fb81b922b21044038875313da3cc493f9289254e17bc8a440e981be)))) (q (q (ReplayFast.packedGroup 6 0x3eca9c6ccd319d60b7c64951c3a38631329afc14d007e4b9299dcecf1e120b747414b518a362d428afd2d706ad182e8af860b1d6d457e99d828b22be3a0a99dccc105123372944c14f1bed3b069448ec11e0e0a2474a4ee19d320b747705329a6523c642408ce6a65311ec23e8ce8a5a34b4478f530d829a02da981ccc119d60b746694e77a60639dc1b18db8a6070d841b68dc69d833b0494452eda5da3a54660829b1d054bb69768295052e33a2976cf0705323372760c291051a3a0a508cec114214b9e6ca8cf505c235fa971ce911e2e0b846a9526ba4d63b0a968ce9505ba3b72760cec1051a0a4c66052a99afe0b746c44ec19d2a33a41458ec0986314a461852899d82397414b8eb6a4d73974910c2dd1d5d2bb65768b24947302f409b8a38a3fb07740e5857aa3bf17fcaae4fb7a2fa08ca099c4c114b1019e09980671f6d475e0158088a38f02cc05b859d2a294626356919e80cf019c099516798e631a429a8bc0a2bb3e3ca5450c98cea1eb4864513383b638f2387c66b0e1e2df2894c2611e35449601f814d039d447e325803d0516016423e94872605436e02b813b021924fe240893e945f28bc5a9c51316a53e2e32c82fd18ed28d605e81391f1528be517851114693e2e23d84bd0c7a3e2a51cc6390982545a517ca390a2e28ba865c65723bd43263ce94caa0eb4fc4546506585b20cfa5aeca7d082a2a325abd2e716ae14345ae42cf859e4d7a51bc50d146d02064f88a570102291a823d1d72161400e80185cca03b29f420b8a8c9f4327dc0848a829f131f145a14f658bba50da7a0c1b913e13b2e55286d3155d38265568e09169137466e88b2c9c13105c5874dd7882e2c426e8c417160d1f163e28b268aa30e5c1ca85509a2f187431486fa8bbf177c2f08b2a98eb2abcae88aac96cb2cf45928b65155130f611d80a9265112860b19467040212844d94be7a0fe2caa5d4cba9154927568f9843d0a362c7a4e8c0011b5927062188071078a0ec456688d312a211e4590499fa63e319c59a84fb16551286710931f294655bc4d684f7137511862c181730a4a07d42fa902523ba257422d8461201e1a3c478821120be128401b8ad8930f13ec584493da4d227a44a6492583ea36a429e48cd964a46d459d45ad8a4a417cab885ac917b08dc8b08aa0896f05cc29281f50bc249a44a6895511e621c44758211096e417a213c5250bc221a4436887311e623a44ab849d20be432c3ec40738f0e068c2fa88e511da410485c883113321fd433481bb11fa1c1c47c8073084d22e60d18407037623f4566807122ea2c8229ecaad236a2a920ded025082a459a073d025082a1aba06fd025082a575a00fc01f078e042a00fc10b06ea007c06f81bd0a7a039a2a5c0011c7914f60da81970bd614a45f382d9239e1dcc40a858f21c6013c954947f187a152c45c87df0cae14f245cc2d91e8e1fc436192c48a97053c63a40e781be007c1ba810b02e206f440b909505b22ce407387e50a9636e412c8335158d152e87195031d964aec6ea8dd7193e0abc23f91751635039e09a817101ce053c6d240e785b251a42a593ab01ce03ac87195031d960c3c6ea8dd7193e36fc23f868500b20a4c97641bd803e05c40858375036a037c40b81bc8dfb351c74182db1d9d182671e86091bd114f67e086fc8793351c74182e11e11042e1ba801f01be042c1e48af889bb3e2459343c9803e06d406f8375021605c440e8339037b0b64513824501c2369426e8d0c8217042c0da8aff15fa17843d981bd0792065c57b817310362bec45e9409219214f21e4c1bd02162bfc57e87b30bc206d416c881b15f61b54a04895510e20f2429e8af30dfe22f483a80eb1ab114f66339125153d0f2657e87b30bc2059449e84310792130c57943c998ce458454f41bd82162bfc57e87b3142a06f457b81732a5a267a0dec10b142a2bfc57e87b3103614f457d952d02ca43bc4e0410b836a042c0cb8171103622f40de83c9119a2cfc9ea8b4a879322e459f8b4b145a0f2455841bd837a319c45c48bd85b241147a048b982e222e4070820910da21cc8418957117a0f0c8ae8b3c917b1ecc9ea9409167522e651593d51449152e6dc8dd905c233fa085c5e302e2042c45c854b103622f4aef87b32a5a275429e9499203922e6085881b117223360b88f65155e2ab43d98787281225344aa904110e246fc4cc82090e0a2a9c0759417154922e60da85e30b4f08f490d454b82e206d45e4881b1c12080416c89870b16178c29485f90a7a3eb4abf854b17ce4fb48dd92c50626106c52594ef22f9152e6dc8dd90a960b8416e8cff1ee6370a085cb4b037a0f0c40d8ab102162d240f785890daa249459085a710e62cb44ab943b0a910dd61ba83c701be0b64207459fa77a55fa26ecbe723750dd606f801f06ea2d140b883c30b3e2aac45c82d9081e10140da87e70fda20545a084dd0f56233459c85830a4a167c55581a30f0e17d4875885f10c2410485c900f08b243c4104899901d62cc48238b26919b05c41e1859f155606d47d044dd85b2103c40a8b410fda1fac3f38405040217fc5a287c1119a065c5df8dcf0b9a1b5c59384a5094e2cc43858dd10e4e54643c7866f09b9233616c840f0fda1f9c20282010bfe163c46692a707c2576a466c2d9080a103c3e087e70fd617ac29482d92252) (q (ReplayFast.packedGroup 6 0x458451643b7902203142d685570f9e0edc1da840b152628b43d98e11aba2253482089992b2e288a549c3b501c2146c2138b21034656fc4578b3e884f1ecca96816502e624cc2849597165d0ede40880c50b5a155c2f283fd26f20edc5168a1d0bea40941a290412add0ede1fe8811076e2c4c0d18427167e146cadf8b20884f05cc95590ea876f20441fe93790bca17d41db84270a362c143abd5b91631109e1fe83450777146c58243b787fa17842f295bf076e2c2c0fa902512ba403c818820f286e03643648f2b15250ede2fa85250b0605cc8b883450eaa1d644d289a900e61e1c0d1905f21d610c442f91b318490d160fa85e102e6109c87440c58b5a155c4088a8d018a4ad46338a3f14e607ec1fe83b50daa41fc85a85a1293907ee54687b314fa40744ce887d12c64f7c3fc943f150503164088a8d018a28fc66889f314e607e654285d903f20ff43ab83b483f329f4408854d151903164fb8811151a17d406283b50daa146c53f8787034656fc54285250bb2160ca1b894d12aa42e44328459080e553453a40c59022031454295bf0a3629fa03dc1f900f503161fe81fb00f7160c2ec852514fa2a343d985f512ee25ec5ae8787034640941db895d12be0d1c1a290bf206223c484188b511ae0f6ca1b81c1077619b435880c50da201ea0fdc3fd03f329f40fd81f90b0617642928a8d0bea25dc4bd8b5d0f0e068c812895d12be40c484188b511ae50dc82781c1077619b436886cb0eaa01ea2d6c81b151220445a485ad1ba3458455645ad903620445a487b30bea2a242ab8c6719a228a453085ad076a03840d188af167656fc9128b1d10c242c2457c173257e43aa2d6c5e10bca0ff458781f5115e2cec0b9820d084f21b4439842711d20c2c2d648afaaaa56fc0b28e111639155e87f94f310221b342ab91611659155e2ab86cd03de16549f08a65079e1454516823b2b1a078459f8165031630f480c8b208d9b57a454045578f9e155c457468d965a374458381c70d9a2c922abc5dd0da657a40f7855707fa0ed407593b52b7a1a343d98b3e8aaf07bc0d093790fb225344aa887110ca083487581651266155c59f48af950222bc59655e9a7c22a32a79d0ff10362a246fec81b102216545948b492bd229841e78dfd145208ecac681e1167605940c5909d187a2574a798b1c9bfb1ecc0f780e3276a37f4af6c3b507fa2c3aaf4cb490f6607bc10a93b5076a0ff45878e092baf1b340e38b3aa1ff43fcaeb88110b2a57a4af58a4315622a9411d83cf2b3656340f08955155205940c588eb249e30f455155eb99a24c7c77d55e9abce2a9428a8a04abcf334452c95e38a2a27c2aebd0ff10362044aeb95df2bc62ac455287b32b362534820878713321fd4553870502463dd49e1c50d154512de552959b12aa21c43d985f5096e2aa49e18932abc72f2411c931f0bc24de4af18b2d13622c1c59181bd068e4094385895d206250dc36884610e062332af1c2390e0657869bc931f130e4c7c2f081f52bc22cdc59f852511e957862fa84b71199577e5398a81263e577627d8a82abaf204440d94732bae0ff4ae755d78f9e0ed437f81010daa30b46a683cd067d573eae48515165a2c1c0d1902512be410484193c921d62332ae4ca2d144246d450e5473902229cc5408a8d2b361ecc4a690410f0e26648fb87f515064a6e208870502624a6a87fc81b155a571440d8a890bc21f3c40d8811165228a45a480e30f6651cc58783fd076a1bfc08086d90986353421890ff0f521252ae2cbc92b871f3cac4c33108154ebe37f8101275d1ad62fc84a51e56291435a95891f3d566e3698f64ab2b1b4c4ae90311ec956262b4916caae3047c0a953dd82e617840f7820d1ec321b443988e912ae3d842d64cd1846e334286bd5b914a9131e2638a2a97cf07bc3d993b517cd3b9e85a894c929f253c1da4e71a45a2aba718ca6514c635868b08a429923105c50e4c8f991e3242671caaf21ae2c4213eccab04fa38c2668c59727ba0e348f44c8f99c63342646cc8d192e0b74647461580ae1852694cd2905ba0b6c6b04d3b9dce34ec1708e709a533a9c16f8d28aadf4f24512555d8c7224faaa4c5111441545e0d085872315528637394a0a95752ac59354ef9b120b6c6bf54a5a94a324aa55d4ab0a1613e458b4b63844a08fa21cc03108712d6633c849889ef2d645ad8b6109ee2d8aa62cedb1b8614d47714b5782be0d525a6cb4d16ad529666982db19814b6e76e82db1d29019605b8c4b0b32019424850f9835e5292216c42d085e5622338c01521f1114624680450d52114496d8670a17b032c85e528184460cb210dc1f72502086aa5fccff1aaa14d46ae54ab963613dc59854a38ada079a759c02d1d662e42a50ccd71e66040276cce951aae0b6c76e4d539d223b6416d8d5293df27bc686549f8a262b023cec79d1959521e005801501f549de0a5927685e7032c1799228a38f0bec9144fb1829238f23d6c31d1e2d1e8e0a78e3c8f3b343409b8d7280c301847d847978f2e1e8c8e341cf8f3a1eb40e791c7a1e6471aa3dc2d901f551a603291de972b16dc5ca51d780b2475aa2bcd2f1a8e0a3c649544f995a04f4686544385360a4c75b543b8b1e16647c84fbf8b6a3efaa05cb6d149945562db9154a7e309049f6c1ab04654f56120854aa78309046fb539d8ca6) (ReplayFast.packedGroup 6 0xf14566851b16421a9ca9a95bf0aea2cfc7f9875322e10eee3008811003e01cc0fc8cd1102e206c5318a6514c243fc28a8a5880e7205c0fc840b0c02204400f8817018a0efc40d8e0900e62d1c5878b49078a037c1338ac880e71804408801f102e01cc49981650eae145458395bf07751d5e0fa88b90c02007cadf93810a62146c3ab8b1e9173177c1068869208240943eac515165901ce3008811003e205c06283bf10361f5430288b9162226944d48b1316164de48b883c50a4a160c0b987550eb22af4039905f086225441dd48b9877e22e464e8b4b167e4de40d183c5068a527456685f300fe2cdc8c38b20993b0efc64e8b3d078a037c1338ac48fab165428a913d0bca2c1c3ea8b2491731f5459f88cd16791f562ef81f50b0605cc3ea820d0ea621a4436908311d2417c21890e111713826300801f19a2298c53091b32bcd0a0e8128a5483f30a0c0fc88bd902e2a2a0fcc1f9050629ec06288bd078628fa45ec28310222a340fc87cf081229ec539881b15124dfc3028557a6822a1429487b30b2a25e44be85f920fe42d48c981ed0b4225347d0959b20262a040e28fad27f90a0e93381f990360a0c5448a7303f206d411e8811102e16545468a8b216a155a366ca8d14fa27a42abc94d255507e61418a7313ee206c5448a3f1022155c54686cd13e607e2141c8bd0506204440b884396962abc9168842934707bc5a58b1113d221a48449102917b22f414181b5047a206c4d18283036a08f470483fd076a20442ca9295211237f294ad00910e6255c28a95d12529382614181b5047a206c40894d5161e3824aeb8b48a9ab165428a90890d1952762c1817318a31d7c874453d83de2a82141c283047a14f42ab8817145514f629e88bd940a2044549453d850608f430280c510362044a1f90dd0a2a14f41fe88bd15622cfc5968b130a4a0eda45ec3fd21ba17be8b08aa115522a9429285a68a7b14543e783bf076a102c29e8ab1165a07bc804943110d21ec47be81a513ba277c628453d8a2a1ecca1881ef117a2a92141c817050628ac2ab8a62850703141df881b1022165414185ef14c10a0e2ca828327be2d22141cdd123d616540f083990f5e07a40d6818b27e6422c29e896712ca383401386c90daa1b4c1da8a2105fe0a0a29ec7b323d616540f083990f5e07a40d6816503164fcc845853d07fa54b41da453d88162dbc17f830123ee258443d912713222634550853d004e0a0e2f2907309520a0aa1fcdd1169117be4f885150bdd4f7e5168515252b4224596509da1122a926afc59723d134ee1d48d5e9a5334a469d4e29a9aa38a41b98de49c1b28145168a2b144a35c684e85d91c19342e19a8a05083228b2655ccab1a1604dc6b8519b882a2952700c31905811c5e38b8b4a992332445164d079a0e466cabf4dd788322aba2cfc5290b3d32466488a048e2f375c55744179552105c58540c590224a5438b8a3f018a29ec40d8a8d27be205c207840915161ecc7008a85066250fa787c5f91e1d50fe4bc897d151217e44fb823d0402146c53f944527c3145454053dfa52a2a3438b8a3f018a29ec40b8a8b0f6638043818a84a08f27dc2f18595147e06848448f79150229fc823959a916f28fc5468a7b116e29f238bc0c5252a206c5448811102e2a34207840915164dfc1a5871727bb4f84540471795122a349bf834b04761c5c54687b31f42464a9a0c5d90eba4d029bfc597200a257481892abab36422454050058f0e45ec84e8411200a29ca94ac0c524cf1804912c81106e9440e9338b2aa0bb2964adf8a569e9756cc4a7d27f2529031640d80c51022205c5458b4b168e253c7a5905d21db267c557505d94c6210c803c1a103de41727a5c595256a0f3c11d8b2b03c256340c58c3d1e95253e062881b102e2d1c4088b4b151628ac2ab8a63129e0ff45888c9d167a146c58f95bf1b7b14545954c9d83ea27562ed8173200d253e5158b4715160ed407081a3115e2cf4499877b071a275437f8101208a3532432d37f1679210e59e85ad9b7a24ca2abc81710222d2c5458cd1079e2abc2ab860521ba2cf42ed855b07fa1534588455b951607bc4a745579b7a07821dbc1ef0bee17843db91e710ee403c81888f1041e43b43ec40c5818a16b42ab8811076e4ad4633855b1ac229922adcc670bca337c8b08c670bca337c2ad87b315461e1c2808aa7193a0ff41da95d1129a4104a1f87f48ab756fc849884307fa0ed4ae8894d12aa410443291610ab5337e2f08ab103de337c59f95552b7e0594590820d0b12440a66fc1a10bee4f740b990eb20b643c264ec7cf0e2e102a2adcaa715521c2c875855b237d210e3d985f50bca1f3c205909310864f745858b2f2aa22672421c7b30bea2a841a28aa8876f03142d685570bca0edc90d8811236608f41e7884315262812421c84307fa0ed445e89df13ba2ac40f79009034a50c443487b11efa314610c8a79020e2cdc25284ef0ad247e40c595ac917b1eccae8952d286225340b281ef208247e44cc8787154e45bc3fa48438846210c5588b130826479c66f8877027a3272421c5e5108631442d388bca36717946688a6521fe435e52a90d70b4e149452e50ff8f660ff41da95d1129a41044cc959714b5169e3d985f50bc207d4812895d201e40c4478924b21da50da1dbc5570bca06d41db85a69527))) (q (ReplayFast.packedGroup 6 0x1e140964219844220442ed821907fe0ff45a58a2b0ab62aba110c817096e2cf210cc811102e2d2c588854d155d039e03980e7043202a495a881113890866110907904420ff40738811076a2a345588a2d076e06940f7900910d23df453c8219166e041c28d845e876f1f545164221896e039c1108811046e165c9ef422190222a345588a2d16262cfc28a8525165a17941db40e7879e12dc0738dd3256a570c1fe84a104764ad403980a90d5e1fcc3e783b517ce088225bc5e321b9039e1e780e707fa12dc03981cb046e1c0438b8a810a2a27da38bc7f30f9e1ca41da904517ce383428a8aa48e031fcc3e783b50daa3834284870114e635c454247018f66165cae8943112aa07bc4388851154e25c4252851b020e3d2455144b787fa3e7408084b70d5f2a04aca9004896f1ca43e786ff076a41146168d1281cf12dc07345ef927a2a02185c4d30616135225bc2370f661ca425b86af0bde2492357c54d14e517be25982370c0a17ba073cf9d01ce1d6c50e40e78e021ca40738411119a1fcc10a94732b921abc81247018f9e102c1e7807301ce3be438087172b36253482090251356269ca754717936626dca754701a8ee017c839832f1811039e25b80e70a9a2aa2073c0e7096f2a84114d16114f9039e2a68a0501ce29ca0fcca5514ca298c1148a4282371c0468940c58bea24ea039c8110236206c5448073018a2a3440b8a8b0f6612dc54095df03f2566a25bca8d1516319c95a8a73147e07ec1dd8c6714e60ff41da86d5096e50dc2d0907e896f319c7738a728237205c08d4381a22e135a08dc81100e60e0411c86050c0e046c062881b0c02007c25b83fd076a1c5c4328aaf1696316459548659036177c4328aad15622a943d984c30862143427d8aa31eda2a9a432c81b208a180400f81ef1bfa210c59680eb2b7a2cfc2c18173203224bc27d8b2108623db459b48438bbe50dc4aa8871041a05940b9893316c91c5e300801f1086180400f83fd076a374c1df85e10e2e2ab44c68ab12ba21ecc4a68955208221c44758865155224cc3bd8f0f271e56cc0b28aa3041203644378501154d219655685f902e6417c1068209086207b406c86b509aa135c55385c11a0e1c2c74747178bc2180400f8dd303de06848b089dd0a762cfc4998f0f02ca2c84106858910da420c0dd8083066a2b3229dc1a103de17dc292858302e6071c106886d201e420c47481bb1382417a25bd58900e5105e0f7894d12aa3df44389137041a05940b98933082e2cfa1c0c11b00e6031440d86011022205c2ca801f211212dc1fe83b50dfe41149a883811792165484483b5208a1bfc9a881650bbe14ec5578b4b1bae251229dd04526a2059409a853b156231d44a683c50f0e410454d8d0b22f514ee2ef89450752389225bc073102e046c40d840b096e14ec4cf8b468a7701cc08d88170816571425b4461a6f24c7caf08b2d160e26c45918b25037a1c2c2c18173068e14ec3ac8460896f205c2ca90890bbe1804408801f10360bdc25b8b4b16221c5c96c8865128912de0f788170b2a42242ef86011022007c06283bf26f237f434686d30fb22554438820d02ca0c049aa42f78c02007c5568ab1155e12dc550411b80e603141df881b0c02204400f811b0472357c63395eb14c1046e0398811102e046c11d8e30845327a452c894d2b35046e3008811003e205c40d822907fa0ed408d8a4314c2299444a8a6283f340f44a6411b8c02204400f83fd076a205c03985952112177c06283bf03c2422c0b2818b187a046c5a58b2b167a2c7c6eb80eb0f0e07e208dc0c5077e47ac2ca86011022007c0f083990f5e1a04039908b2112062c61e81e90aee067c9f983fd076a205c40d8221023637f2110c5df15622a945d487b30985046e300801f070205941fe83b5208a177c6e981ef117221dc49a87330e0a486c2d985b50b6e13b408d815301b20bdc10883fb10e610444ab82212ba2138c59b411b82360c74a8f48b9a01e40c410995d1165908a603988172b1107e67e1924e80e7206c0fc821500e62a24114881728e62a2a1ddc3c314f508a603983bb018a0efc0fc8229147e0f141978a74877701cc06283bf03f208a451f89f710362a244088817151a2a2c20787b3078a29d428d8a7f0d4e56fcaa69335150a116483a85250b064772114c2150b2e0d2c8f4407383f2031440d86011022205c00f8cd100e628a451589f1145a08a451086d32b36255443883bb07fa57221ddc3b502021bfc6168c97036e0822114c0730c02204400f81f9102e206c5148a2d00fe0ff450e8a2b19a227c406283bf078a037c1338a0680ff28ac3d983b51c22102a039c6011022007c40b81f9018a206c03983fd076a03841dd807f02021bfc8228d13192e06dc680813b070233dc6a182291a7501fe1dd86011022007c03983fd076a03840fc820119a2165440b80c5077e206c2fc85e51172275c4e98b47078a2b245b38b6b1fe6254403f8b1c96d71d4c3bd917116752d9e10085790ad61e648ca826b05820c5c18c823292a3274c4eb88a70f5e490434a958329da2cec2978b6702e64ee45b548b98bca0eec3008811003e01cc0fc8201102e03141df85f91172276c4ec83c51596146c58f86a72a6a12542ba856908d610fc7f9876b29d922e63008811003e01cc1fe83b5077607e406283bf084e) (q (ReplayFast.packedGroup 6 0x131ea2d9090896b479c584446183de572a22fc1ef1d39109e3db81f511e50ef655781ef098d0ede1e2936e86970f14565434582ca42545b6430b8a6205cca0542f783ee29f210bc1ef0342117a0fcd075151105d68128b2c825b413c38c86d5161d037e3dc83da80f70e5c38a407380f601cc06f40e79bc6084a06fc81b0163205c5a3407380f604b440d807b042e57943008811003e17845a48b6b0f6602c459480731676178c49991f30aa20e3421884c301be57b2039c07b165201cc038858302e6039c1fe83b5034603ac0fc40e78a4a01ec59487b30bea178458795c303ea43a4514886910e6038c4798957125e12d4a1b40b180f6275c4e980e700e6319c0ba8b3b126602c41c6839501be2c3a0bac07b01ce319c514807300e20bdc1fe817507690bde2f287b30bea1f3c03d840b068a2c3a10bc81b00f6204410b8601003e039c4e989d716922ca4a3383cf1df228a4a75816501c610441048869208247da10bd00b01cd07ee83c8b0e81cf01ec073812d90362a22073c07b1022206ca1f407b80f622f43009225102e01ec073812d21d905d60708169834607e2073c07b025a039c0398071102205a440b8a6313b62764515817516220ff41da80e1034607e459e80b11b7907e62c181730ebe08220bac817145601cc0ba8217167905d60fa8a6300e2068c22f4169902e2aba03fc81304c501ee3e7812d01ce01cc03f897912fa28fc5398811151a05a44fb807b14f61024abc8a8527c202c62f185951fb214a410085f91f5a51148ca867128d202c20b4ca7318ce577a03dc07f10222a342ca812d14e6039c51f897d12f201cc2fc94730bca01ec1fe8201076a1b540b48a850a523f6449995bf1f5a256c338919528d105a63c381a30f6617d429285d90b0650dc4a69041217226648df845922de2a0a03dc7cf081601fc53e812d28e627dc4088a8d01ce28fc0398071034640944af908300f62a1449995bf02ca23f453f407b951a29f4812895f116a420c4ae9031217e1e1c0d18b5d0f6617d44bb897b0a4a17642c1807b11ae50dc80681bb080e0efc36886cb0ea61d540b2817502d229d413383a306820ef41ec866d00ba36da03fc601244a04b40fd83fd00fe20441da8bc915621eccae88787129a41044cc87f5154e1c1409194171e9a4f0c552407f83f607e440883fd076a01fc61682f7041221cc4ab95d1076d0bde0b2817312662c9428a8a2480ff039c09683fd076a165417b820100e601c42fc807f145a27740d189df061654b42d5851b08be2c84a228b3e861705940b98933167d01fe1fe83b50f9e109c03f42f7940a08f428a909c83f707ec3e7840b03f204b440885e10f9e1ca418582f71b6a1182185c07300e217946338aa116de2ac41a595b723ed07ee0fc88110e5207ec18595cf2b921454250c3c515810c2e03980e703f602dc3e7830b081601c42f290732b7e08f41a58a1d2472564a1a5c7cf193a068c81285a712be154c89a41fb8f9e0c2c20583cd04ce07ecae480df0eb507ee3e781fb061701cc0388a2d162607d40d1845f042e2cfa0fdc5e5025a1f3c1e6840b04ce07ec073807306962874ac98adf094a48e48e5830a882f160c0b981ba8697099c1e680de842f24cc0b2875683f72a8406f8ab083f304b40738a43102229943d981f907fa0ed4a0490ff129a2964820899914b64c7caf141f981ce04b452181f9263e319c77d41f993e22044532851514b2179486b412d902e039c03981f903f604b410c8a7b147e20445469579150a085c9ee8a3f12fa25e40388f0f14fe16248d3421781ce28fc4088a8d2af22a1410a823d0786411a0fdc1f901ce01cc1fe81fb117a204454693dd076a1b542ca834b151a1ecc39485e52112052c83f81ed0b4216a435a943720ea2a0c4a689e311ba410410b84e686970ed410a872913ee08f47ce93af150107ee0fc881103de0ff41da80e700e601c42ca81fb0696105c2508b2b14de2d2a250c1ef0942299459681a12b7a117c59f44a18e5241140f782150f66210c9da8a58882f07bc0398071082e298c5a581a10b5a2cf422fc583222605cc3af44178bca374c0f7821500e601c42f0916114ca277466f81a10a762cfc7878933164205942c4924286972a4c51541fb876a0854394813501c208f40fd86ff208a518a0fdc215026a08f484441f981ce07e41a58a3f117a29f44fb8811151a07ec2f7434b9022102410a80e700e601c41a58b4b14ca2c4c2f081a1082e49a4a4e868d167e56fc4998b2102ca1624628434b88120854073807300e245845318b110342338c96c89e90aaa2cf442f90d5126507e610a8135047a07e445e88110b2a1b320fcc215026a08f440881f91696535453241f9842a1fcc2ca89a329aa42240fc42218bb21d7480640e781ce180411087cf101a0dd445e4221844208ec95a80e70812086454588110d5e2a32110c81701ce1024300812d044220441ba8a8d15021b4c2ee845f06961aba22fce2d15190886073812d081241e4110412d8c0204b454542218bca039c204821914f629cc4088a8d0aae468a10cc601025b204400f40e781ce01cc09680a9256a205c4da412d81ce22f410c907901ce22f410c82370442176c408859700e6205c1e78ef92a522d2c58889db13b228aca75816500821ee40fa841123462cac071821110d2410428487f7166a) (ReplayFast.packedGroup 6 0x6ac3c68ce125c21d6c1fe833e8eb7102c5878a1d0eb60bfc18084d689470ddc0898dff0b3a06ac039902b09462c340b187c72b151c8612a82530fed128e089859d035640ac1bb8dff0f1a0f3c21087210f5e0e641c1920f22d2128cab087f7a566269a390c9730d4e507a38fc59d0f5e1d4c99f44a384a60344498437780e6044c7cb84211bfe06ac3c68ce106ee14941ea840b09462d0c5438b41166217640fa88f5164e0bfc1808fbf22aa537c40344a38226385c6ff81ab0f1a33841bb83d50816128c346cb470c2f147451544a39c2e128c2f7ca890b5714744fb44a383ea1edc2e7857f0be2149416c83cf1e5a4cfc48289070ea622ec479900f2062083c87487d90f6a03040b284b905f20e8c1a083dd17be27ac44e850709450dde0398b39150a270ca3395a8838f40a4a2c416f8ba6405a089c1c700e6044c5a1816f00e62aac52f8ac7078a2a1c8038b39101e2d041bb8b0d0ef601cc4e5878d28821c94acf8b311f5a155a1bbc5e100e62aac20991e7128a21dc0b290312aaa49a4593416f80e6044c4e789cb0f1a05bc5868f3716821a3458d85990f1a41c4100841f0f8e1c8438f90532b3e1a6c3d78377062a0fea0b7c80f07aa01cc0898a5f038e2b1c1e281a313962d0c543840b0bc207d40b78331144e091403e949d22862ce40b2877b0aa253820b7cb410f1a1a3458d4113822605bc51f8a430fee069428b8a570a22296482e87ff0afe462c0838f53102505be089816f15162abc8489105120e104c8078b110bde20620b7c80f0b0e4e244849083038e05bc5448a7503460f1421d81c113ee020c53f93210ead05be03981130b0e4e244839031201e174c11f878d038e17f40b7882f10ca0ff43bd858f1fd60ed498e861723fe16ac3ec9409208a274c39095828b570ed43c685ab21e2083c0b280d92aaa1bfc6278315288105be2c39389120e40c480789051efa174c3db90e90b5a1f640b2955502de479c556416f87d63b2a089c11302de295479b884194c21c5e28e89f1059f144452c85170a0a0b3c52b416f838e203c0b78acb15162d1c435816502e62cf4aaa8511165505be2c381130e2e071c4178841151229d49c48909210610ec4fb85170a22141453f816f150121063c690710e0a0ff41da8587038e424443289071212242c3bd858f1146522484189370f5e0efc89c83772aaa4acc8228b2915820b0c0d182e50e660a640e0482f94fa2c3c42888432b7e1d7e2888b068227044c3af87f7901e29823afc1130fa90b3e8528a5a82cf144452c411387aa102c38b878d038e044c40781668227161c1ea840b13b627641a58acb151621ac0d185d503ea42440b28173120e242459e900f210614a43bd858f20d6083c21d81c10f5e0364515808306ee2c7c8b485510172009c08982ce82cf0b643c681670b5a2a243c6875e82df429454141678ef6163c3d783bf22720ddcaaa916900ee02ee4178a8880ef1edc2e985f1212248644828907121210a48079031210643a43ec816f02ce12fc2a7842b0a52161c4d98ac1136210ec0d181c100ee020c58a80b90aa2009c05d88408e2f1e3438b87f714aa25ac79b907114c21e7c98e851710de295a3fbc80f0e2e1a043c681c70fee0d2c5888a8b168e48d41fe9071212205940b983b50e0a242c59e89372aaa411439947f78e2e1e340e387f710ca25e45448a7d20e21e7c98e851714fe21be34d905490cb4244483900f206221441fe83b529121ffc0b990f1281221ac5644851957a239c58548438a2e2c123fbc77b0e2e1e343fb8979151229f4acf8fad105f144454047f78f1a3eac00984210b1e1dec2e98717038e17f48488907201e47fc3fb83b5081652243e39071263a1c84a8f90552b061a6c9f28b288fef4244484908307fa2af421d833114391c5e40787170fed204e2828a5a8fef29843eac78d0a0a3eac52d47178f520f5420581c70e2e2b2c545886b02ca05cc59e9555101e2cac2888b468e2f203c3c687170b5a2a243afcfab0ead16b68488907201e19b42d647178f1a3eac38b8a890eaf141454147178f1a3eac00984210b1e1dec03981f52122301c4838807201e19bc87481650a9e194435485510d9a1c5612a824f07451b3619886af848a253a2d6c3b10a222cea230d091199e241c22fcb3d29121ffa1d8c66d0ffd071e2d68073079a297c5a18a870d5e2aac36681c70ea61dec4178b38838f07bc2f081a30f1a0f340398ff31636162438a8b390a4a05cc2309007038e444c22f8b27076221a408390bb23ca2cc238ad31d0f1a01cc4e5858f0e03229cace46cd80e62a1c5a186b5961a102c8f3841329f91abe03985ad16862a1c2f0878d14be272c35787530ed61de43bd8b39214623a44a9904f2b3a2c32357c0730b5a203c3c683cd1fe62c6c0398b410f1a1a367d586718a022cc2336c1f51c9117be0f792491c924e940b28b3d2aaa2caa2d6c5ef0f1a19b452a896b0b5a1dac3bc959c8cdb0cbc3c6840b0cda1d4c3b587790ef656744e18ccf12f119b6197840b101e1e341e68ff328821c94a0045ef865e441a2d6c78d079a3fcc4078a570a2e29822d4cf2d2966241a2d3d111071a38822d0c18f0b2241b4293c513160d10a62148527084d156e875905b1c91155e27d8b2689cf063c2734555832215462c693cc8a77177447a44438b1a110a273c5e92745)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x407083e704120594904875b07450e0e4f98b83154a10c4261407b80ea1c6403d8aa122c20e5a171c075075e0b8c1fe83b510f201d42e98d612122241c807948907060e548048a208707281455280e1041205940b98382875f29cc3138a3e872f0e5c1da42e380ea1c64550862714a901ee16c840a80eb01ec17180750226250c516833daa421f1203dc11300ea299403d8b3f05c6044c03a8a8d07fa0ed44ef89dd040212bc848890729122cb40ec95bf166e13fc590407b822601d41718a65151a0ff41da81730ba64244483900f0d1e40c4a4490f1165a01ec3ec42e380ea04fe38c8113162501d603a858f0ef604fc10082e303560f3c0b1818f1706079c38a842b2b210b8e09f80750ef61c64257807310f2091417189f7147e1e1c2c394f5271210444848f3121061a8c2038a7485c701cc12283fd076a163c17185a907c20c4c4f642e393e225ac4b7851314b23d147a5413f80ea1dec2c787190ba612bc0398a7d027e28742d08a550b0e42444838909201e420c8ff9283080e104455e86a3211d04fe257833d081501ee364885680eb21e403a813f00f656a4542407b85c601eca908507150501ee1718f2d120e2444429900f0f6615fc0b7875307fa0ed42ce83cf0356038410481652a860ebc20883df21560e8c3c2807a875f06ac1fe83b50b3a0f3c03989ed020e25c2171c5d31e5a241c81894370d921ecc2bf816f0ea6241429283fd076a058c10083cf035601cc4b289670f0e4a0c20889ed2a4223ec511818b2a862aec0518043143e0e8c85d83e7075e35da09fc4af10f21ecc38c85d31616102c50e857f05b24e240b78905120e1d548209031286e1e1c3fa85270d5a26944d4872909662e6c447870d161101d643c87b30e3212bc039824508ca01d451f8a8513ee161c796928302de2424208875321063cc421d86a314e901d6ad483fd076a1ecc2e980730a4a15fc796816f120a241c48489110ea61d5480788a32062420c42994370d9e000416183e107ce3cc4945819f0af21a8c0838323064e01d40b9923d041206ec1df80e111de3d0203ac7b302de174c2f889f112d225b452380e1273e1e1c722820905c607c40f9813f217219a403a8ff688cb29545858a7d081628740b990910a26241c583900f0d1e1bbc23248a7928622564d389ab28cd21e619c84ae90cb1a8ca8c485782e6119682f8209086211923fbc3cf0b3a277c4ee90e5145a144c5968b9b0f8b141c59b47198e320ed419984ae8f13141c591471985b2441a35ac94d193225522d4c5d3212200047aa44e5a82e2cc222dc073155507de0d2852503ee160422d88d711ee21e4272948e8aa701cc1da83fd161914ce0398a86895f01cc089881c88cf0ff458943d9a2c22a221ccc1231ee90e560f79293120e403c889839524910e5e1fe8a7c872b05941c1d5550ffd0dfe0b28377a92e4e2219fc073103900ce2e9902512ba40c4a1b841503ea42fc06f86b112c2243480791b5037a44743db85f12506083c1068f2d0aa6141405f8033296a23c442b8466860f1064a1542c5928628b210dcb49223a2a22089c80f058a01cc10d811313960c1c3c683cf0b3a1ebc3bc84a2860f01cc10d8b410f1a01cc4e5944109461c9434d8b310a022c6a162c07304362d0c5438113067e102c0398b0d1556104c8f38877217e3d3c1a381ef0bc2403c10681570f6e42bc92580bf006640c443c82d90bee2d044e489cd22821f643e286410d9627cc59c85250a660b061638899122e1e240d3421b8582086c5a3878d28821c942828b348583086c1fe83b502260f3c19f85d30582274c4c6897903de14444d989f313860b147968753120e240c38a42c18582086a162c6d50a221c6481487fe85831e3408983cf0b3a510425187250ef21ebc34d94008437044c1e7833f0436093c4ec898d134e0ddc4bc421bab121a34089833f0fee562420582c100e609048a5958d0f1a0f3c2ce821b0f5e1d4c3b5877907320e0c1cb90550fc61ad41758301062e0c646d38deb1c1e390c1628e1e84371e7c03982412b1a086c392882f060e3df44828f2d245d0c1e25a85072849086e03982412a521e341e7859d0bfa225410d839504da0bc418381e1265a4054a8a869328be009c257837e843756341e783d90b52086c53e949b1615086ea9483cf03ee21941d181e120960d04051819f268a086a2d4caa114e616a4554489588222834a0f47f7885626ac4ba89911706104c3fb486f8afe282235ac411100e1ec40b7857f27d22aa21ecc3d902ca1ad44328ffb05ed0dfe137837f0f2218d21ecd3a107b121960b2818f1ff64134542421b8f6e086c417caad0a0a2a9a1ecc3d91033210c58743d98f6e1ad40fb83d9117e243443d8c168d6b2ab428b8aa2858301cc160878d0226167445389cb09460b040398a8702260cfc5558b4307961ad21bbc41306ed0b0608983cb1032094412789d30a3a259405382c10d4e145c4d64819865e1e34089859d114e128c20547f7a09a271a3adc59d072a01ec0f044a38f1a56743b5959e86ef53ec8f3433f8842044c0d5859d0f1a0f3c19f87af0732550c3bc876b1bfe0ddc390946719c2567482a875b100e51242428d9e867f044c6ff83770e42519c0d5878d19c20f3c2ce833f03ce062c0c29561240a171410080b929b21d6a19fc11306ee1c846ff94670946) (q (ReplayFast.packedGroup 6 0x1ec8538b390bb60ffc586941910d241043dc923916621c2c31540e780f6023403980bb00ea0ffc5868b450f722d042d3909315562cc438587fc811b01cc05d808d01bf51b4513408d80ea01cc05d8b1b07fe2c345a287b900f6429c59c85db011a2aac09f87fd01be116a046c073017601ec4e589cf28cd01ee1fe8075101201cc03a80bb1682297c1ff8b0d08060ed45a287b900f62c9ca4088691efa41044ce8aab0a1a2c6c28a8a27023e4fd4315407b80ea0ffc05d8073161a2d143dc85f514be07d4046824500f656fc59c85250bb6444c434886d11e623a424e905f0862053c613407b80e6023412280bb168a2c6c03980bb168201d42f683ff017601cc5868a5f08060ed44e589cf0fd6082459c9095031201ec338408d817601cc5a2808d2b7e2ce405d80730426297a046c075017601cc5a28b4114be0ffc5868395144e039c555813f133a21f44b187b90ff2023422dc70509c90e5603980bb28d5039e03980bb168a2d0403980bb00ea0ffc5868403076a297c0fa89cb139e084c59c909502ca06448a6839501ce2c9a1cac073017656fc58d8671063e505a109c07508060ed41ff80bb00e62c34104c1730bb614943dc85f503ea40944ae900f0d1e23c4109821120be127459380d90862309a05dc39500ea082405d90a7150a173c2bf83ff14fa202c22d4395841217bc03a82090176429c54285cf0afe0ffc53e9145120a3df41ca80bb1c2e01d410480bb214e2a142e7857f07fe29f422dc23115190e568f38a7281770ff410480bb08b601d41048a8d072a2054544439584120e5454295bf0a2e29fa1cac075041228fc2c383ff14fa173c118420980ea100c1da83ff0baa08242328aa103de0e5450e80e1041e21a48078f7d120e14cc52a90a71e5a2c2a299c519160a07bc289934f231e2c1c9e38b08872b0ce41ca44af8002390a232c20900ea100c1da84af08ca429c2a9912310122cfc2998b2c8aa72a942998aa889bb429c59d439580ea0ffc26e8b0f0ebe082403a83ff15420e548538b0b1e5a24147be8809224e2c4a1cac4b3041201d41ff8aa10baa0e5452a44dd895e01d423290a708060ed426e8b29167614ce91f948089bb01d410484af09ba448c40485111659137655684c38a222a92257c46500ea202485384b30ffe082479684af120a2b9455844af80ea429c25987ff08f315fc233c5d50461119603a820908060ed42038a430817448c4048a64880f42447ae83b0841301d420383ff04120ff4587420980ea08241ff8407177601d41ff8894880f101c1048075214e175420183b52b523cb4483900f2832102c22dc80900e9102e2bf82311459101e03a8209214e169c437823503ea06ac2ea9145120e403cab5820c876307d42ea9481041a443c1d843fd902a01d21ded4810761082603a881504110e5e4f8838d8a3a2982104c07507fe0e344048208871b01d41c683ff072e2eec587438d80ea0ffc4048209071a11dc03a83ff072e20621d1c52502e6417c85c847903750e3603a83ff10120e34104c20916250e3603a8403076a0ffc1c6839714aa4244483900f07460ebe84a945302ca2f4458343a3a122241c34780750eea0ffc4288b0b2b9a43da1cbd11d10810e3603a85d507fe295c5828587046108260fa85d514ca4244483900f0cda08348878b3e8227275c4e9946680f712947959287222d01d60398075168601ec03a8113169501ee1048075095e0e341cb83fd076a2a2c55781ef0baa0f3c6eb81a5220220ac43b8165201e083c9d280e1165628aca3c94c900f50e361048075072e250ca90838d14550e5e03a8a8b10f228ac588820905c7175411885130afe2cac4f98b3c841301d453181a3151612bc1048dd7155e39c44158b3d02ca1dec2c7955520d62cac2d983bd09f24d1c59a420980ea2a2c53184af00e6082458883fd2a320ed41c182e2871b141c59a42e380e65464545871d05c62cd21c1c6a30ea61dec23042e38aee298c0d18587069613fc58f86a12a6a01c44339090841301d41048a628463410c8124209a23a2a2a03dcb1f09fe2cd203ac07b022601cc03a8b4481bf160406f407b80ea01cc03d845b22c22a1a03dc07b00ea1c642a982d908160f3c2ce80731396273c87281ab0402058c513952111f62cc40c581e70146140c58d41f7835608c488c407b80f601d4299413fa6e22aaa06fc1a50f0e14942fa81f722e501ee03d8075027e154c0fa85e106be105481281bd12ba0d1c80790bf2062492c06f9159286e02fc3b0413f80ea01ec2a981f500e6275452f407b85b2102c03a87b3095e01ec183845a80f701cc52f807b0ea61dec8b88b3880f701cc4e789cb0f6601ec59c858f02de2c9ca14838d027d05be2f080eb24be130c4aa843110e2554a09fc58f0a5208042ff85e91f5a465492087af0d22560a03dc07314be1ecc0b984dd00e6297c0d1807b078a2194563407b8bc222bc81090eb01b210c4430954509ad01d6089871900ea01ec5588467151a0ed409f84af00e60ce4516824120125634807902d167d04fe089813f00f601d45588a8d14ca0ff41da85d32526241ca448395165904fe09f807b80f60ff41da82e302de174c8b0903f1c5a2a1436c89f3150105be03d82e300ea12bc53983fd0f66174c03983cf07062aa42bf8f2d02de241c3a9900f20620ce4a1b8241140a) (ReplayFast.packedGroup 6 0x4b490a9091120e40c4009816f15fa06444358335156d06460b281731ed105be3d99470825b485457d408da42a2bfa019c2cf14c1004e00980330ab2004c019942700260ccc62f4033802601d40198775025a05bc4d589a710122c4c3c3808d212a473c2c78165032221ac55e826b038249843e986a283830f34133877516f21fe43a68ff282df01d43ba880902de42542ea9091225a241a0b7d11d03ea42444849083120e1a3c80789052082161ca1a81732a9e417c0d1923510d606ec06c8431077e2b3403891cd22ea05d42858b20825b00cc40a884080ef142c583403380260ccc0198077161e2c44096878d1f561414584412da12224148208b1326f21e1c4cc91bf16121c140988f75108502360d190911212420c483868f120a161c2f8885116160f346678753074501de019801300ee2d1c198861680ef07d484889072062241445d858700260b6403a85d50c021edc90c914106ee1f6406c87530b5a0594364858f0a9e10ac62f878d00ee09541a08f4f07ba1044161830d04da1b3203bc5ad0b0e0ddc0b295550b1e4244483903122821d4c1d09169077e0f3403b403394c62954019880f14ca466c3db81f50baa08c435a95470afe16148a087d9041e29743a984bf25b900ce5318a5506be298401987d514c9004e046880f002502360468013076a01d4300861f08365464aed8567033e15e40d88815025a161c8488383120e2424841816f0ef6086c1a589470382059483585b5236e154419c81b8843754642b3807508364f1430f821a82df4244483816f069648f422f434b86965224250416f88c21d4c84889070d1e403c25987ff247a0efc3d7873d10ad04b6009808d102a299453187870c0254640cf856700ea106c9e280130c3e0ed43d9812d14ba1dec0b78a59043756cc19c86ae825b1ecc1da80130be214942bf8f2d120a241c82090b929121fd452c8b9b09c2296a046c12d00260ed40468b13102a424448390310d1e403c482858700260ed42ea8b11291250dc8068b070d921d4c5cd8b0910ae2c2caaa854902ca2c1410685a503461e1c85d412d80262994096813f902a298a096c13f025a297209fc3b514aa1ee40fa877b276a296496e95550b0a0dfa096c47914a902368488907201e241482085d503ea52041de820d2aae05d2009c0750c020234096841b2a324f142b3857900262b541a78700802704b404686012a3215e42b3807508364f1410080bb027e10bca288012827f0f3409f8775103904b604683b5043620241e6878d1f560ebc0968b47161e206419a8a28825b0f34096877b2a9650021d7c335072d086e1d78a6104362c3a1d7c08d18be1c5c84885870eea0f341da85f1120a241c484900f0d1e420c1d88b1303461e1c1d183af161509ae3ba83cd0f7a1efc3fc87db04d654fa1d7c75f28a6210a1d1c17320be0e8c0dd8431285e2c12096c12d167a131c585412da122241c818900f02e619b487894091621023609683af0f82080403a86012a3215e42b6819f0ace4b2440480d50eea101c03a8201083602ec046855b11ce2cea046d0911212420c483868f120a161c2f88995159a2b143c3923d07460efc0468abe8ab721ac0b985110ffd023604687ae880f29840b387c10bda433440943af825a21041da9091120e403c2038b0f10a20ebc421412d825a298c56583b500ea18041a5855b10ce2c422adc1a303ea156c4359091167a05944839555201e5204595412d876a01d42ea860110ce210484889072062522409683bf105648d40b29555208a49945834867aa3215e440e8865a8820c54a99412d876a01d44209091025a241ca448866825b01d42c39389120e40c41da85d5025a1d4c415858f1f5a56cc43282770e361ebc3a6915e90cf0ed482284a1290921962c780751f5a1524ad986a904ee1c6c312915e905716b4428426984d20e9a40cc5870baa07d43db8513267e42441bb92190ea62414483816501c2036c1d088bb20620d043ec8f8107b9109e2f0842690171cbc49f42ab85564322201c42f08051ff603a8a028ff301d496b47ef86d6294a3e5c075264d1f16216929e8eb710b4950471b80ea322a30ac13b0c2913de5a684f68e3304d45a8437580ea0dd238ac599288d040e08194868e1b08dc6af46ef854a4d7a367c2b922491b1e85392ee8d4701d486746698ae623121d2c07507490e8603a83a0874f01d41d3439f80ea0e7a1cec0750739103e03a840e880b01d4202440980ea1022319c4cf2195187e319861e8cab1ef4709462b80ea19522f7c0750fdd174e03a94f88b5301d499c45a780ea3ea20a2c075028916862fd93fc8aa715ac8ca4533a8721b1a291c5f92889139600e8fe888cb01d438d445b846a45fa201d5a115a10ffe03a90fa87fb0a4c93d43958ae23f121c5c38b257508761af8ef48427016429142098bc24e7a09fd2410fb61eba073c1310026452205dc7cb15390236349940e80eb01cc05d8075150d01ee2529287219a07fc0fe912b004d01d603a881500ea2024039807501762d0403d90a71672176c29283ff161a07d420183b5168a17d43dc808d164e5204434920d11e62cc424e850d16364c8c28a8a26811b01cc05d8075168a2d0403d90a71672176c1ff8b0d08060ed404680e7144e50644348f7d04122aac09f8509043a4f1c598420980ea100c1da80bb00e6))) (q (ReplayFast.packedGroup 6 0x4ca909400811b063404680b9004a48e4293418d811a009428c8b048173023401285071611023601289a70fe605d44d580130356287403d823510c642540c3818d1d722474a9180272182172405c8b0908e20ca404640b9846a06ac43189a7135642540c3818d004e2524294859d03221e6c05c419189fe2c1203dc01300f654840ba81911446141440a8a28832301ec4a1801280f7004c2ce81c1004a06ac4d58a1d046a24742db85c50b9607f4317819b0462064403d8077160908c658484ff160a54dc27c8b06841306ac11a8bd2838305d40128013114e287440a8a290a0a09b20d3c41123ed05d60e0817518be004c30f81a72a8208c4a91952105c643bc10442e3826a0b3a118c23115fa2cf40bd8f2d120e403ca0389e48463004ca9094130026548493e850715e9069e30f80130b3a00940d585ff16222bbc93e8b0b0a52144c28c8b07034e2c120e0c17518be187c00981c12a82250c50a8a2b24fa2894a91823104db548451142318026250c27f8a1f21de13e451041c1804a0ce450e41a78066069a0bac175002600944538c5f03820094589833d0025070600981ab0382063c670877b170627cc1a5844308561c4c104c5130f11070600981ab0382058c30f95212baa062caa180a3059d07060128b0b1e5a0094588857f25061044483900f002606ac104823303da0702104c1071e5a24444298907201e004c1e7859d03560ccc4b883b4838308244f24175802600944538c5f035618045158a2d143a058c0ba91f7082227b409880e71446062caa180a309fe287a0bac967035630ac512818f19c21dec4f9834b0886288427c87131445036e59d8afb24fa2d1a012c1c1002608c406d802502262684937851313ba26cc404958713b1044e0c783cf0b51009601288150226036c11881c1004a004c0d585ff0a2605d4294859b0066203c70581a724de2cb20d3c5e9087a152420187690dc505d657e958715e5044e06d82310382009400990a7031e43bc3bd83cf101e0e841a08513165a06f459540db82ea036c195826c81b7009440a8025101e08c400980db05c62d2a06dc013079e00940e086a102ea1ca40fa85d50be21edc28981132b5205940b581790a4a15fc796933f0e3e241448389090ea61d643aa8785117610a480790310742506492587d90f6a0d0406d86df07ba24ac12581a6846305d40128013046228941c1880f28360f3c3bd818f145a0e841a081bc846305d401285d50afe08c41bf41c1804a05d41858383101e14640e08af087072854937837f901e28b2185c30b00260d2e0c783cf0ef62e0c4f98f93074d0c2e185832b901e0092185c02500261fdc4378466859f5084a1141c1a4de2c820bac33900490296288850513764684591406d8a3a5522012c06d03ea004c0d580250f1a0294a0f880902ea07040b281131fa61474107c50716650706a0f80a502ea144c0e095a921de147459441c1814a507c0ba81c10a3a2bea0baca15145228ac0e095a92b0e5522052c01303561e340fa8ce102ea507c00981ab2a86028c1e792450b524c54404878d19c21674ad4857f084224c410781250a5e477c243871f0d19009603681f50baa009462f941f04da4254a298165014a0832136c1f50baa044cad4857f02f608c457f421b8a521dcc8e78b970f5d0096009806d03ea317c853802502eb059408940a590d24104052851302e9083e2ff933101ce558411985c50171009600983cf0eea429ca0f859d07aa06ac2ff9543074e0e84a068033027e1dd40b783d50f5e1e2c1ae802500ea1754ad48f2d120a241c820900f014a506428983b502ea09bc107416f84aa093c1cf413f8f3243ca089c5d5041a48fcad440a5a04a28b2036c0131c2e04fc1ea801300da093c31889dd24de26841e787750ff101b609f8013035608d443185ff0b3a4dec089816f1c16086c48e85b70b8a17240fe93b7218218bc052926f06862b343cd87a90af601b46648e7b1cb20a4c65e421b95f6145c578850515ea06460908bd482df167411a81ab23d2079404d816f262e07f448e416f804a10ac8e7819a82270f3c08994671c42145c4d7413f80261804ac2408d83560232052d3691f4a01346e2408d84564cac24d40338f1e427a009c0130b0e54940464013806627c400980a5011a1804122813f1e6e0e3209fca5503820d0c2898a5d14b2163c40485e908124cdc70e40a5811a549c0528a65027e02349378a55040200cc4f8896f12d649f452e851314b207642838a5a814b0234a938033072d0236046880f02dd02360098601006609140b7808d083e52bc7dd832b032242a42bb8a15149a4244484908308762adc4d094dd29c22bd428180a515e1064652681a3032e2bdc185923d1202369a046c013149a02340c8416f802618040198245142a2934848816f04362bec484908308760cdc55b421ba64a04c42848af4841f44c493041c182f639aa019c1c12a4e00cc3c68fab0066296c407850514c10706009803303823cdc57d820f0a222bca107c0130066070479b8afb083e1414abe8af48383004c5268033011a203c0c8408d95de07d48488907201e02320c8cafb15de42444839031201e2bf48a090e924d216b43a9816528522bca019c339006505be5268aff223a2bba096c47d162902362ea8191041900ce0198587002642444849083011a) (q (ReplayFast.packedGroup 6 0x52824b3c42d2185256e21691de92a710b47db40e9885a03a24a8c42d29d9252e21695ae83d710b40f54949885a56c21bec42d06f9251e2169560928b10b49804943885a4e0a49fc42d2a71148e2168522927b10b48694553885a154a49dc42d2b05168621685a0926f10b4a4a4931885a445a497c42d21010e562168394925710b49024925885a5752389c42d0e25245e2169056922310b49ca490b885a45f2481c42d214124062168a0c91f710b48db445b885a116a47bc42d29fd23d621692de91df10b4a5341d9885a07623edc42d0fb5239e21691c091bb10b47e74697885a1a5a466c42d226123162169052917f10b48604771885a1dc245ec42d216d22e62169076916b10b487248af885a3dba453c42d1e651b9e21686e68c6b10b431a4027885a009a44ac72f19d1223e31093b090f30aa465241e98abe15b40f4487590ea0a5c5f448759cba0a44741445d885a053407a845c90e3053426b4381885a0e02437c193032e013c6b5486b80e61fac40e43018fd60c02433c5770ace124a431c2cd0769215e1af801e90ab0c54186485387824232428c4770d51210ea008b1b166214045a0430b8f1a454a113c42d0af6477c1138f62811b0234185836d25f90c2e71a83731bcd006e421801b0615210e6d08da306c2366a046c08d1b6120660398819158e142c55f4841883a102240cc07310322b1a180c301081d20ae1e08a7481bf507c06f48198ffe485c54d47f7883a0cfa3eac7b517e231841b48c348f6b1ed45f68c028f6b0d841b78c468f1316743d74785a4fe0d64959477d8efa35441b48d3e8efb0d841b78d448edf27d4801475f8ebe3b5c1b08ecc8ebf0dbc1b48ec88e9b0bec14e8bf88e431c843a68eef06d63c523acc07521351d36390837106c63c02390cddf1b920d946e7471f86de0dcc6e747178e2e36ca38cc6e31ce51c5e6dd82df19f51b8e75482df1a551b3621680330ee1153e02093fa84a3153c12889d913421b344bc8013131a458481a89dd289a269a2a7c6cd04a227644d0825304aa26ec2a7898d0dc6141c81a8965134e10741f883318662103a371c6cd04a227642a7898d13ba45844bc42518d9a09444e186e310122772371c9790afe004c979898c84a309444bc86cd002626343b988090e2e48ec4ee425192f21b34009898d13421804011801104a209540c98345047e1b8c6d083b31b391c5e9dd90b28e030a4c65d46cd9396204436646e392f226840118011032625aca78885513b242544e1432f865e0ed2366c01f12f11ad693683b48d5f16d494640d1885a094c068411d88e20474995468d8ff21c6ca848276820312cc07286d90dfe04046ac466d8482313a317c131047910b621683212691187e1ae83a0861b0c3496283b48c2f128c245c77905520e9a1ccc70507311216242848b0af516b65a086d7164d0296052855b964e13ec59845518bd61df458084490cc1153e00989788a4f14242818b1c85a3094c16844eb81e212a466144a186621012167c2cf2955126e5c48b84811b02346d1447986d2379a233c0011bf50cf61c3833c88c317a49de445f9f5a56021dbc589076d09b607b85e904d9110e2f48a4e88771a3c807954f27ce417a217c705203d10ae21e87148853048cabb4117a692045a201c403145e28cc51b8a3c880f170c2de92552261100e5a9871916b6143c5b043ff8b060e8a1dec1a32a210ec64f390611059026604c934a812b025495b439f874e05741cf40338b3200ca09fc13f2a790ebe009801e87474094a45895e872f18741ac438d8a0a14744fe438386b2279a1bfc18f0b221dec1a5832b268615e4a73432b874e0cac1d0433d870a574c2a743338ede4c72195c38524450ca63a98874861737941b18de6858b4cfc7f8837684db10f42a487150ed246e2134c16525a908c675890908413005c5a74175831605d40f0419180ea3f320bac04300820e9a06dc255049e0ffa05cc14d03c102361b78d9a80f701c46124025831609a2009c07b0172004c79b89dd102a05d2009c0b90402023409a8013035600942ff860101b6082498a878d295e1c848388c311f4619e44a5851d0a262ca20c6c5151645036e05c808d026a18041048809295e06340c880da831b1e340c6420980f62d240c8c51d011902e6012807b1626203c012808d0a3a2c3a046c07b004a004c0c8808d040202e48e79095137e2024027818713ba082451640b98c02004c012807b032202340d585ff01721e3479b9147295e41c46188a2909d607062828a228323004c03d81910382202416241c1832201ec012880916250646009807b004a180404680b90f1a451ca578a25145649f450a818d80ea3d0a05cc07b13ba05d2046ca1d1c2e2c4a03dc08d102a0634046807b002602e43f981750322144c4d94191849e094487793930d42075c0e880ad0fc6264a046c18d0a26004c05c807b032217ac9e7808d137e1f040c681350356562c0c390ef034f01b45944191831a1fcc0ba851d13a5063603d8013017202343f9818d02ea17ac9e789bf0322061c84a4191831a40da03dc013011a548403d95a700f63cb448290410322141c28e8815166506462bf808d0fe605d44ec87b3205e268403a81a7278901ee04687f30026063403d40b9811a004ca9082e30322205405c4191811a1fcc0098175031b250c4b240b9811a) (ReplayFast.packedGroup 6 0x127c3f84395a3b61e22195c59d011a078490482b70f5d0bbe2c7877b06560e841d386a70679040603d8a890202042c5448101168e2d240098dd0820301ec57d8a89169203cc0098aad03de440420c8877201e3ffc8868b3a81e701ec4c6408f865a0414177407b95122d2403d8aad011e04040f786270832413426e8a60811f2a2403d8aad1692023c9518960811f2d245a387b300f640e4556407b828a2a245a489d300262d04047807b0b2a24cc25b8529102e1dec8f98165009e06245308b472b722c3c0d18395163a23f442f88612082403c8fb94070822265451b8863128624941bd85c70aee15e4485822701e61b6a1caca8913a6205c5a395b9161e08043bd91f31266062402785e30a46472459484fd166611a409384f30f8a0e547bb42d985b222ca064c2d9019103ee16c80fa92ef0b644bb479385b21e4a3b6c2d90ed91d6616c87588d1b0b643464aed85b22bb2579c2d91fa1223e16c888e95cb0b64961487985b221e21dad50107690c1616c83048f871f0c1da42d185a20ed2136c26d07692b7e93a83b486ff0b641bf496b92d60ed2195c2d906552b5616c93b283870b640e1459f85b2167a568c2d919ad2aee16c9486953b0b6485e4a9985b2308a54bc2d917f12a4e16c906294f30b6468b4a6f85b24f42173c2d905cd1b1e16c86c694a70b648dd4a4585b24a5a51ec2d91b9528deadd83b481d303a41da494992920ed24a2c9450769250e4a183b4927f24fc1da4a3385b255fa517d5590769283692683b494130b649f54a0385b24a424fec2d9274d040e16c810293d70b6472f49e985b2542a4f1c2d920a1277e16c92c093bb0b6494c49db85b248a24ebd3d307692756ae083b4939f48ac1da49cd85b24b2a272c2d909c9237e16c88de820b0b6408249c985b2419a4e3c2d91fdd0e2e16c838a938b0b6452249c385b24d724e0c2d91fb926fe16c8d04936f0b6484b49b585b255923b1c2d90ec5250616c894093630b647c240cd85b2033229fc2d90a7d001616c8004935f0b6463b49ab85b22aea126c2d9049926a616c90e288cb0b64232473585b21cd24d2d1cd0769268e16c950293430b64963469f85b21a7a361c2d90d85267e16c9258933b0b648cc4995a7360ed2476c2d9240d239616c936690630b64931476185b24d8a38dc2d918f51bfe16c93088df70b648ad46f785b24aea37ac2d924b51bce16c871a8dd30b6480046e785b23e1a362c2d90d89138616c8f82893f1b9c1da440f8dd20ed2184c30907690bf617e83b484f70b6413d42f985f20ed2200c40107690bee17d83b485ff0bfc1da40f981f20ed2178c2f107690ba617483b485df0bbc1da42ed85da0ed2175c2eb076903ce07983b484cf099c1da427585b209d213bc2d904ed09ce16c8272880b0b6437f42d785b20b5a1edc6f507690f6637983b484df09bc1da433b85b21bea183c2d9081d0b3616c840481630cec1da407b968202c459d808f15120404085807b16922d1c3d98a89060e07ea03dcb49168e1ecc54485db0bca17d4530817300f62c3c0fa8f6121d101ee09a85e516922d1c530921b047a160c54485250bea1e1c0d1807b237e565c59982cd21d6217c27090b8859b01cc3c385f51512068c03d917b0822080405d9597166616542c181730a4a274c1df83c515920f6c166834f0fb60f621edc8e511da42e485d883108b22c74a9581ba87b3428c82f875308621ebc2ba84910a4d01ee2c181730a4a25744af868f2106235c82f88fd03761164218807b16390b361e28ac9077e160c54481730bb60fc416691f712ba403c347940716f60ed2166ca89026a0ea416682d3076a03846e391bb1a810ef693083b4868f1bdc1da4101902e2d02058cb4101622cec1a38b41011e01cc08081fb14c104065448b2901c605cc3e78101257e160c0b983bd1fc50d1e1ec8b48820304d408083b4811f28a45a08b491512007c058835f15124584556808f18ce2ca2047ca8922c22ab498f8b330bc21ecc2fa8073093e2f2408f8b0f03ea40940de841512ba0d1c85f903111e2023c1ed925f209e3d945d880c30ec103de07b83b491ab23544b087fa931b007c54448b3a37617bc77885e91e5103262e285bf0b96032496081c303c115662ac83b48423084430088171022042c544421195f609442ce81fb16820844404878d168e2a240f788b3167640d4587898d28ca241c807924902ca512ca20891720da264699e8b28931b2a245a08b470b0a2c744c68a290a0e144c5999405165126362c28b1d15f607bc4598b3b04a246845949321267908460fd881d16822bec108909527ee2a649098a9684232d040b28a891ff610645a440fba90e03ec46e80cb07ed07ee54481fb155a004c5a041fb842207ec556421195122ab44088601003e08dc0d581f50b2e205c1e7958d29ca2d244e98b47116a07dc59d81650bea1ee42f08a29082214948fb895d201e40c447882110fb2127406c80e30d9254bc594409583560f2c81581e5012a0614073897daa1a009a4bdc7db12f324bc3d74977829a070a4bac5e70fe125c60008df08ebf1d7c7328e7306ca399a4b7cfa722b925b60b083ef0f960d52360c28f16f910b63608634880f10b420342d1885a0b42136c42d04d904a6216812892d710b4a6d4127885a049a135c42d04d507de21681f6929f10b44a74969885a)))) (q (q (ReplayFast.packedGroup 6 0x1b149624081837202025d7c02d18de0b745fa4543976630342a18c6a9753042c53f4b89963e2cac2878a2a970b3dd4104929c97072a0453f850f13ed2db64629240940321d466249e3957e143c560493b802629d2496c6b301860b2a493ca251252289a488cc4306c62f1a41ec55f29451d5e79691fb15191b8610082cc8dbf2024366442d8cde10b2215c42b0ed2244449d46b1970a278a16cc2d92acd19061208df4897f289c00989f6858f03bc1b28b7b29a601cc1af8307058e0b261dd8809075d0b1e11f8df481df2dec07782c702a23792163c0ef16f6534c1df819d1bca01cc5a940ef858e0efc5bd8cbd01de0674a69835f060e0b343e082c917060b6473e8d3116b60c4c18783151af639648de8e7e8593534c03983bf2ace2d6c09e8c2d13fe27ec28884bf14021d0473e42c796f603bc1638b831a62053c6f242c7877e2dec65e8339066a0c545b682c7159239fc3968e7c858f0a3c1878e5881df534c1df80ef05fe2d6a077cb7b077e2e243af80ef1cfe534c1808e7d1d0202fc32084bf18f231fc49340ef96f63a040778e7b29a60c0473e8641058e0b241908d7a8593077c18d8e58858f2dec0778e7b29a60c043988e7c81df0b1c39483bf16f6534c1808e7d097e2e243af80bf01b2067436f82c901de00ac01b8cbd1cf20af4228c65108a10b261df8b7b29a60c0473e84bf17121d7c05f86b11d02190441e88451f1e24b416487570dc11b7e09a813d027232f46f28d7b057a017c96642c7877e2deca6983011cfa2e243af80bf0d620b1c7408641113e24b425f86de97130baca694b7b877e2dec5ad94d30f6a0bac5c4875e8eaf0f543ab4b89860245441e08fec96f7534c17f87b586de0d84a6983bf16f64bd429f8d8b0f6a0c1c16687c11706454416e8ecd0fda032c1f68315049a25dc7818eff1572336a5c2c5eb13f92e0e1df8b6c96f70d841b783bf16b60b845b68f0096f32de41b7836118912de6602836517dd2d6e3be8b5a96db0c044f34b6b98c60da45f94b6780b645e25b2c1ef0baa4044134433f84d2449c43b900f217e446c5b281ef221a05945b389e5067d2d9e200909516152d960f78073041a49242f08b0d08022d0a3bbc78d0eed2d86058824095c72b8c1204b5b9a360d946954b559cfe0d9475543f388f600dc31e83f2801312f40044b5383a209121f9c4bd07e510ce5128a1f0866288240cc269103229d25a8ce29175e36c25a7c9f50fa911e671a84791c351ffe3ff8b389693170ca1983fa946f2c0451b80de96032c04513851516812c062898511145128de51b8afd26fa069a57ec1c1041f083c5144a3796822c9c9be81c093bb2cd454189d7966e458455348bd917a51024cfc013160e2cb48918aa4931b1ca44c6499580e607065aa851d0381264613492170ffd1da63b48548931b4cf42828b2292f726445a0482f905e2aaa4bac07310850d9e0398b26868b000406583150036169c13490650e520c4c18782cd28f625dc1f3804b12ea09641a283671b3a36bc8c48d6492eb37cc6f68d691572328a1a2c25900020c3c18990650e5235bc71391891bf10bce185881c80370cd44ba82ff0d920004179801b07a20bfc18a8307102a20241348101068a36aa4bac2bb1822006e17f82690002006c4a1c3e70599242e4858e6d05c234e2485c2dd05be3492435ced31e260b7c6a5473d8e7a21aa3e1c2a904e91d5e3e784088d9b2054080426984d201cc03a8af88d4b05cc8518f5f280d09a6134878d0eae01d44078afb2896141457a42698f86004c366807515fe1a9448582692129242e03a8af715fe1f0c2bf801325e61b32352c07515fe1f0c00986a50d991f0e03a8a7a8eaf01d448587c30eae2bfc8918a7a92171b3403a801314f51f0e03a8aee8eaf202420446cd80ea2a7a351c65906750eee1dd8a3e89530eb476140c58bca0312135c65915e504665af9374818b135c26a8659094e0cea055c0ab0092010c06282392ae103160558339018a0464028804901ab41a442140c5867204640558051239e01248348043009a003c00585ed049e526488889d50702125432c86930d4e3094453827508b2556c2548013067a2c3452f8b450a4a160c06240ab8672046406a859904d61a8c3ba86cd0dce02ac1e690868d9b1a8c3ba897521ee196413b46a393523bb4139426b8bda093c2ff834701ee1f0c2758fbf0b82129c48586cd05f20ef208ccc671039035606a8339023209ac1a389d712ea0ebc254c1010eae2a1a135c0d5023217b4127826b12ea09cc4cf86a3095203c426d46a38d4625cc48589428d4717b435149758bda01d43ba86a38d5e1fc2115c90b04550cf65428013167109e62af852d12f504664ea811904d71964133c33504ed04664ea82390bda44f42b38073049e135c26986af12ea17244ee86f5070e08ac8b481191261035619c85ff1f2214a46da85e9103a035425481ff0b9a1f7c27540d586723e446da943b103a197c12785ff121609e413389a90dce035419e826b0caa1a8c45386e508e711cc4c64267a8761dcc2f4834701ee099c7df86a31f49099e00b826712e64a9a13cc24f1f2217a432f893d135202c413c48e78c46129c473498d925e30c24a1d519059923f60098b42916726a426946db873632bc8b444fd849e009c498805109a9137631e847f07f9127e3c5878f119a) (q (ReplayFast.packedGroup 6 0x9947c891e3029e559c0da84b318d22dd46358c0d00b227fa05ac02d05fa2fa414e804d1f16093c09980d7064202d20bbc1e9032902d6127802d1f16013417e8be9053a04cc06b831d0ad600b4127804d016a30742e1880718ca1714297856d12562dba06bc5c50b82035a099c29d056615a42b5852b062a19fa05ac2fd11ca0e1460e85c50b864c1c988402d8a5214bc01680b50265035e06b8562826700b429482651f2204cc0bb838722cd05de297852d06b200b2099c02d0a5a14bc03a8358816b01341c2819a805b01e40168c5b188602d413482f912220d9437a8c86816b31bc016c30902ee00b414e936900f2099495e86750e8630a2016c30f005a0a741b185c10b6214a41328f9109b601e405a8133172102d6187829d00f2099437780b502a24cb2099c52904ca3e4441e8c69238604ca1b1c26905f226fc6b682df16fd05de294852f02ee01341b1807503350d8e03c849682ef01e40bb85d3092d05de2e085b10a5209947c8830909b605dc17c8b91061217042d8852904ca3e4426d817705f201e48e185b1107a170429482651f22136c0998c6882ef01e441e852904ca3e4424b807504d2268c1b18c55171e2dcc5df8c57098211fc0bb8a6686c70f0c1b1838b17150d8e1b1848e871714a41328f91187e2dc462084c108fe299a041c5ef01050c2617d8c1100f215ac2af83090dea1eba184c2fb009214a41328f91061220d44da817c86130c240be436785f60124127830f01962464189861b135e158a184c07900e6169c2e9801b107a2eda0bec0790a5209947c88c4d22ce30ec32e874d0a3d01e603c82af0b4e0bec02490990a7e31bc03c82fb055e012413b861b0b4e2b941bc80830eda00b44e09353182214a41328f9122ce31cc61d8bc118d62ecc0ab8c690fde00ec0da930d16e900ee212803b0872245446340838b8a170c6094079855e14a41328f910b8a1704296856d0b6201e404184db02fa09a417c8d6d14de0c241c5838f05be00b499983e106262fbc11984c1164a2a941b3921715010e3e134852d0a5e0d645bf438b8a5a14bc1ac8bc6861329bc134852d0a5e0d6c7e48bc716fe0b7c016417d80f214a429787a127b20abc03c830901071bdc17e4079855e0efc29482651f220d7c03a839106f20e4c18482fd02fa00b403c8c7318d2459c5c88c3b17820e2c3238ac501d6055c58c8083296d05f632c82fd04ee00342e285c313860c441fa40798cb209dc014852904ca3e441258c6922ce2e4461d8bc1071610945488a77017e055c03c808302f90c262d8852904ca3e442e084db11050ade03a830884cb0adc03a8265061326a417c42b7856e1e7c2b4855f0932099432f89af06110ade15b87a904ca0adc2b4855f06121b9c15a84988613099429491ef0b8215a42d8855f1dd60bec26c42b784ca0adc29485690abe3bac63742b784ca15ac15b8ff30dcd0ade364826505f6207a132c2b7071e09bc1848385072201d412782e905fa0e6c1328497989a147c61d439b856e0c241cd839125790e3e2af82b706120e441cd8385071e1196329846486130c242af856909250c267c583090cba26bc15b83090cba01d423b8c6918de0bec6538b91005a190c05f84f486132e9418485690abe304417d8497029a559a454c56b0abe22a25d2c55f0ad2124c7c58ba4910731bc294888322ce2c925d2c2b7061201d42948ba5164a31bc441c88317212e9615b807522cd2dfe5bf8ba506d62e2a5e3cbc7190e0dac6214bef99022f141b58c3e856f15a42af84930ad2157c15b8490861317042b485b10abe134c26a849309221bfc1844b5b8082009a547cdc305b636e23becb5b0efa34724fdcc47073e05744f387d693f339d45f780ee8a17142c547851913f5142e289850b13f130f60b0815b074123b69d687d691670e94a5d87d68c4723b445944718c4618642384a33987a3e7c5198faf0fbe3f9a623c3a7105a1f5a61ec7e909a2101261ac7310e5e3c8a54acf0905be351a4ffc47f0d0a00c4aba438d93fe0e342848a94985700049aa44718b1e21e2097c471025e13ba4ffc38d13fd308e6748cdd0522333260bc061015d302678482911d85301e16b861b0c521a325e9cd111a2928c6a838e2a93430d7c53789a11461158e2b685690a5e2f4a037c5630ace01ba602d0732acd300e9548d9497f33c7c675829b1e111bbe37792e500860c325f8d4ef19e92fb63ef8a3297d319640268276977b52fc16f94c496db27bc0828608872f09cc13a800f072d2b7601f804703c125e600f8a7a8faf205453d87d70c02203c00f47d7901e29ec57c80130fae2a7a473c45909e50c9e193830a8c6318c45b645a3834a168a46bc61b11cd09e60b7827890f305bc4bc4785938221e23acc41f0f0916a61af8bbc87630d7c1d844dd806213722a8c07507a50ede0d183b6885b1bc42a840db81b609421e5c25308590bc63ac82f0823b024408e4025879600921bfc3cf06fd044e089825082df05bc12844638b52094215fc46304d1073e15f81ce81d34f1407445538ae2154a272c52f09c911960b784648b47235c2d285a31b51235e2fa878711ae2b725f3d16114552f7e0ca83a497ab1d04186410b86be042a5e9c06f004d2f461c288e497773ca44ed48759d061d0c3a092ed1e0e3c2443a82e11816351a5d8cfa515ca1bdc26b41b989b2) (ReplayFast.packedGroup 6 0xc54189830f1e16363475b805b233e29ac3568f070e7e3c2208dcee11e4500ce19b89e5077e00cc3eb880f04ea1d0414d8339103606e418a8313061e0d9c08d92e686cf214c1df8f7310562b741d7824083730cdc4f280330fae0a6c40d880f04ea1d0419c882b075e4f0208dc7290e863b0408d8139140d046e6978d5b23123562019c81b077e046c19c8245077e1d0414d803306220df41b3830c80670efc08d8741053627940dc89af03a20d9c1ce830d25c6203c4b6831327da00cc5b741b993ca0efc08d8339066e06e413b804d1dca550a0dcc9e506fe0efc0dc874105360ce419b8367061a0c54189830f0c161d0c21c925707260e6a21cd1f909e654d41674367877e0d9a019c3bf08c6167408d81b9028a1d0414d833913ca0cdc05d892f0e761d0c3d788c5087226bc0e58033061e19fc237846b059d00ce5d78bd500c200cc4c04439877e06e419c91f92a6a19fc18c84f3059d0e4e3508494825b1b9c2498b89170630b46ac8d5519261b64096437d93ca0cdc13b804d1532046c19c837d0b3a079c0d5881b04810df608d83391036091208dc1b90e820ce44f2833706fa2a5c08d833713ca2a6414d8a9706220c4c187880f1c6e0a6c19b8393146216ba1c9c29b06724c945ae879d0026206c513437d8e820a6c4f2860906cf0e4c0dcc74105360ce44f28337103606e43bd876b06ce2a5c0648ad1139a09145d593b91bee1f2c189830f27160df4900892f0d2219fc23587e305c6281a064c367103616744f28337152e1dac0a2829b06722b4455d8bab08722ebc9e081ab091e1f342db80c9044a4a02247c29b13ca0ce421c8baf15a22aec4e6859d0ef61d4c0a2833703561f343ca857b091e0c7420d8c031bee1f2c9668165260604ec493448f83560cb449589ab008e47e221cc3110626032c7b98a5315ba0e744b693f086cf206c14d833913ca0d9c1868311062610e4238915527d911c6120860888730a6c40d833907f32794122860886cf279419b838e83731d044f2833702de1bcc0dc874f0d1a0df42e585b502de154c34884711f7e1abc87391aa83730cdc4f286f302de1d0414d81b9152e0d9c62389fb062a0c3c0658047180e009c9c5834f125e18d43489372837305bc3a0829b13ca0cdc26b91550dce311c186804f0e860fe422a858f0bd21ebc2a981b887f3279419b859921ce21e43c582d50d190d9e19b89e50de6206c0a2829b06722a5c6238baf06ce011c4ef85e921a10d9e0a28abb1bee07445d781d5038a0d9c3e6860a87eb2a5c0658a53188d0f065b78e368737278c50343938672559c4f2438f8dce135a1c5c41b25490e161e0826886cf09041b1c93b158d0b8e17194c086b7527c56343098ede237a181c001189e2f8c51e411b8002046a17ed3771a010886558822115510ade06c8d771d1a3a2c18791bd1cb507a66278d031be237cc189830f1ad246f46f041dd83d2077448582df0e02395a14dc9e5102a0c1a148c291053632e2139d15705320a3466641e99cc23a8c1498cc683bb349468c8293191905b60ee81cb0f9903766bb886b01ba05b464785d31a8e0b7c767416d81ba05b46bb803108fe07a413982df0c863ab44688ecf053a20ec13489bf1b820c646c3813700ae28e40b8808684e734b4699829d1a8e01d41348763137e09d41398d5119fa1874007836b19620c6469f88c7063633cc1ad8f8f1a9e0f5449641e981ba184c0b6cd7702da0b7c76882b71d9d05b66bb8d491a660adc54a40dd9aee3b546a6824b1e1209a42e982b7191e3c4423f863d03d23c546b686f5050e0a746e78ebb00b2243c44680dd119205b421c41e99e120adc788863d04d201d43a981e9137e0e5c39041e988fe0a1c14e8ebb0333199c345847f123e248c46488390d0a03948eb417d8c7a18ec31c8f2682ef488476140d79cee4daa05ac3c513e1020e02f802680f35634512406380264584502402d84ca035c01682b1029a52f48e3402d81ae012403c8083029e00b4039807500c60912016c0d705f630440248079005a20f403186f5115100b606b8c1123c600b403c852904ca3e446348b75238631ac23f8a688107035c17d8049016a01e4294852f03d205dc2f78199070a020c6378367000105de0be833902ed05f606b80b50a5209947c885c10ad216c42af84d3227a05f40bb92d309ed05f606b82fb016a00b42e185290b6217bc37a87f115da31ba0bbc07901ae0bec02480b5005a07a42948a5d1ee630aa06bc0b5005a14a41328f910b8216c426d8b250d0e2e6425d8b9e816b1d0405a807901ae313205ac0b5005a14a41328f9102ee05f417e81b7178a11fc58c42fd80f23e2c41e802d0a5229720bec0d71f162dd20bbc0d718d60bf429482651f2217042d88c11185213544f540b585fa01e42b5855f17d21bd4181402d816a00b406bc07505fa15ac2af8079134618ac3d740b581ae05dc01680b505fa0c24270817c861300b40bb925101ae01e405a852d0a5e187a0bbc02d016a0bf429482651f2217042d884d522ce1d043f2840481af2f6c0bb831501ad05de03c802d1f1602d441e85c50ad215ac2b680d7062614ac1888233261e1aec17e873f139204ce40b823e81af02d4016852904ca3e442e285c307f2459c3f28cae816b00b47c580790a5214bc02680b502ee0bf45f4829d05660a1c60e8f8b0a52))) (q (ReplayFast.packedGroup 6 0x27c409382099f3a09ca0c4c7f3075e27da093c4bf050a12fc2c5825b2b661e042f1852912ca1fcc1048a1d040224cc2918189143e140451185a1024e1f12138c81b097d02d625f80b5103628a205ac4bf046e14c416780b5140e27c44fb85830a4a28ac0d1827104ea40c4ae8832e84eb1ecc3c385f512ba234c8df899908b21c148b68a2284e31ca43f98a2104ea09c2167c9f7097e08dc4f88a2514561ecc3c387f30bea160c29281a321d6217c82090b9237e1164382881b14522664511922704e9096e25f825b050b2044516425b944209c43f984bf046e0a1412d8a1d102e12fc3f985e313ee004c4b2810b142a106c09893990eb50a16510850d143d09d65108a2d145227dc8da8a1d0f0e12fc3d9907913e2068c13a87f5253645ea13aca2512ba257c347908320be105c21888db086509ce5108a2d145246d450e891304e313ec5114209902e28b4812895d201e41044fb81f5041228aa12dc9f1145a09144fb81f5102e28ac812895d2082403c104d3c9222628920f1c817097d03ee61680fa83bf365425d8d90837314d4a6282df1e350026407800882ef04a494e412d8f821b0a07dd56913ed02de12089ee8013206c09680fb0012186c14d833913ca1d0405b824502ed02de004861d0c4203ec05b81b90e861de43a0866103be1e6c3d5812d0bfe186414d8339066e15b40d7866903c60d74459804f182e28441b141e38012186419b862101f602dc0dc87430ef21d043308669035e1cec19c871d03c6113422382ce83c7080420d80e7277e254a0efc7f9074e0e7c027892503af159c94741b9825a02dc19b87d707a6214c0dc412d816e03ec2ff80090c3a186414d833913ca0cdc0d58363025a1f5c1d7882b04b22fd474187410e861e6c3d087ab1d2a532c3308273090a075a096c337067203ec1b1829b13ca06ac05b80090c3204b455d82850e862aec5088ec1138e00fc7e5412d801202dc07d829b0e820cdc1b1830d061e1a641e78ec0816f0cdc4f2829b102a002432c8653067203ec0ef859d016e1b9c310861903c627040268a6f16a606143c280e70aea0d8c1048317050a4fb455d9155025908260da8c2328862fe46c9840d1e31078e19b89e500121974329833901f6077c0d5859d0dce188430e81e304e20f3c1bf83a10f1215d42488209124a0d720f1c33713ca0024329833901f61b9c5018bb1075e12545c141dfa27e02de19b89e50536002407d86530cba1964310861b016e05dc2b385790f5e0f4c138894f0622152a0bbd07d24220b5c2a540b7866e279419c829b001203ec32c86e70c42186c2ce81ab20f605dc90882d7124217240fe81df231a078c8f4804311de02da0f1c59d079e270450181e283bf248483d81ab0b3a0c7447a92cf079e0ebc5ae41778092276c29f94c281f7077c19b89e510360a6c19c8275048603ec3eb83d3134103ee19b89e506720a6c004861b02ee077c32c881b04ea090c373862104e2096c16a95670d5e03ea16acb6f0eda12ba13ac00903be194c32e833713ca1b9c40d83390b3a096c5728049079e1e242bc85750922090455d898484b700240ef86530cb20cdc4f286e710360a6c19c838f04821e0c1898e3b1a1a35cc71c8c2d1469077e0ef881b05360ce44f2874108e1075e12d81d7041223b20efc1df05aa00220efc2750f42077a171cdd7169509d640d829b067227949e0800906722794065947b00961d0c33041df90360a6c19c89e503be311c0238f732781096e4fd83830fad077e004881b05360ce44f287792782096c4e681de84b7011c7b941df8fae2d7c06b417790360c440bb842307aa0c7c18e829b0e86077c7838f0b1d9e096c6c641df93ca0ce40048311063a1d043a183170c6e1ca412080011af2380c0ef8e4e82ef206c004833702ee0f4c3bc842307aa0c7c18e831105360ce44f2824300021d046fb8e151ca635e472a89c106f224b46d686451c4905de004817704ea0b564f283390dd6559a0bbc27513ca0cdc0bb83cf15c905de18e8317062210440048637053627943948c030e864b441e787d706ce09642a2817684eb0c4414d833913ca0cdc1e78bd50dee206c9ea41e984a60b5445e40c990060cb205bc2e3097d0196939831126e900ce54a8ece8013002440d835a801300244f2825704ea00cc14d8339066e01941e787410e860f2499d83f5061e032454e8a0080cb002412b80330536279443a87410e8607a43cd87430e82002413a814505360ce44f283370e5202dc1be839308ee01944d586cf0a8612121c9c3390e82206c004825705360fe21bec30f181627820f4ca11061e4c0c14c92d08013206c1ad827500660a6c19c89e5066e002474183cf0e761d04122837d03d100263738a97153209dc014804d06fe091471c8d0d0e761d0c71f80091c750dfe1e790d92a850df64f2833915760a6c19b82451896328c3a087431bee37bc18782931bc109d619b89e504ea20541be435b86720cdc5638a070a0e14641ad8ac323b22afa1bec80f06fe206c19c84bf075e2a1c283837d15050dfe40783370fae0a6c19c89e506fe007c40d8a8686ff18041208de904b22b2c54d8acd22c229d21becb9b2212142a1b3c29b13ca3a4439d87410e860c4418e84231d323a547348c0307aa096e60a8d0f125906e614d89e51d06096412d81b90e824cea0dcc29b0e52) (q (ReplayFast.packedGroup 6 0x25645cb838d13aa096a1acc4390f3e1ea405c82d300ea09a40ce89f5081242544048101059a1e9c1758073073a412c0f3824125c2052c09f8f5b139e17ec5a642d384d206740f5c07516ad04760d5842281731ea43cc87a70f3e10e4175807500e611c439e881d0fda1f8420081eb0cde0b4c1f483df01720ebc08e85ff07d20f9c13480732a3215b47b8882b12262edc6bb411d86424fb205cc2d307d20f9c3378401017215cc2dc849b08b618a408e8beb0739047603a8d2281730b4c1ef83e907ce01d45a482d307be0fa41f38fb30cde100403a87fd1ee2116c0af94cd04ea04741ce80b91a4235dc1c285ae85a719bc200807504a209a40ce87d5241610cc1e586350d7e1b841f182c707ea09d20f5c07308e2207420087e10fda040439e87a90f321e9c3cf843905d601d4128826903d617fc37083af10560b3c169819d0faa482c0d792550af61aa44a88469131a16b20d7c1af03563062169c07507ce0f7ca198d77299a2e8413a41eb80e611c440e84010fc21fb4080873d0f521e643d3879f08720bac134848503d60b4c1ac83670f6a3aac3968ea886b3040420082d307aa0f9c1f4835907660e6c1ce80b984ea053c05c439b80ea17bc1cd43b38e5a34a21acc07504a209a403983591cde3aa45fe8ea706e21acc6dd815d18320e6c3368d27017e0b2c44c8825106e0ecc0278429299a0cb21d9c135036a09448e78ea11de200dc45f8cc70d8239845c6831908ee360402b80868737229412691ce86b309a41b78ee904ea0b6c19c814f07350b4e1348b7907ce0b4c5ff836f19110b4e169872d18010b4e1b782dd186507ae21c879f0f4e1ea4238873d00e6207424284010fc21fb41758269059e07ac5f9835905ba0f9c60d41eb880207ac1f38d7704ea053c97b41eba41609a474287d5033a100403a825104ea0fd4187831307da0b4c3a581eb0ce649540ac925d18324cac013804707661df21fac25107f635dc0ad86b107ea3062242c4010fc21fb41348ddb07be0f841638d77059e09d40a78000858f09a43af84330faa01d41288073058e0d9c3da86e30c820fd435842d185a20f9c3c84479a8de533a238c809060e1e64039946f28962654107446f89862aaa08ec99708d209442a78193023a009a21cc43905f1117626b8c250ade11a4258445b8e4e17ec27485cc889b09a40fa844d15523cb47ae910c889b09a490b9460887301d44d1443396f20d62206c47906ce37d41b08b7901dd0e761348073047e02321accb6b186d0bfe2118b6f1d090bae3a186510d360bac20482cd05fe01cc25089cf08050bae34d869d0f521e9c1ce82eb0e86187403a840d04ea10cc691835902be0f22219c6510ca619343278743073a1e9c3cc87a90d3a1a6c20683070fda10e489085fb0fc201d413487d5033a5334358877d08660d9c07787b507523a7a219c307086609a221cc7430d3625d2219c74b059e3a141d9c2e1076627e2206c07308022074185872512e90f260f3815120950e7617587430ca2193c32686530c3a01d412880730f520e741e482cd05fe10343d3869b08b6135c201440d88120f96404842287931ea420d807507921874329864f073a3bc413483e107be1d7c17581b50ca219341f2843308020b3c6bb82dd12ee4bd429f8d7d1d0e103465f44338e861fda1fcc3f514a50f961e480750c3a194c327839d04d20f841ef875f07ca0bac3a1864d04a201cc1b38b7901de0d84320841d103a1e9c3f684010dc627f41fac14f08b90f2617587430ca2193c03985911ad6210440e42eb8ca2193c329861d00ea1ea4175839d032e0fe41e4439d84d201d46ed843285d709a41ce80750f520fd4328864f0c9a194c30e826900e60bac18382cd087206740cb956d1ad510e6166807507ce53a46bb8143139a0d62175c0750f520fd43a1864f0ca61874134807305d60f240cb819d087253a4200881d29c61d6221cc64f0ca61874134807508670d5c0ce43c987ea19441e482eb0e861944327861d00ea01cc200881d2566348c42d43f58c9e194c30e826900ea01cc11f87a9011a0fd4691847887f3473c18343f5873a09a21e4d1cf08110e7634e8852873739541b78df087271f5c57d420f841e2d021c1c31515650dfe5c38b4286fb2bd42848a1486cf0dbc1b289f886b70a7c1cb419988fe066219ccd3d05ba358a181c275055e0c1c16687c104d201d403983d10f5609140008971060639541b981971b590cde19a947b065d0b562e0947d0c565072142c285059a0c1c167c7c104d201d462e8c5b1d161f9c3f68f150e3e0da477783e702ba0fa46bb824d0d620aa695c84431fbd0a161e4814f1c6509d6004906484e70f3c138c2550022008c5ef425b9512577454041e38f1a01d4432881103c61e34a20841d00ea4f142518779048208fc1e78ff9055219340a7885483c7159c2ce9519047d02d62938b330a362c5a03cc9f7016a28140f78241024e289c50a81e3143a0fac20989f1209a01e2093c127145602d45028209206a28740f1c1e300c61e34513944b15f90826408806283c7203c03141279012018e05a8a05024e289c4fb8a2d00c6407c51587050313205451b4127945a27dc05a8a05102e2f9a05ac1e3097e206c25f8127144a06245168a2b016a08220c4c811097d049e25f82850fe612fc0c481e304e212dc5148a2b097e) (ReplayFast.packedGroup 6 0x9d416c817d1bb627b44d58e0082fb00b45dd40ff81421b8416680210fda1f9c03a807307c203fc18989ed04660cd42b385790f8503fe1f083e704d201d40ce83130466159c0d740a1859a008400087eb0fce006c0398241029e052405080ff02fa0b340398241029e03741f3814902a208fc1348075135226fc5d8849523f21c8414d83150b5a13cca0040ff83ce02840008073048205440a7823f00421fac3f3801b01fe06644df859d0f1215e41e4419984d201d4093836f06ce0dc438b815d0336013c24a881928ea077207fc0a1000201cc120814902a208fc010801b01fe01d44d489bf092a47e414d831509e625d207fc2cd07ce00040a4814f026a00843f3826903321df41b38b790f6a0c541878d8316aa03fc73141e7800201cc1208149029e08fc16680210fd61f843f687e7003609a403a82e7216616440be881504221e242b8878b1a460d9c1638b7b1d4a0c540f5417d84d2037414283e70efa0b846be8315056d028600080732bb1008601083d1004200040398ae88043000413a814f004208d42a84021902a1f9c000807318a608fc85987eb0fda09a403a88090422008442b851113222a94795882e804301cc5398a850eae2a1a000c2cd03ce54ec40a880902020ad40f3825902fa006c0008335137e37bc18a872b1be5000640a880902020ad41f3800103ce04d40be87eb0fce006c134807516a242544d485d3061e0cd418a8bd31b5602842a890f50042206413e872b0d0632d46418e0484fb39441b58e22814309a403a832b210a2064429827c80030b343f687e102fa096414f80010fd61f9c03a825100360fb41678def179a2f3c12686610e62028436642cf82fa0004065807515ca012419b42bf901204020f3c17d0fce09a40f382bf0002032c52989db16a10afe0f3825902fa1f843f6829f80ea000414f83e71ffa2f3c362876e83cf05f43f3801b03ce000413a829d055e174c189807500020a7c4d4826901de32ac15f8365196e381c72886131c990afe6848ca9026e35ba0f3c27504b205f43f087ed0fce09a40008bcd179e079c20682a3059a0f8469b41e780ea079a15ac00102f90a7e1f382f084b31f9c3f5817d05c2096414f8257057e0b3214fc2dd053e0ad40658a5306890ad616e825704d20c0c3af4259859a05f416e826904b2095c3f587e72a760a7c70a83e11c8e0cd440485ae853f0b341f38e1484370ae413a419984d21fac3f38c45059a0b3c5bd83671d5105f60be87eb0fc21fb43f3826900ea39545f18be11be20dcc1b48dad1c4a250c6278f29114a066437482cd0a824f2a0ccc075114a293c7f0417d8fd61f843f687e7003601d44d4821b050e393c5f18be11c9605f41698e33056a0a7c6598e03033201241758135235e12cc61042eb80b211fc0188a410111066665981991a250b4e72a8075135209a41b883651b5a3894026815d14a1086e3f5801b05a2086c72742d1826a09d210dc075072e01d45728a03137e26a43f587e704d20bf410d82d126b61fac701830f137e1fac13487e700ea26a41688ae505fa1fb418287cf00e60bac16980eb02f61ffa175c9bf0fd62742169ce551f7a3892168cf271bba0dac77e421b99e232841b58cd883d71cc43978ea683cf0f9c362830882c328fc0098a5e82bf057c0fa853c82bf0bdc53941278e320ce416d82e11dd104763a182bb20c903be0938268811b023460c40b982b64ae2050d58f03d102362cd858d032d006e3a187a90f4e1e7c21c8075017203bc050811d0fd61fb43f0880903d610041f3815f03560ebc0d783bb011a0b3c6bb814f0035057e0f583e907ce10040af807302c2079c15e95d903c1079e2b9839b038a313a0b0c07510de0e7208ec11d0171028605c80a1023b0c1c19740a181de02e43d487990f4e1e7c21c82eb00ea1fac3f687e1023a1004050906104350286200807520c210041c685ff0af61a9c34a807504a20b4490781e712e611d405082d302c207fc01342d380e630bc20142d1816202361348073048a023208ec6a70d2a01cc16683df023a3cc452582d1057a079ca7142d1859a0f7c52585ff07ce01d4128815d10de0c848f095210256180a08ec21b023a17ec4ba421b80e60e74571904a823b0b341f483e700e60e6c19a866c81df02e435386950f521e9c3cf843905d601d41288269033a1f5421980ef0fd61fb43f088090caa04043ed832f059a047437083ed07c60b1c6bb83f505b1047603a825100e617344a884ab169903be34a807308120c1c40e82d125662d84206826881731ea43d3879f087209a403a80b908121fb440482d3043615cc0ac81af183204741aa82ff16de0d9c07783611d3d086e21c879f0f5202e41c682d308120b343cc87a705d609a403a80730766086c2198359070a04fc3548f6728de090210dc3b308721e7c3d480b9071a0b4c20487e10fda0b3418082eb00ea086ca37826900e609045f28bcf06de2f5a10dd3650c4a1aa431487a90f321e9c09f821b172e3bc497488a508b90ece21c879f0f5202e41c682d305d61e9c3cc84091012040403a80730bfe0d641c286a91c4225640e0438d84d201d45a7438584d201d4312925526ca1f521acc86f032e003c29791cf04362ed2169c2eb08721e7c3d387990f5202e4204880902020b34134807500e606744fa82d306b217fc1d792550d52))))) (q (q (q (ReplayFast.packedGroup 6 0x138c86d42f18c921e94792424980023a5c124830c852f23046ec42498002094c6ca8d59017a1c1401d813909c6092467582f11e3e3c841f98f1b008a0bdc784829723063b0c15282f9970a282a17bc04500760ae45c2800914750bc60008d951ab204e405e830f1d86460c173c28905dd09260008d951ab204e405e800105ce0a2c12442e7800236548c18249861e3b0a0bac47d097a4baca46403b800205d400082f11b2a0bdc01d830d061e3b0c18a8f231d2e356405e81350516460a01dc00100760bdc6ac946f066a1b9c78d84d7097a2b0201dc001007605d61738cea8077000414382f11b2a0bdc6ac80bd00ae00ac01d8f1f0ca605d476f82e9061e0c5437389a304ee3b0c7918f1b001a0134124828f0cd610946ec8f090f260de47928ef70c8e055c3a3916310521aac45690ad05ad05d6000803b1e3e0a1c161865305ee51bc13b804d0f3e05d201dc00100e20a1c1788d950d020a4c5fc8ec3061e3b7ca3780010dce1e4c4e08f1b1e4a376429a803b02ae3bdc1bc835a85ef00043d14021883a040200dc00106be006c0108dd885e70eb478b42f180023ec2177c7a91e110bae0008e3c85cf054471e42d9800241142028c6d0bbe2c3c5a38b29166607d43db920d129a497a07dc00101f6559c202906e85ab0004127825313dd01e6404807914550b4e2b785fb2a9a13da167c00126510b360a1814d00dd0b2614e8274858f000471d42b78002152a15ac3cf0f110a7e2408a1e8537000430441dd968628ac28c8b1e83730f4413a41b3879a09d20bac00900020c3415982750dfe268c0ba81b310121ea414d81dc836700040ba830d0ca6268c0d987a903b906ce000830d049e128c40e417580020c3415982750dce135c2ca885b0ca609dc00589a3028a1bfc3d4881703ba00cc5e48bc3208a0a7c0ba823b00020c3437393ab271a35647928ec3036e06e41478a4882eb003c005802d02ea3de40d9925518510a7e000860527524a9214dc001103a3d1c1c58783047e0714aa141dd80120772148c0010f05077600082b3136e0e84329829103ba1cd2148c2b3136e0bbc32982770dce1bfc127829b08ee0d7c0068c070d1a1d140008bbd05210a6e007800b04ea0e04592829b102e2cec36b829f184a47e419e823e853f05d49aa8a5c853711dc1af8aed0d1a1d14148c0011bb23c944138f1a83a7074c1224285894e134a0e1d4b90385037606e8cc5050a332c65f428585323a2213ec5150a262d02134c5ed0f820944834804f2926259a041c03f018e020a12cc14d04e9090e5a08013151108ce11f80ab048908868b08aca83db189430e88cd077907ae1c98a191435079e98c823c83af03846ac41cd8d760cea0e2c0090002075c0e281cb039a15e42bb85730ada159ca378335299a079c24986e703d5079e0eb856d0ae615e42b38335299a07140e581cd03ce07ae41683a70c162ada0f3c1d7047615dc0a48335273a13cc42141d7839a075a0eec61d0c4a1aa20ecc1af16dd0746546841914e506be5ae8013168a1054586419d94c62abc5a1862716950446523810f95362b343138ac6800f043c003811083330da477b41279eae48c43bd8fde81ff0e941284075a3de41cc7c840738b9616fc2e285b707de0412034c7c70d85006e1b98e9680030004034855101fe0cba000c0ff065e03fc17c819900d2000400d8073001251bc40e82430f1a01d4a20831b0fc62a6c5638a7516ca291a07fc001060d03be9bc87b9162103766628297052101d6000840880d3000403a8251003609a403980dd081203bc2ff81ab11fa0ebc00990a9228e107c51394af024e1674108830b0f1a14545938069167205ec98d875d0b022c6c0e08959206616c491982d503a22f2a034c78d0a5230c4ad080ff08d601a43b4894a824f03bc03a80dd101e0eba07fc805270903be00080dd0602102403a8251003601cc0ce80ef035e207400f859d024e27742fd81dd01fe144c29481d9154907762fd859d00ea007c0778307060210241288269242e144cad48529067e2cb40ecc5e92b423eb40ec8f2b0e26172c46e890326c1049e03a8507003d03fe03a801f04d22abc07f8126835f06740398001081201d4407878d0422512c0e0419d80020cc20ccc0010812106c1838073001211e417941278a322a8a07fcaa904421d744aa88eb0a6e141c2188f7b154d0376000830728de03744078075042201cc2d58a8681bb01cc00080a180122072000c26900ea01cc00084010142205440483af151a04045438a7d01ba175c0f6891d0a3a12fa06ec40100ea0ebc45b40a180021004134815f101202840938a7c81430374404800108021f9c13480ff02ca05ec85980a0824f175c54640ff80ea007c1d7826916de3fec6e68aa081bb0374000840100ea202445b40dd8002100403980dd161a29540098b651541037613480dd0e6e20241ba40dd80e60584521840b14bd028603a8073150a2c2c59c83af089900860e98fe08003008400087eb0fc21fb43f3801b00ea028407f819901ba049c11a82c8824f006c3f387eb0002008405080ff0fda1f840cc81270ba61b841668073048a09d4363841b035601d41fd93db23e1049e06e86e1059a09a403a8073024e0dbc1b3837107be1c5c0ae92b1033a052411a82330ace21ba0cec2751c0227b20ccc5ff059a09a403a8073029e) (q (ReplayFast.packedGroup 6 0x205c4048241020205b450a851d15f1056600080550032205c06e815901ae52444164159800209443d08159297505b6000825124f24a143d0815983da0d5a02ac3b500a9049e0008e2a823300045ed405580021f0435a8019068e0c3407b85ed00aa14bc10190cd024e1e8408c412780020d1c1868559102e4bfa08cd27906fa0e4a02ac0010d6a1d4c00c8347061a03dc02a8119024e08f43d0927914f6293450a8a9f20762bda093c00102321ad41a3830d04a225ac00c8b5f26ea049c3d09244824f1ad407c834722162e5208cc01921290206398800280ab00041008118803300041a3830d00aa0064000825112d603e40cd877302da0ef200cc8170eea00041de86b50f7a05fc0008347077a1ef43df815900aa0c3407c80f7048a06540938449087a00644b591cb02de0f3404040198bfe00640d88473129105660008347061a03dc40b824102b20ef435a87bb01a105fe1e787f882db1efc2de819b1fbe164421681ad08e623320acc001068e0c3402a80f90eea1dcc0cd415584a20f3c0b7412781f2049c0ca4055902e202402a40dd94f6004c57c40818002020465640558002056c0ae9375068e0c3407b832f00aa0904068c00108460f0202ac00102ba19540ac815b0a5e008c00b85ff0092235c96681d3048a07540c283af14f616a43b8867b24aa037453a4049a1f20c7493f40438c7e0a347ed403ba5c255542294039800249aa00dc0011a5e0b7c75740038076000c10480011c7a000c01d84bf00760902001c00100063c8c01c8001003604e46ac40398642365200dc001003633ac0018f23064204ec6ca4035855e055200dc00105d600d4761804300020bec74b803f00063c8c18a8edf007631bc6388321063e365478b80390f423c9400d8611051a073c78f401b80023a5c00d81988073000401c40438002000c79180351d8600ec18f821b01a100e61d68f08806b0004001831b1e45000e0018043006a00ec164400380023b0c021803b04ea0004024805519d600e401a82b31e3e3cbc240816d1b2a467c8c1860d00060ff20b6c00100aa33ac01a82b31e3e1204024816d190635620b6c001008600d4024805519d60acc7978f1f09ba3c6c028853e8093000402a8ceb008600d409e813b1ab23654024853e80bf06dc0424055808600d401d816c8087000401a803b02fe35640218055027a33ac71e805f048e0c747848f17063212a202ac001006a0154675803900760ac450340558002072c7618001006a0ba402a8ede83970c64021c00102fe356401c80350e0a00ec6ca80bd09c604e45b38ec3008633ac02b94b104b9010e127804305420be20bfc2fb006905b6158827481a30bcc7844055800200e401a82fb1f3602fc6ac4039800200e46ca8035050e05fc0688d5902720004143803b04ea00e46ca803505d23b7c12480010072365401a8287007605fc175804318de31c402a805b015e05b4761417f800200d40e5817f04bb0ba476f417f800200d414380391b2a05fc0e58ceb1ab204dc02b824989c652c20e5c287007609d2041c99b04ed00e6000803919d6020c18c8ec3051e0bba041c001007233ac78f8293010505fe01d815584ea0bea01cc287006a00e4068c25905f500e618c80011ab200d4143803b04ea0ba476f80bf00864d5c02f80b308ee31bc6388b9d1132232c0bf8c091e3e123478d8037097a10dc3238e3d1e4a072c3cb40358002092474b870500760a94675805f006a0554a7b82b901a2086c6ec8f1f1e4200e431f866522d6222447f868908ee11ec05980451e3505fe000913282ab000474b80d11e3e0a3404140d1800200ec6378c7106260c3401f81ce806b00041248e971e1200d4144808386323b0a01ac0011e1200d40008261049100d60008e97006a376401c846304920a946758f0901a21c1401d830d007e020c0aa825d1e3e3c8431f8665295a0e4c4428889074e216447f868908ee11ec8e28f1b036a196c22a853102fd097601d825f057a21fc13a825c806b000412482a519d6017c74b803b008200d478f829710fe0af40598275091a44a214bc001006a3c7c1528ceb04923c2412f826186463b0c1d6832484bf00047c78fa7049200ec76f8319057a3b0c13a94a8806b000412482a519d63c240688e970c7e19943978bfb00023a5c12f8263006a26ac6ac40d18002017c74b835f204e0db41288dd9008205740688083061909760008f091d2e09848b5825d1e363c7c91b836d091a0a5a152c00104923a5c15282e706320ab47618f0900020eb43d642e780021c1478f8f210c7e4592156c001054a092474b83191d860ab41898ede855b0004145896f10fe0bc497842a584920a9418980011d2e092418c8ec3051600bc01d8edf061a031c04282ad023a3c22042cb7d112220e4359805901160214281851b0e1d0a960008e97005e0924382803b1e3e3c8431f866505321204344891f110252b413a8313061a202c0638ec305463c241b682a4855b000401d81b7054b294c6ec424980020bf46758249054a0bb476f8d95112e227c4618c151e3e22644128e97055a00046ca8ec305ce2e9a152c0010e0a0bf46758249007e365401d8259050e0a9415e8f211d86467c3598f731dbd0bf600082491b2a00ec17e956700023654382803b282a04ec2718a2285fb00041768edf0186225c44e884d05ef) (ReplayFast.packedGroup 6 0xfc207bc0011b1103d60008eae81e3000476e40d5800234d2068c0011dc502360008ece80a7000466940258002326a011c0011b1900760008d468033000466e40178daa000a007c00b0eea034437886e5001200642f687df102e009400b801d0046003c297839f01ea24f449787ab079e02341a880550c6a11ac4ad40258012205c005877501a21bc43728145003203c40b680d502de0e9c4978195004a41a407b80550b3a062c02981c5184e15ec9ff884280a7002c3ba83a7031616740b7801902da202406887df028a17b4aaf8027040a014a07bc001003203c40048809032a0094834811f01fe002c0b68817028a17b461388430b921c547b88acf09c6037e08e8a82804b0004068800b0eea03540b7801901e200244048101102e1f7c05b906501ee037c12281d9004a354c073831f044a4e5c0e0419581a2002c3ba80d502de0e9c00c80f102da00244048101102e1f7c0a28fc1009e065405b80f70382039c112875a832b002c3ba80d5074e013c00c80f102da051406887df1f8213140b788090bda06549438967004e07fc0294195803203c4068800b0eea03541d3804f0dca1bc40b7892f0012202440b88430b32514c3d781950d2623dc45a805281ab000400c80f102da00244048101102e03443ef86e5001605143d483cd079e06cc76c819903360234849872f159e0c7c39386791aa61c54a9a81d91f82024c49b408d8002002c004880902020f341e780190f523b640cc81b3102e035400080091012205c06886f10016006422a804f008a210ca0b8123011a0c7c0a988a71aa608fc3a481ae833700040058009101204041e683cf01e200643d48ed9033206cc3d5881701a21f7c3ba86f10dca5554a2995b306f610a49058635011a210a0ccc77504e2264ca298683135903c6005877501a2133c8e780f104e605ba078c0d1099e473c004881700161dd437886e5003224bc0cc80f1056a4ee41d381b31262040c42140f18032002c06884cf239e1f7c3ba81450bda1ea43d383a727720fe437886e501e227a413c871a83331b94378892f099e473c3ef8775028a17b40cc87a90d260e9c45393b9008e14b479488ee8333166415a87af092a12441e6803f038603c47eb40f5828a14bc07a8a3282ab2c6c0098a7e80ab08fc02a411d80262cc207fc00117e103d60a2815b09ca0e9205bc001016d037e000820108360fda068c01901a200042f6800b0eea1fc43de8f4700321dd40d987f881a30004068408d894a494a029c00116de108c6a9400b8002002c404801900a60404376928917a902060008a1080a7205c0008053061a1f7c3f2801902da1ca400580ff010220b44f3815d011a09a48348c2f0b52013c312947f03360e5419a845e811b000400c80ff0016014c18687e5105a279c0ae816d0e52202409a85ed108611dc4458599011a066c0da80a9005254dc027854f294a219c7b3856f2ac605245678bf109c6015c0438833108e043406180bd1a69020600080530e5200643d48ed90e5e000400c8acf061a1f7c04080df063e49c206fc00100322b3c3d4830d0fbe1b940b6800b101209442f686250e4e0cd418f831b094a259ca2883d31aa6026c50885ae8103000400c8809063e07646a94053800203fc00c805301021f043de87dd0b52000c3d4873125a10206000805300321ca440485ed21be020496840538e521f9426487df0de2002c07f82510032053402985fb250e4b4c498856902aa28ca029c72904a2014c4218001099e1f9424a87a90761014e26780f101ea1ca442187150b32124c4538fd706a61952005c0190362066400584cf0dda205c08e821b092a037a005c1b10032002c0dc824501ed002e00581b10032047410d81990fbe1f9437886e50dda03fc40482510bda18047fa885700a6000476c81010e5e2b3c18f83211aa6064c8d284552b8e17241fb8953265240745514193a85a164c5ac872680a7000440480190332002c0d8811d1db2086c3768053088204043978acf064252940e5829e801700040d88019023a3b640b6821b03321bb43ef87e5101204043978acf063e0c846a9800b0326056c79a83f703963242005c1010bda002c0278c27092a16ec2e484a5156a3dc40e0867723e607240cb41938372064a0d8c00103321f9407f882d13ce05740d884cf055106c60d8880903321bb408088170382565c12080f683970004a52813b17e106c6000819901fe1f941d84199800203fc00c85ed03324b4408e81b10fe23d1c3de85a88363000400c81990f3e4b420ccc00910120204080416d80023aca07fc0ff02da066457c40ff8362050c07f41b1800200644f7814901fd06661c9851d0a2e285ca1681ea82db2024300897882b33ca44bb4155800213940ad94ba81ff0e4c1e385170a0a500c57840f780aa0062068d2890619015600089ee80332024000815900aa00641a3830d01f205b407f80f7129e034207bc001003205b41a3815900aa0c3407b8155102e09020bfca75203e2b3207fc25501fd055640b8001077a1ef41a3912f01ee09140aa893f22d2457c1e7835682db1dd40008347061a03dc0ac80550032205c3d0949101ae2bbc06e824114d90566000816d02b2015400c8347061a03dc40b80010eea0e9c1d283bd079e1ef4122804906b905b602a83e482b30004004805500320d1c186815901ee))) (q (ReplayFast.packedGroup 6 0x4f8a0c4ca89168202d42c2810103122ab4a3289051efa2a240f7810123ce453c587841106150e1611b939082df0d3c0b74265935209940a28fc086e715947f243638b32544a132c52904ca3e421a5c1eb056a0dcc14b421d86be0f4c10e4327951a004c5a242d9815202d2110c2cf041b125405a40ad815a02d20f1c683058d0646408880f03135664421417f802629f20aac335021d0446193838a81f70cbc08740b58222205c05a881b022102d607d815515462c7c088817f143e2044590818914ae064458283e10b8e514405a4191822229fc0fa902512ba410480793c922262c620c4c11110222c840c48155154629fc58f90791df22c140b28988831304443008811175105fe58e815515462c7c0888bc9160a04444088c6702fe2c8207dcb1f14fe055455181111022086459087b30312206c58e80fb2812295c4a690792082409458240fb943e2c7c58e80fb2a5a05940b99555163106260888811164205545518b1f14fe2f2498f881b18ce2c1416c817fa36a2c520aacb1f02222044590916114fd04464d68155022205fa0aac155154629fc4078b2122c2205458f417f82fe2c8452b815515462c6c2c393f882ff202452b817f163e29fc0aa8aa303124584590418994fe2c6c0aa8aa3220a1044407830b0e4a210a0bfcb1f02aa2a8c52b8b1b07d62c12088c17f1efa055453f8aa3224e0444590417f920a21a458e8b1b02aa29fc55185d51e5a14740f78b19143e210c9f28529069617a4ad0817f163e431484a417f95e229fc8b0903516422c14116896682231e340aa8aa323ce2c14a258842821f044440481110f1a0884563810f140e05fca258507158505fe1108acb06c6452a087cacb132608845638a7506c62a6c0878a47022207bc0bf8ac50afe406c55b914b030f0f3c2ce87c7083a100c0f181910316557c1c2417f932608845638a7506c62a6c0878a470222203c564817f120e403c0f7818715824e94a3741879596264c1108ac714ea0d8c54d810f148e04444078ac902fe241c807859d03de17548d08abf0b0a08341628165157a1ddca14417f9e5a144428e8517158a2b0450391a1157d04460888acd021e291c53a822106c62a6c0f78ac7132605fc2d7916125e61c148268acb0b0a2b1440a91cf212a2afc5648445087a061c08b898c822308841b18a9b14ea2b340bf91610e0a0624565410f94ea08845639091120e40c41b181111582105408788090f1a2b2ca25880f157a49a45644111836a08841b1841f1012044220fc415083e08845638a7506c62a6ca8b8107094a46b440e441f882a08841b18a9b14ea2b1c9019516882b08845638ac30a0a002456442219036205c20a87f30852164c53a86011596042c55b8ac90f66107c1108ac309f62b044bf8ac50e1626644ae895f0d1e420c0d185250b06417c20b90fd23b90886214841f036a088421690730c5e3d4a216c439159110a61108abf140e146c216441f885a291c2198415087241cc11b8a9b0fe6107c8398237153610543f9842926f910e61108a070a2a2b02219c221140e146c55f442d90362b22214c70502fd107e561870b02fd088640b841514ea2b2c11085e5083e486a110cac110362b2427d8ac3263e088454d441f8472458454d422194ea088420ac8111599103647e8a8a881316dc100810488071e3430b44019502004c59343fd8646021418443fb8c3653420f6cef31f81000600081ec83af00040eb41df8002077a1fcc001271900ce000803287ef000456743f580022a3a1f9c0010df90196000806487e3000476043ef80023b621f6c00116d90fa6000930287cf0004973411b8002046a1f2c00118690f8e00094a487c3000450643df8002127a1ebc00128ad0f4600083d6879b00044d243bd80020ef21e5c00110a90f260008894878f000430543c180022b7a05dc00101750eee0008d52876b000496d43b38002513a1d8c0010f390e9600094d681d30004074439d800249c21cdc00127dd0e5e00093aa843b000410e43958002437a1c6c0010e690e2e0009532870b000447d4381800252ea1bec0011e410dee000882c86f300047a34375800241621b8c00127890dbe00092c881af000406b43698002300a1b3c00117010d960008c0e86bb0004982435b8002431a1acc0011a5d0d560008e5c86a700045fb435180022e4a1a2c00118190cfe0008d56867b00046ae433980023b1a19bc0011aa90cc60008d908657000478243258002339a191c0011db50c360008e388613000475f430780021fc2182c0011e390c0e0008cec860300046ad42ff8002365a17ec0011e150be60008e3e85e7000476242f1800236e2177c00117e90bae0008e9885d3000473442e78002347a164c0011d250af60008e908573000418642b5800237a2156c00119810aa60008e82854b000467f42a18002370a14fc0011ba90a5e0008da48527000461c428d80023502144c001183d09e60008d6684e7000464f427180023352134c00117b109860008b7484bf00045ee425d80022dda12ac00107ed09260008ce4848f0004674421b800233ba102c0011e19080e0008e9a83d7000472041d98002324a0eac0011a19074e0008d84839f000475b41c9800233320e1c0011b7d06e60008cac836700046cc41b18002364a0cdc0011afd06660008d8e832b000467a416f8002) (q (ReplayFast.packedGroup 6 0xd404c806300ce000c18780a5862a0c4c03a81d90606072403dd1bd004901d609d813d032900d601a80990096019c7b9806307d204ec37d8368806b03442668009009602640338c11006a26a421980751f2a029460286071fca05f412788110f5e231435e837d00f5029603a80d10cbe26a4608824f0012019c052943b0eea1dac7f2881d118a22e482a8ab30622515203ac9a900123e4403a877b014901d67c880b501a2012c26684330cbe1d3404c800900c601d43038f73147a14fc064851b0201032640080c881a3559c04cc009013102960338051014902660378098816f0c5404740518dce014432f82af05663ad418387bf06c621e2052c6e7055e0acca1d91d28133033c010806700060f2c396808f86020b84175406f866a0e4a033c09900ce01bc027909480df002404780210cae02dc7d780670a5202643f482d300de03440358f9f000a1d8441887d30b1a1f94835815b022e205c06a80a510dd03562c68529214e01540ff82011fae256c3cd87f881a3023c067c3350dcd02de04c808f00de019c32b844b04ce003a04cc08f00de019c00482d30cae1014579833b087a112c05b8335013102de1f1830304ee0acc1e48188813302d437383fb09020fba047c0670012023c2028063016e026408040b785a6018c004808f080a0ecc033843d03222baa047c80900c601bc03382d3011e0ec405b89a9039502de85388170489026621e851b0169023e00487e900de019c169808f102e429c03182450765023e18e85290cae26a4005806b07763ebc7cf8817016e08040d7406f80ce002432b81cd177210f405a806f00c6146c15f406f861e0cd4373808e80cf0024169865700ce02d47c88455089e0034014804f0996131403786bb061e0c5416b81e90202146c0318335011f043c040835b021d01be05a800f07c6120456a89c515e60fbca9883fb07ee54741f9828700be021403781b707ea0a92042c0f505b60d62037c08501aa0a8409e82130c921e7c068405f85e20ba402f835480d70d4414482db06a5019e00482d30cae10e4265842900ce0994035810f00de0c3c1b282ef1f8101be1328449001e3212035c3350996195c0048429098a1584169806304ea0ecc97d84491f82094c35d844480cf10e422084c509960024169865700ce01ac031827507660a1c037832106260c6411183f707c608f409e81b501aa0b9c1ac802f010901be03183b304ea10a403781cd039501be2df85c5001e094c08288dd0502079a035c0670b7e171432b80090872132c21482d300de054c035800f04a604142048937061e11b4995813280d70b4c32b80090872132c033806f02a63d4c01084290882131444781cd15e603fc1fb84e30e5e0fbc24184890d4e0b4c1f185bf0b8a043c3cc87a918fa089c1f983c7154e0a5418b932f00d60af446e945c80df10a41898149001e3de4579881d063a2aca033c657001210e4265842908820b4c13b827b05663e54037826b039a4df40478335019e16fc2e282d30cae018c1d9822306c6019a047c26b05663e54157829d066a018c1d8832d044a08f47c691f90dea3fca037c2b31f2a0abc14e824f0fca30f40c98373114e1d449208bd100de009c06781ff066a16fc2e280630762023c120880d084501be00a8099040e04ac03741938dca064c22680988327009c06781ff066a018c1d88241101a064a226c32100dd10a62e185bd08511126132816d1f8111162b4852d0d2e126221cc0090cae00142028faf0d72475421c8817069d10e64bd880d02010b4e32b84cf0c66115c21c82d30e7e3f52169c58d080a27ac41887610fd223344b48a45072617e4169443988ae14a431984cf0096195c2b7846b001210143b087e9119a28221a7c98d0ab5081e3f288a707420d3c10344338b760514311416182c2290a096c8cd086501a6034812d103910ce2f68306885b205c822442b93d61aa2214c5cb17d9107e2f6812d060d105609a956687a72acc40e40f786462ae407b4393826a0e4c00482308727053c0a681b9021e0ad4001872d05f20c5415b946e856b426415a8299052a0b1c3d48126871706ac10442ef85de0984145834486b71ea41e34209a1f225f203ac70300e901e623480b480c7082403c806284d3164c05a41a79602069c5934231804228a20e2c80f004304044048020830f2044080402182022044010824315590086118802114c2274c0808187151204044088b4100422984118818916522d1c2ee8b0f038a2cec2928f2d0afe241448394112302403c25c924a838b04043c68ce12b1a1dec0e24231804208445304021968e040454481ef00420e4c40882311681008620a8b3b03122a241e9802103de06d42fb821516522d1c2ee810110221dec1ad8b41047e000c949826903d61f441c5402180420f4a1adc58f0ef61e348e893bd0cae19341ad95a510b5105654481ef0202204490e8b4087a72a245a381891652040458788110f6e07bc0da85f7042a17745a0823f0ba2161ca0882690717241448388f3201e4e1a0c4c101102212cc4e9810116822a241218aad03de0e2c0c487ff243a485c5308187072506261c58189020217f44e9842a87172c3c5448243155a06245a084b313a60e2c8d08ae10ffd0e2e5448243155a07bc5a08a610b0e1cdc90e91ed0726555c59d4189968202d408081890e4a) (ReplayFast.packedGroup 6 0x447c01c4007800a00d415682c905d6001c0018b031572231c0cd8fa702860c6413a8039050e2df2003c03505920ab4002822100620ba423e80070336050c063831904ea0a1c15d82a914a6017a003c057018604ec17b80631096053c41b8089050e0ad2002c035000a001c64a80090056007401680230592066c02182210c9a019c1fb84bd08fa02f402b813709c60bdc4258849109e232c41b883f11c610dc21a808701da14843238cce808700ac35d801d000a00b40038023033602f401a82c90012325411089c908fa12f418a82eb0fca0bdc101884b0c8e284a011c04d0046043a019c32b05fa447c0e74023866a00cc021802d003a00140318137061e0c440e98023075a0662019c043005a0074002803500b6018c13a8033026e039415d82a303a630840d8405b82aa01360218007061e0f1c3d480808087007416d8007000a05b4035804305320a5414583b5011a0aac0424043803a0014016800701fe0b6c01a83230c9632540ba402d800e0c4c19083f7063200740028035192a088409e804305920d5423e835b00b200b2021c2db010a0c8c25e911e803b01340ca8319009a065401a8337000e0b9c00283590516007419f847f06420c040218b7c803b001400382e706b20a2c02c804d032a00d419b864b192a0c84180866b04fe223444888811072098c03482750576007467c805a80d304d423e808880cf26c40078af280b70db41b0833d054a0e241464053919e2344443883b04c60f0c045404d800a04ec0264043912623fc021404d80c6001400382e7006a088419a810f052a1ea400e402b800a00d40038c9500060ae4015847d00a60c4c03a804c80a7000c15c8053027a2c0c46588e108fa12ec6ba80b680a70c4c1f3404d87ce015c17382b900060c3c18a8359011e0a2c016c67d16f900ae19b82e10591006e01a802a800f00d400d800700571cfc1104007800e00d40158221005a1ea41eb402d8566043a015c07b0f3e00d400d802d00f6013423b89a306be0acc5f48275005612cc20287cf00a612f40a4830c8057006c32c802d00f60acc13b8035009a268c2aa847706be2fa413a802b080a2c943e7805302920e92029c33104f21d940d9402b806a006c03d89a30cb2093c0158a79018a1ea440e846509460e32015c005000e006c03d82b3006a01344338be91346550c349810f06be00ac12787cf0f52202440b88a700a608cc3a2830d074a24e2026c2b304ea19647b583fb08561a8ca0b8037902e210a016c03504420acc087801b134605141598be9000a04dc0318037020e1964003802d006a054c0268a9312821014215832d0fd2205c61287a91f3e47e45b1405386720a3c102404d8036001409b8063020e054c01b800700a60acc5f486c904ae00d402682f3051e1ea417e40539346051400d8659056609dc016803515e64e7433787e920d22024a9b8f70809b12cc09b8063017a015c083802b0e0a0bdc271832d282e212c424884f0822232c41f88c301da26f44dc882303e201343358053154e453c43b887d1146258c1728615204a1c42029c2390239013618481c308fa05ac21a4037803619643648257006a0b0c17a8bb905ca41a445088a3126a0c5419a8277001a00844e181e901560884340873309c62a9c85a8b36803700d400d82208067018c09b83130661006e3a18003006a016c00d82b306260c443298277001a0c5413a803500d22acc1ca85b30042000c26b85ad09e2263200dc003000e001401a801b00b2014c01880370ca60acc13a8277026a01341cb8b0308fa234441d8087036e1ea4019405b89ae10b201bc0350006014c003801b000a184c01b4053866e0b7c191403781e20b7c19f4007853a00d411086530105001601a81d900ce0fe41f18053049e196405f8099026a00140e4829d17d21bdc139831b06061acc0048317063209240128037070e086c02d884b113224b41ea8221171a138c4808f7528ba001a02dc273006a0c9446584bd1f8d00de124805304e20f44165889b1156151c1d4821b2ae60062002c09900ce014c1fc83e303b2032413880d5000a09cc472839101a1001610d8747006a0c943238659084a00dc0ab836b00b614d425980eb0302001442e83030d66246a06ac0c904e2019c1f183f92ae603461d580188193019c1f1803501920e1c4d182208193019c1f183f917a209cc04c8053006a0c940ec84bd00b700d4192821b0a6a04d405f8659006e3f1c46388d1108e211407681b902920884012873f0566268c02d810d004209dc28084e3016a0c0c2aa8af3102e1ffa04cc06707c609d414e82af0392006404c80a5804a0c74052409980ce0f8c13a82b3048e0a740e48667006a0c9431e82af00320a1c0ec806301ca014c05f824b07f2109401b8f7f00b62234410809906060c7c052c3ad049102664648f99049600d419284250d6624b447c83d5069209c45e884e104e63f1c10d406783b20c4c01280670272018a033c0670626009403d873f0d762724130825d0fd20c541818311049225043268035282e520c0a9810509c607a459b8419154e08e406f407b806a0882033c1d900060c3c0e48315062601ec181403580ce000c04c806304ea00d406481d907f20b84156829d0149032601a809900ce0324001827505720a7400d82b300c601d409e8321067e0c041be955c8193)))) (q (q (ReplayFast.packedGroup 6 0x3c4e740c5801e1a8a061c00f079902fe0078af2817b025c66140b7801e267205ac723287902ce00786b48157003c2ac40a9801e1012053c00f07790296007888e8147003c56a409f801e29e204cc00f0199025e00783468127003c1ec408f88ee02ca046c47708a9022e24c80b48113124405a4087892602d2042c43d0169020e22080b48103027c05a407f887e02d203dc447016901d634980b480e7121c05a406f8d3602d2036c093016901ae04b80b480d3028c05a40678b1a02d2032c46d0169016e23580b480b3003c2cf4057801e0f7a010c0570042002408040218c021074407802106161c94107405780ae016c02c800f0bd6473c84a8773009e1ad41bc87d30a222cb480f806d0732263202cc05700b6016202fd07f15fd016e2c7841d0f1a0dc4a258777131a152483695a30169015e02b80590c02003c3b986b508dd01663948c5e80af1804394878d289620ba029c51d0a2e018c13680b480a31004552403d814e018a01cd46f00c500de10881fb02022d0411881350f1a0854120958d167600d45708b0e806b141ca258b328067218ca4840319f160012007c03d016a003c03185190a3600c440d880d01e500c601e80b5001e018c28d851900122d02007c00f001200f401088170069003e004803100a6003c18a803700660e6c1f28188806f00c4275800f083e00f401c80370cba135c1428b950d3e24641c38064801f014c018803d016a003c02b82b100b2053c233803d006e014202cc00f016a00e41678fbf006e0c1a02bc00f0dce21c41104053806213ac029800f056630441c740538f3e107a018c6f1001200e421487e5006100de7c8877f135100c60188005001200f40a680370bf607b483440318b92002401e8031001e0c548c880368063014c2e486f1001200f401c8057029e00c4928874d187a13f408182cd2112210a02bc5c9019e309a029c5c90b7e171401c8f2901a6309c067800e807b014c19a803d00b2015c23587150d261e3c373800f062a4c3a02cc03d28a6014c23b80390a5a1d143de86550ece0c1c002809f02a202a48688f8b00720c1c007807306960a5c12f81eb104e3f041864057807a014c02b8039114e00cc2994057849e094c0074053807a0024a168809102e0704080404d954e106459b404392f614142ab403d902e010c01e40478a120632021c0430072011c7bc40438072010c023c1510009010e0048021069e010c8d48f750b920c5418f822f008e053405480551f160a42023d1a90b92171c2e084690bf6054c1268c24808700240108123069d00e62d985ed0bce00e40048021069e4c8c01a40398bd617b401c91ef0bce018c02180b504ea0ac41598494808714642878b2680731fa42f385ed007200f600481a68073179c2f685b3001200841a7803523aa46a40a183ca806b02d49f2850d164d00ce0a6800480630abc84c402f8062018c545802f081a2abc0f78b4300662d2c4ec8039166a067417192f3209a161459e84f9006a02d201cca8b0062018c0178033169610345578123007202d42178f7480732a2c017803316962d0c2068b69155d00c60178b43026a0dfc28381dd0a262cd48ec8b2a805f00cc40d8b47005e00f401c804706423d242d98705151600cc5a59499006100f640d803d1656010c5a34047807200f4595881b168e3d3409180438a2a018a01ec039007a2abc91c881b168e00cc017403d8066206c5a3803d005f00bc59a403d807200cc5a58a8b085e4df201cc0b51516010c531858900722cd401e931f155e00cc5a58123203e168c38288e6808700e459a803d263e00cc1718039166a00f411d93910b6602d4ad58b3d0b02149498f8aaf00662d2c2fa8123232213bc38284590f0e069446a403d90362d1c05a851b00c500e640d8b47006600ba01ad1a1165500ce4088bad00664c8459a8811168614140e24033901e02d44088b430a2e2d1a017c02f0a12018a017cb4b0e162a2c0178239006100be5a5870b151600bca9d8031a03e2aba017cb1101de07d4812850112ba02d4839870316564c4c59e402d92fe02d2015c42102225502012c583037e4452011c59b01690076278929d095623141cf401b8ce619bc2794019879e3cfa003c5cf230900160038005006a30441104007800a001c18a807b0e72006415b814f000e0c5439c801907d2018c190813b06d100663268066800f00d41108005000e032c01a802b04ea0a1c15d82a700360c9415683030032072401e864b062600945d1836d14a609ca00dc02b000e00d40048275054e0c4c031801d00061aec3268faf096604ec0cd801b05fd0076364813b03360bfc0ef801b8662447c0e94007800a00d4003801b06060c1403d801d029e0be200ec64b005e09d4ab3828705760a9c25982fd05e6016423e8053086d006e00e8007006a008c1108035064a00f4325825d04c2006c002802d04ea559c14382bb054e134400780190392272435b89df04e60db45d180a4805b00140a781b88047001c00280350442008c0158275050e0aec1539567096600bc019836d036e0ff4017864b08fa01fa011c01d006a0884326800700360014011802b04ea0a9cab384b309a2003c88f8c85068a070c21489de805701bc0024023853e008c0a7830c8047011c031813b0df60cc200ec0070236000c16e803507d20c8c25d80f70632) (q (ReplayFast.packedGroup 6 0x52240288059004a042c9924049802a00b455589cb036a015c088804880b3068c00a802f00e217840168aab03ea5274923924302ca0374aaa8b3880af00540168aab1396042c024d4e10141010601c832f021e01c400a802f0bc200b455581b50222002401a8041264a087401281a3078a03740fa949d0a2a450c59c955700a101060048035026229c200ac00f036a00e41978111021e01f40dc802d155606d400780390222012400a8af9255e05c414b4015805a2aac0da800f00720444024832f021e02ac01285ff1396010407380af29c20054193822b074616dc2e285cb0afa1dd418380610126015a020c02d1556003c01c832f021e02ac01280411012425419383ff167100b60168071036a085411f89cb042e2ce402c800f005e046412f8009006a207436a878d0b1e000c054809f01463e2c23085e92b3a22e40ac83ec80b300b40388217167206d410a823f0232097c01c832f021e0454033805900c202bc01f8fd903aa17a40718b2680b30f143cd8126805b06d410a823f000a06e407d807d007100a652d86011022007c08e8095154e049408d803510222cdc3d9812b004a080420d80bb00520efc0a386d52a5a000c0b280c5016e0e9a014c095154e049408d8035031a0254553812b004a08044088b370f66049408d80350b2a17e42f280290daa54b4001817300b22cba014c02d03e607c42d289bb025600940d18811166e1e1c04a8aa70836080409285f50b2a17e408d8035137226f443183e1078205bc2e185c706820d3449f832f2a5e2b0c4a2807d0cc61e3c09680292b662cbc2c19023082e4084323875510be22c482090b9077246fc02e921e805b068c4088b370f0e1ecc04a8aa7024a046c01a9431027646fc4af9083028e050c87590b1164600b4597413b828604ea0a3c3c501f5050e08d8035012a2a9c28a81248277204459b811b006a1c24383812b004a0254553841b024a1ecca1883c1069a0f842e385c310c605bc4dd81a3040216542fc89b9164624fc1978ac3078a54bc4a2878f025a00a4ad98b2f2046408432387550a362b62096c41b040224ac4a78577044d04ae4088b37204a07d44ae9041201e4f248898b2e824b204459b811b006a03dc07f8817264a2cd401291b51f3a2c8a08ec8171669046e40a8b35101e206c08e89d6811f023c10c8b31023604ec59b411b823a2a9c59885d515b600940109213165d023e0478aa702362cc48fa958d165e15fc79689051efa283c55383cf0b3a412c0cf84b50a720394026411b811e2a9c04ac811102e2cdc8b08b34811f0f3c4dd811d046e1c340468ef900820e2c03583cf028a16744dd818b0236047411b870d011a546c04a808f0b8a2b0c40d8061006a1e640f1411b954e0494408811a824b2cdc8b08b35102a205c01a851d166102361e78595046e04ac092870d1df202345ad411b8a322cc2083c5670aee0222078c03700f22b5a032c06500c2022a01dc451007502360c281a903c901de03a811a808b09a489e4025823e01140128b0d14fa01dc0098aa12a2e041c2888505160e2c2401bc4a5006d01160128b0d0a2e047a012c025024601dc0da85150a3614245838b091f3a129403c919d010100960128b0b0b2a04cc2f1810b227900960998817008a018c0368025005e17644088b130f66048c4d3808d01ee03fc7ce8209160e1f144c3408d80ee29f40b985830a4a050c4088b130bea2a840af81a10376217c43088f3201e10ec24e954f160e036475e4025826601140318817028e00bc2ec8531028601dc218808d23de3ed430e87790ff20efc0d1802502e629f2046c8171f3a03dc5508811005e08a45894045826614c40968b070bca3e74078814909aa136402286570119052609184a50a022c220a3c811162601dc0a38aee828701c40a18132828f55e4017414380ee01f40878071026f001419741038206045a065c0a9000501de0658b0d026e29540658b0d00ee1fcc3c38143028e206c2f28035070a2a845b78509161201e48b68f510e0a041c3fd8f3b043d051e5838a5501962c3403b85150245050e52a80cb161a01dc40d813d8a3600d2065ca5500ee04f40bf8aa116262dbc0d2878702be3cf428e86df019504f603b813b901e04e628e803480e7076c3c68ff900e647f209bc811162504d640b802e80ef01dc099c005007101de085810d02662c3403b8133161a043428b84ff006a2c240819200826704349c885e5160e04b640d850d0069048e40d8034824301942bd40c384de01fc33040079252001c3a984310185047e00480348237016c044411780f213ca080c08b1306021a01ac101006a2044121403780f213ba01ac23102021e3415f8b47030e2d045568035161e00dc1f58a60806b061c5a08035020100de0c38036811f04d404740af826a02ba08ac1350c1d044609a8244810304d411e40638102018a036c06d00c5043616c8062821705440314105829a018a04ec09d00c5040e091806281ff047c03140f78472018a058c0b100c503d619a806281e7048403140f18296018a048c09100c503be11a80628137026c03140ed822a018a075c14700c50396231840281bf0c441c140078afe001a06ac0970259010e26f804281a71e2c31840d18f9e042a067c00f145d033604b83748043004c0104001801e0002065c7f301dd032600781cc818f) (ReplayFast.packedGroup 6 0x52001c021005e006400a87530046000c01287b7228225348208007000220443bd802913322cfa001c00104d200840178019002a1ca42fc82010ef21dac3ca879f083600ac05d86d5016e000a011c753000209a4010802f003217e43bc876b0f2a1e7c01181730d4a3864012802b8402106c1f080e90b8601dc02d806501060cbc057808a8047006400680148043205c000401f9f3a000200ec811000100660008237234606ac00082372422005439480190c42004412782530c5a03f415c88170df100660008597046e06ac04694c6802b048c000401386260ae2006c5090a36296c003c131006d000600c801f0002009400e802b1561000600f8019001a005400983cf08c6001c011802102c600045588b4503de06942bf904d2316104401e810d00d201ac8fa810911ba009c904808f0176122c05a88f6807b00640008b45003e004c00a83cf001a07848fa80408003004c00a8163003e00341e78001005e00f40f0916123ea0104555403d8f0e000401787b3003e0064006801500260f3c2318007021a01a403591f5004e412c2bb803d12c247dc8df87051eb200240268999006900f600f8021121a21ec8938f2d1555007e00c800d002a004c1e78463000e06ac193954300d200ac01295b5003d00ae00a8013079e0034000802f037a40941a0895d06520e8200cc015002600340038001004214c40158421003100ae0098015079e001c011800d01ca009400e8001005e1edc0fa880f006a00842928aab131e262c0e385f10afe3cb41bb9411267e2414483890902f205ac36886cb0ea61d5445d8427201e0e84925834101820b041ee401d802a004c1e7800d000200bc82491e708261d4c43b9177074100661e7846300461e34245880f028a06ac0fb954300d202b40358947021e14bc09f80730f9a1b6c1f840138026006406e4013800e000401780150042006457c8a9f03de526c02f84130f1a0094a258af50a0e004a00cc001005e00840bd927d003100360b28007000200bc00a800d139600641e7818b030a0074012801f155645845a284a30ef201bc7fc401f8356249200ec019028a272c00a80070046000401790e910d23df482091e7204a2aac19381ab084224ac3c689470b8a015a00cc007000200bc00a802115f21d74a8280d11c3221dc3c680250056512c5558b310dba004e0868132800f001c006c015001204e40204007801200d4003851b0071001e0048035000e001428d810a800f001c004813c800f00540108581000200bc98d8af9079e272c0098007001a03b4099803d021e002401c80350daa1a0c16380030a021bfc0518099003a2cc2009c1ad01220062003c3cf2a52009c0c5809b03c10006404802100023cb4483868f0afe004c00f800f002a176c2ce8815079e1dd401a80db008600fc05980a702be1efc0038165074e09bc06a88790a2e01d2021c815006a1444000c01f002a00842ed852513962d142fa859d102a0f3c3ba8035019e010c55581ab015600940fa87b9204a2574478849d00022c9c27d8049166207fc0fe812f004d00063ba800f0002029c3fc87bf04de101c43c4049802a00d427d8b310262546c13e80ee808700541e78775019e205401a89cb0a9a407c01287050e16058c0bb8b30805b16cc2e38306803f00842ed801f02f6037457c8a9f26162bfa00fc01f001e00847968929120e1d4c80788d9004a02cc016803f804215fc2ed8051255a2cb2016c5130071005600a802114be058479689051efa00b48f38024805b00540168a650f1a002401a8a5f2896204a016c0150042297c2bf92f302c1008600a803f14be058452e8021004a448c532880f002a00fc52e8a5f008600bc01a858f005a059a021c03f002a297c0b08a5d0042102c012403f807e2ce400480491012010a02bc1ad0241010e0248043045a2be401a802f00ae1e3402c8443010a0174a25867080bb2be4116802f1f5a0164a1481651396009483083432b1e2b9c55940598bc2272c3a98777122e009455981f5232d015e0178f8900064d340548b27006a1e341168057004a1074431839c80af2be411683d503ea0d0c3db926906ae253414988bb0a763ce45698b3080870124853818f008627cc7c48003269a1e343bd83cf19c2543c1d040438092272c20e833306161c9482a8b3109ce010a024cb4500922aac00f90a700a745840174049875e429c40e403f8b3a00fa020c009007200d40028517021900fe01f802500421ffc024802f102a0102024c02100922cfc00991611551012601080490ffd00fe009803f0ffe2aa48918b3f0093203c020c511006900fe004811307aa00d401f802f001e20240298511133d00fe01a83d5005a145c288851d069e267c3928102805b008401282c50b0a02149188e2f1ead001e7968907201e175410580d9000d00560da8015002608fc0169091120e40c40048035007e003c168802f000a131ca048517103a096401287b100c601b420e82d501be237412a403f802a00e40048138805b0cbc00a90911212420c483800f000a00bc0389489005a009401087ff0346105a016d091120e403c2ea941901e900560da8015007e0444020802d021d010600a8136807f0054099402d80fa06e200ac041036a012401f8015022203840ea4015808200540178049005a2aac07f809d00c6043c2c483b710c2))) (q (q (ReplayFast.packedGroup 5 0x1cbc1f74003806a000c00b802e8007205440b8035001e000c05880010a3a2a1a001c00114f620242f6809704a2000c00380cd018e02f47958ef125f23e94027802d004e002c3d0815d0019001e04b800f000e029c3578fa50021001e0008003001e03e4a498a7b101217b43b987dd0f424db445280b9001643340064003800229ec04b800f000e004c06380bd1f4a000c0164013812e004c9b68fa50d5e029a009c00f00230bb40054007812e003c00380110f42029c1c08fa50d5d004617d80d6800f025c06380bd1f4a001c016400d801a0c541b3400d800207e2003c7a101ad000e019800a8003000c10c80008007000c008800d011e002401440038006007c0038a58800700340018023000217940228081103600d401b8011804603c4015802523de008c03c8001103609a4009801501160044025807b007a13bc08b801b09560c5431a82b9102e4d3201ec00110360c8418984ed0572205c9ac4013a3de060c01e8141002500f603c800104d213bc08b85b3095a0c5489e9277057100ae000802304d2007c2fc8007005601e4043808901e229644d98069007a13bc2d985c127221e648fe403d8bf204a429781a91f7100ae0038009006a00340018023000200ac2f28045010200de284808e8057002401a800d0a122c8a014c509006900860048020800f001c0064025801a000c000802501021c0a012c4b70001008e000881b006a146c006401f801a001c00f40218a2a00d200fc00d000606d404080010b2a42240008003154a2044596881700a500760858004801b04cc085800c802b09a403c8100801b007c00080150071000e001800d0071006607b913d0b6603cc2778577298d0036000800d002b206c000842d0195003600080f71f39000e00080150e52000c006842d015210540eb400d800204d40018007003a2cb40068b2500020064adc80248033000c00a83e10b8e5144023400d8002204400c8003000e29640b981a3002a2cb4010802f0f66262401283e10b8e5144591814723622662003c5150029000e00a851b0002000c0118269004200bc00c80150bf22044003803d005210c403f800d0402106c1f080bb06e21f24457892f00ea00aa006c00110220034434886d208223a482f828314c9003601281f5001900a600a8019004200bc00088110006008c003803d0a4a00dc012937903ea00a4006d113001900a600085e50bc221a443989570fb21b2489d84d3005212742f98426807b00140708071007a1ecc0b48a64807b54b40b9800c806f0804000826900ee179401b840f07b6034c20d80e8806f1abc269836f094e23dc03780c2804702148f940078aba) (ReplayFast.packedGroup 3 0x2fc003400f81ea043c00480350072003c00184d729060294002810b01d63e2c7ce8017003e01b4083810d0412015418a831107a5005e341851707de140418a94151661000e01c80030c9a002407a80a310a2005c2f2801d0089005e001864d0012028c07a8851013e029404b8031103a1ea43cc879f2b3a005c22f80050ff204340cb4003807203d40018023820a0012001c4d700121b9c001835d00760012003c0350cae1b9c0648006803f018c041820c802b142400a401786f60e9c00b40018002074200dc00104b5005e0008a7a802b0004541401380022a1a008c001150100360008a8c80170004539400787ee)) (q (ReplayFast.packedGroup 2 0x1c00180098012004a001c0070006008407980110b924f5c00c401181e655ec00c4005a0620042001c11f00060012008d59b023d003e369811e8013144408f40078022000e08f80030a3603c400a40058e52006a001c039004600e400280f50072003c3738009006a043c001810b01d63e7400b807f0536) (ReplayFast.packedGroup 1 0x40068811001100060048817000e00bc2ee800f0002008407b8e2d0015000600380030fe60004008802f23ee00144ae4011902e002600480068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41260 : (runProg 6 (evenMask 217) (s41260,get4 s41260 0) p41260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h40 h64 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3239 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z660 109),(R Z4764 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1554,Z6340,Z1554,Z1554⟩,⟨Z2435,(R Z7315 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z160,Z3489,Z160,Z160⟩,⟨(R u87 Z968 87),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u40 Z1856 40),Z6646,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2628,Z7442,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),Z3741,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1136 88),Z5617,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u40 Z2055 40),Z6913,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2785,Z7728,Z2785,Z2785⟩⟩,⟨⟨Z484,(R Z4166 u78 78),Z484,Z484⟩,⟨Z1339,Z6036,Z1339,Z1339⟩,⟨(R u43 Z2244 43),Z7078,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,(R (R Z4860 u32 32) u96 96),Z750,Z750⟩,⟨(R u87 Z1618 87),Z6418,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),(R Z7346 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z181,Z3527,Z181,Z181⟩,⟨Z1018,(R (R Z5258 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u45 Z1904 45),Z6760,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2671 124),Z7470,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z335,Z3797,Z335,Z335⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5760 u32 32) u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u40 Z2071 40),Z6938,(R u40 Z2071 40),(R u40 Z2071 40)⟩,⟨(R u87 Z2831 87),(R Z7788 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4430 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1356,Z6088,Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R Z7177 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4913 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1770,Z6514,Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3596,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1039,(R (R Z5374 u32 32) u96 96),Z1039,Z1039⟩,⟨Z1962,(R Z6784 u30 30),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z7534 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z3848,Z380,Z380⟩,⟨Z1254,(R (R Z5779 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2196,(R Z6983 u30 30),Z2196,Z2196⟩,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z4565 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1415 27),(R Z6198 u30 30),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2322 109),Z7217,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z906,(R (R Z5017 u32 32) u96 96),Z906,Z906⟩,⟨(R u43 Z1801 43),Z6562,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2574,Z7407,Z2574,Z2574⟩⟩,⟨⟨Z261,Z3691,Z261,Z261⟩,⟨Z1114,(R (R Z5469 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u40 Z2002 40),Z6843,(R u40 Z2002 40),(R u40 Z2002 40)⟩,⟨Z2759,(R Z7602 u30 30),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,Z5828,Z1309,Z1309⟩,⟨(R u107 Z2227 107),Z7031,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z612,Z4592,Z612,Z612⟩,⟨Z1494,(R Z6278 u16 16),Z1494,Z1494⟩,⟨(R u45 Z2339 45),(R Z7293 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u124 Z3291 124) 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4791,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6352,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R Z2483 u104 104),(R Z7321 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z164,Z3496,Z164,Z164⟩,⟨Z991,(R (R (R Z5153 u32 32) u78 78) u96 96),Z991,Z991⟩,⟨Z1877,Z6696,Z1877,Z1877⟩,⟨Z2651,Z7448,Z2651,Z2651⟩⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨Z1140,(R (R Z5710 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u40 Z2059 40),(R Z6921 u16 16),(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨Z2792,(R Z7737 u30 30),Z2792,Z2792⟩⟩,⟨⟨Z495,(R Z4184 u78 78),Z495,Z495⟩,⟨Z1343,Z6052,Z1343,Z1343⟩,⟨(R u43 Z2251 43),(R Z7098 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z758,(R (R Z4864 u32 32) u96 96),Z758,Z758⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6434,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7351 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3557,Z185,Z185⟩,⟨Z1023,(R (R Z5271 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u109 Z1925 109),(R Z6768 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,Z7484,Z2677,Z2677⟩⟩,⟨⟨(R u87 Z342 87),Z3811,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1192 87),(R (R Z5764 u32 32) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6943,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2840⟩,⟨⟨(R u107 Z542 107),(R (R Z4515 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1361 27),(R Z6108 u16 16),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2310 45),(R Z7181 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z6528,Z1774,Z1774⟩,⟨(R u49 Z2531 49),(R Z7378 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1067,(R (R Z5378 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1979,Z6795,Z1979,Z1979⟩,⟨Z2734,Z7578,Z2734,Z2734⟩⟩,⟨⟨(R u88 Z387 88),Z3866,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1273,(R (R Z5785 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2202,Z6994,Z2202,Z2202⟩,(R u113 Z2921 113)⟩,⟨⟨Z594,(R (R Z4569 u32 32) u96 96),Z594,Z594⟩,⟨(R (R Z1439 u32 32) u60 60),Z6220,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 Z2326 109),Z7244,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,Z5023,Z923,Z923⟩,⟨(R u107 Z1815 107),(R Z6574 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2587 49),(R Z7414 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z265,Z3710,Z265,Z265⟩,⟨(R u88 Z1122 88),Z5475,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2034,(R Z6851 u30 30),Z2034,Z2034⟩,⟨Z2770,Z7628,Z2770,Z2770⟩⟩,⟨⟨Z463,(R (R Z4081 u32 32) u96 96),Z463,Z463⟩,⟨Z1316,Z5956,Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R Z7053 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z2975 124)⟩,⟨⟨Z616,Z4624,Z616,Z616⟩,⟨Z1498,Z6298,Z1498,Z1498⟩,⟨(R u109 Z2360 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u124 Z3296 124) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z696 u30 30),Z4795,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1572,Z6372,Z1572,Z1572⟩,⟨(R u49 Z2495 49),(R Z7325 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z172,Z3505,Z172,Z172⟩,⟨Z998,(R Z5159 u78 78),Z998,Z998⟩,⟨(R Z1884 u104 104),Z6721,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u124 Z2659 124),(R Z7453 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z325 u23 23),Z3764,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5715 u32 32) u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u40 Z2063 40),(R Z6927 u16 16),(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R Z2813 u23 23),Z7750,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z505,(R (R Z4216 u32 32) u96 96),Z505,Z505⟩,⟨Z1347,(R Z6066 u30 30),Z1347,Z1347⟩,⟨(R u107 Z2272 107),(R Z7138 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z775,Z4870,Z775,Z775⟩,⟨Z1731,Z6442,Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R Z7357 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨(R u88 Z1027 88),(R (R Z5276 u32 32) u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1939,(R Z6774 u16 16),Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z7512,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3823,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5769 u32 32) u96 96),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2155,Z6960,Z2155,Z2155⟩,(R u40 Z2852 40)⟩,⟨⟨(R u107 Z556 107),(R (R Z4557 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1367 27),(R Z6133 u30 30),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2314 109),(R Z7186 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4985,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,Z6537,Z1779,Z1779⟩,⟨(R u113 Z2551 113),(R Z7390 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,Z5391,Z1077,Z1077⟩,⟨Z1989,Z6808,Z1989,Z1989⟩,⟨Z2745,Z7590,Z2745,Z2745⟩⟩,⟨⟨(R u88 Z396 88),Z3875,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1290,Z5791,Z1290,Z1290⟩,⟨Z2206,Z6999,Z2206,Z2206⟩,Z2942⟩,⟨⟨Z602,(R (R Z4573 u32 32) u96 96),Z602,Z602⟩,⟨(R u124 Z1459 124),(R Z6240 u16 16),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2331 45),Z7254,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3163⟩⟩,⟨⟨⟨Z141,Z3456,Z141,Z141⟩,⟨Z929,Z5046,Z929,Z929⟩,⟨(R u107 Z1828 107),(R Z6588 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z7420,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z3718,Z277,Z277⟩,⟨Z1126,(R (R Z5608 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z2046 u104 104),Z6879,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2777,Z7695,Z2777,Z2777⟩⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,⟨Z1323,Z5986,Z1323,Z1323⟩,⟨(R u107 Z2236 107),(R Z7058 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u45 Z625 45),(R (R Z4741 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1513,Z6310,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3304 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4831,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1591 27),Z6410,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2506 113),(R Z7330 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z177,Z3521,Z177,Z177⟩,⟨Z1005,(R Z5189 u78 78),Z1005,Z1005⟩,⟨(R Z1888 u104 104),(R Z6732 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u124 Z2665 124),(R Z7458 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z331,Z3773,Z331,Z331⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5755 u32 32) u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u40 Z2067 40),Z6932,(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨(R u87 Z2820 87),(R Z7777 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z509,(R (R Z4329 u32 32) u96 96),Z509,Z509⟩,⟨Z1352,Z6074,Z1352,Z1352⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7143 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z812,Z4879,Z812,Z812⟩,⟨Z1755,(R Z6497 u30 30),Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z193,Z3585,Z193,Z193⟩,⟨(R u88 Z1032 88),Z5344,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1953,Z6779,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z7526,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3830,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5774 u32 32) u96 96),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2177,Z6966,Z2177,Z2177⟩,(R u88 Z2873 88)⟩,⟨⟨(R Z586 u16 16),(R (R Z4561 u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1384 27),(R Z6172 u16 16),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2318 109),(R Z7193 u30 30),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z894,(R (R Z5013 u32 32) u96 96),Z894,Z894⟩,⟨Z1784,Z6552,Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z7400,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨Z1095,(R (R Z5465 u32 32) u96 96),Z1095,Z1095⟩,⟨(R Z1993 u104 104),Z6835,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2754,(R Z7597 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u91 91),Z5798,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2222 43),(R Z7005 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2963⟩,⟨⟨Z607,(R (R Z4582 u32 32) u96 96),Z607,Z607⟩,⟨(R Z1489 u30 30),(R (R Z6257 u16 16) u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2335 45),(R Z7261 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z151,Z3463,Z151,Z151⟩,⟨Z933,(R (R (R Z5092 u32 32) u78 78) u96 96),Z933,Z933⟩,⟨Z1841,Z6620,Z1841,Z1841⟩,⟨(R u113 Z2613 113),Z7437,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z3733,Z292,Z292⟩,⟨(R u88 Z1132 88),(R (R Z5612 u32 32) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u40 Z2051 40),(R Z6901 u16 16),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2781,(R Z7702 u30 30),Z2781,Z2781⟩⟩,⟨⟨Z477,(R (R (R Z4150 u32 32) u78 78) u96 96),Z477,Z477⟩,⟨Z1335,Z6000,Z1335,Z1335⟩,⟨(R u107 Z2240 107),(R Z7064 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u45 Z637 45),(R Z4759 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1517,Z6320,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7309 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3241 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z663 109),(R Z4766 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1563,Z6342,Z1563,Z1563⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7316 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z161,Z3491,Z161,Z161⟩,⟨(R u87 Z969 87),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1866,Z6676,Z1866,Z1866⟩,⟨Z2647,(R Z7444 u30 30),Z2647,Z2647⟩⟩,⟨⟨(R Z298 u78 78),Z3756,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1137 88),Z5619,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u40 Z2056 40),(R Z6917 u16 16),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2786,Z7730,Z2786,Z2786⟩⟩,⟨⟨Z485,(R Z4168 u78 78),Z485,Z485⟩,⟨Z1340,(R Z6040 u16 16),Z1340,Z1340⟩,⟨(R u43 Z2246 43),Z7080,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z752,(R (R Z4861 u32 32) u96 96),Z752,Z752⟩,⟨(R (R Z1621 u91 91) u96 96),Z6420,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u113 Z2511 113),(R Z7348 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3528,Z182,Z182⟩,⟨(R u88 Z1020 88),(R (R Z5268 u32 32) u96 96),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1913,(R Z6764 u16 16),Z1913,Z1913⟩,⟨(R u124 Z2672 124),Z7479,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3799,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),(R (R Z5761 u32 32) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u40 Z2072 40),Z6939,(R u40 Z2072 40),(R u40 Z2072 40)⟩,⟨(R u87 Z2832 87),(R Z7791 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4432 u32 32) u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1357,Z6092,Z1357,Z1357⟩,⟨(R u45 Z2307 45),(R Z7178 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z828 u96 96),(R (R Z4927 u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1771,Z6518,Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z7373 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,(R (R Z5375 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1968,Z6786,Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z7535 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3849,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u27 Z1255 27),(R (R Z5781 u32 32) u96 96),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2199,Z6988,Z2199,Z2199⟩,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z4566 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1416 27),Z6204,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2323 109),(R Z7218 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z907,(R (R Z5019 u32 32) u96 96),Z907,Z907⟩,⟨(R u43 Z1802 43),Z6564,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,Z7409,Z2575,Z2575⟩⟩,⟨⟨Z262,Z3696,Z262,Z262⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R Z5471 u32 32) u96 96),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u40 Z2006 40),Z6844,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2763,(R Z7603 u30 30),Z2763,Z2763⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1310,Z5843,Z1310,Z1310⟩,⟨(R u107 Z2228 107),Z7032,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2971⟩,⟨⟨Z613,Z4596,Z613,Z613⟩,⟨Z1495,(R Z6280 u16 16),Z1495,Z1495⟩,⟨(R u109 Z2356 109),(R Z7294 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3292 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z4792,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6364,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2490 49),(R Z7322 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z165,Z3498,Z165,Z165⟩,⟨Z992,(R (R (R Z5155 u32 32) u78 78) u96 96),Z992,Z992⟩,⟨Z1878,(R Z6715 u16 16),Z1878,Z1878⟩,⟨(R Z2652 u60 60),Z7449,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z321 u23 23),Z3761,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1141,(R (R Z5711 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u40 Z2060 40),(R Z6922 u16 16),(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨Z2795,(R Z7738 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z499,(R (R Z4213 u32 32) u96 96),Z499,Z499⟩,⟨Z1344,Z6058,Z1344,Z1344⟩,⟨(R u107 Z2269 107),Z7126,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z772,(R (R Z4866 u32 32) u96 96),Z772,Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6436,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z186,Z3559,Z186,Z186⟩,⟨Z1024,(R (R Z5272 u32 32) u96 96),Z1024,Z1024⟩,⟨(R u109 Z1930 109),(R Z6769 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z7486,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z343 87),Z3813,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1193 87),(R (R Z5766 u32 32) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6944,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2841⟩,⟨⟨(R u107 Z545 107),(R (R Z4516 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1362 27),Z6116,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2311 45),(R Z7183 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4956 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,(R Z6533 u30 30),Z1775,Z1775⟩,⟨(R u49 Z2532 49),(R Z7379 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1068 u23 23),(R (R Z5380 u32 32) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1986,Z6796,Z1986,Z1986⟩,⟨Z2736,Z7584,Z2736,Z2736⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨Z1279,(R (R Z5788 u32 32) u96 96),Z1279,Z1279⟩,⟨Z2203,Z6996,Z2203,Z2203⟩,(R u113 Z2928 113)⟩,⟨⟨Z596,(R (R Z4570 u32 32) u96 96),Z596,Z596⟩,⟨Z1453,Z6226,Z1453,Z1453⟩,⟨(R u109 Z2327 109),Z7246,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,Z5030,Z924,Z924⟩,⟨(R u107 Z1818 107),(R Z6582 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z7415,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3713,Z267,Z267⟩,⟨(R u88 Z1123 88),Z5482,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2041,(R Z6852 u30 30),Z2041,Z2041⟩,⟨Z2772,(R Z7688 u30 30),Z2772,Z2772⟩⟩,⟨⟨Z466,(R (R Z4082 u32 32) u96 96),Z466,Z466⟩,⟨Z1317,Z5962,Z1317,Z1317⟩,⟨(R u107 Z2233 107),(R Z7054 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z2976 124)⟩,⟨⟨Z617,Z4676,Z617,Z617⟩,⟨Z1499,Z6300,Z1499,Z1499⟩,⟨(R u109 Z2361 109),(R Z7299 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3298 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4803 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u27 Z1584 27),Z6384,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u49 Z2496 49),(R Z7327 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z174,Z3506,Z174,Z174⟩,⟨Z999,(R Z5166 u78 78),Z999,Z999⟩,⟨(R Z1885 u104 104),(R Z6722 u30 30),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u124 Z2662 124),(R Z7454 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z328,Z3765,Z328,Z328⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5716 u32 32) u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u40 Z2064 40),(R Z6928 u16 16),(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨Z2816,Z7759,Z2816,Z2816⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4274 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1348,(R Z6068 u30 30),Z1348,Z1348⟩,⟨(R u107 Z2273 107),(R Z7140 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z4871,Z776,Z776⟩,⟨Z1742,Z6444,Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R Z7358 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z190,Z3574,Z190,Z190⟩,⟨(R u88 Z1028 88),Z5302,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1943,(R Z6775 u16 16),Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z7513 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z348,Z3825,Z348,Z348⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5770 u32 32) u96 96),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2171,Z6961,Z2171,Z2171⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z559 u91 91),(R (R Z4558 u32 32) u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1371 27),(R Z6134 u30 30),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2315 109),Z7189,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z87,Z3399,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,Z6540,Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z7392 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3644,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1082 87),(R (R Z5433 u32 32) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1990 u104 104),(R Z6809 u30 30),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2748,Z7592,Z2748,Z2748⟩⟩,⟨⟨(R Z401 u104 104),Z3876,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1299,Z5792,Z1299,Z1299⟩,⟨(R u43 Z2210 43),(R Z7001 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2946⟩,⟨⟨Z603,(R (R Z4574 u32 32) u96 96),Z603,Z603⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z6242 u16 16),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 Z2332 45),Z7255,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z146,Z3458,Z146,Z146⟩,⟨Z930,(R (R (R Z5063 u32 32) u78 78) u96 96),Z930,Z930⟩,⟨(R u107 Z1830 107),(R Z6594 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z7421,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨Z1127,(R (R Z5609 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2047 u104 104),Z6891,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2778,(R Z7697 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z472,Z4108,Z472,Z472⟩,⟨Z1327,Z5990,Z1327,Z1327⟩,⟨(R u107 Z2237 107),(R (R Z7059 u16 16) u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u45 Z627 45),Z4743,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1514,Z6312,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7304 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u124 Z3307 124) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4833,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1612 87),Z6412,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2507 113),(R Z7343 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z178,Z3522,Z178,Z178⟩,⟨Z1009,(R (R Z5198 u32 32) u96 96),Z1009,Z1009⟩,⟨(R Z1889 u104 104),(R Z6739 u30 30),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u124 Z2668 124),(R Z7459 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u87 Z332 87),Z3774,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5756 u32 32) u96 96),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u40 Z2068 40),Z6935,(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨(R u87 Z2822 87),(R Z7778 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4330 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,Z6076,Z1353,Z1353⟩,⟨(R u107 Z2277 107),(R Z7173 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z821,Z4885,Z821,Z821⟩,⟨Z1756,(R Z6498 u30 30),Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3589,Z194,Z194⟩,⟨(R u88 Z1033 88),Z5346,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u40 Z1955 40),Z6780,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u113 Z2714 113),Z7527,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3842,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u88 Z1239 88),(R (R Z5775 u32 32) u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2178,Z6968,Z2178,Z2178⟩,(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z4562 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1385 27),Z6178,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2319 109),Z7198,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z901,(R (R Z5014 u32 32) u96 96),Z901,Z901⟩,⟨(R u43 Z1789 43),Z6554,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z7401,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,Z3677,Z249,Z249⟩,⟨Z1101,(R (R Z5466 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1994,Z6837,Z1994,Z1994⟩,⟨Z2755,(R Z7598 u30 30),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z5807,Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R Z7006 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2964⟩,⟨⟨Z608,(R (R Z4584 u32 32) u96 96),Z608,Z608⟩,⟨(R Z1490 u30 30),(R (R Z6258 u16 16) u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2336 45),(R Z7263 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨Z152,Z3465,Z152,Z152⟩,⟨Z934,(R (R (R Z5117 u32 32) u78 78) u96 96),Z934,Z934⟩,⟨(R u40 Z1849 40),Z6624,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u113 Z2616 113),Z7439,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3735,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1133 88),(R (R Z5613 u32 32) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u40 Z2052 40),Z6902,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2782,(R Z7703 u30 30),Z2782,Z2782⟩⟩,⟨⟨Z478,(R (R (R Z4151 u32 32) u78 78) u96 96),Z478,Z478⟩,⟨Z1336,Z6016,Z1336,Z1336⟩,⟨(R u107 Z2241 107),Z7071,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u45 Z638 45),(R Z4760 u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1518,Z6332,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3242 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 Z664 109),(R (R Z4774 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6344,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u128 Z2477 128),(R Z7317 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z162,Z3493,Z162,Z162⟩,⟨(R Z986 u91 91),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1867,Z6692,Z1867,Z1867⟩,⟨(R Z2649 u60 60),Z7445,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3758,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1138,(R (R Z5708 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u40 Z2057 40),(R Z6918 u16 16),(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2787,(R Z7734 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z488,(R Z4172 u78 78),Z488,Z488⟩,⟨Z1341,Z6044,Z1341,Z1341⟩,⟨(R u43 Z2247 43),(R Z7086 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z753,(R (R Z4862 u32 32) u96 96),Z753,Z753⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6422,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7349 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z183,Z3531,Z183,Z183⟩,⟨(R u88 Z1021 88),(R (R Z5269 u32 32) u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z1918 109),(R Z6765 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,Z7481,Z2673,Z2673⟩⟩,⟨⟨(R u87 Z340 87),Z3800,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),(R (R Z5762 u32 32) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6941,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R Z7792 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4513 u32 32) u96 96),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1358,Z6094,Z1358,Z1358⟩,⟨(R u45 Z2308 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4939,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1772,Z6520,Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z7374 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3620,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1064 u23 23),(R (R Z5376 u32 32) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1975,Z6788,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z7536 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z384,Z3854,Z384,Z384⟩,⟨(R u27 Z1266 27),(R (R Z5782 u32 32) u96 96),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2200,Z6990,Z2200,Z2200⟩,Z2893⟩,⟨⟨Z592,(R (R Z4567 u32 32) u96 96),Z592,Z592⟩,⟨(R u27 Z1421 27),Z6206,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2324 109),Z7238,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z908,(R (R Z5020 u32 32) u96 96),Z908,Z908⟩,⟨(R u43 Z1804 43),(R Z6570 u30 30),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2576 49),Z7412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5472 u32 32) u96 96),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2012,(R Z6848 u30 30),Z2012,Z2012⟩,⟨Z2768,Z7608,Z2768,Z2768⟩⟩,⟨⟨Z459,(R (R Z4010 u32 32) u96 96),Z459,Z459⟩,⟨Z1311,Z5858,Z1311,Z1311⟩,⟨(R u107 Z2229 107),(R Z7037 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2972 u60 60)⟩,⟨⟨Z614,Z4600,Z614,Z614⟩,⟨Z1496,(R Z6288 u16 16),Z1496,Z1496⟩,⟨(R u109 Z2357 109),(R Z7296 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3293 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4793,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1570 u78 78),(R Z6366 u30 30),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2491 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z166,Z3500,Z166,Z166⟩,⟨Z993,(R (R (R Z5156 u32 32) u78 78) u96 96),Z993,Z993⟩,⟨Z1879,Z6716,Z1879,Z1879⟩,⟨(R Z2653 u60 60),Z7450,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z323 u23 23),Z3762,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1146,(R (R Z5712 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u40 Z2061 40),(R (R Z6923 u16 16) u30 30),(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2804,(R Z7739 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z500,(R (R Z4214 u32 32) u96 96),Z500,Z500⟩,⟨Z1345,Z6060,Z1345,Z1345⟩,⟨(R u107 Z2270 107),(R Z7128 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z773,(R (R Z4867 u32 32) u96 96),Z773,Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6438,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7354 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z187,Z3560,Z187,Z187⟩,⟨Z1025,(R (R Z5273 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u109 Z1931 109),(R (R Z6770 u16 16) u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z7491,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,Z3817,Z344,Z344⟩,⟨(R u87 Z1200 87),(R (R Z5767 u32 32) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6949,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u40 Z2843 40)⟩,⟨⟨(R u107 Z547 107),(R (R Z4554 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1365 27),Z6118,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2312 45),(R Z7184 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4981 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1776,(R Z6534 u30 30),Z1776,Z1776⟩,⟨(R u113 Z2549 113),(R Z7381 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1070 87),(R (R Z5381 u32 32) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1987,(R Z6797 u30 30),Z1987,Z1987⟩,⟨Z2742,Z7586,Z2742,Z2742⟩⟩,⟨⟨(R u88 Z391 88),Z3873,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1286,Z5789,Z1286,Z1286⟩,⟨Z2204,Z6997,Z2204,Z2204⟩,(R u113 Z2934 113)⟩,⟨⟨Z597,(R (R Z4571 u32 32) u96 96),Z597,Z597⟩,⟨(R u124 Z1454 124),(R Z6234 u16 16),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2328 109),(R Z7248 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z5036,Z926,Z926⟩,⟨(R u107 Z1819 107),(R Z6585 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),Z7418,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z269,Z3715,Z269,Z269⟩,⟨(R u88 Z1124 88),Z5495,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2043 u104 104),(R Z6853 u30 30),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2774,Z7689,Z2774,Z2774⟩⟩,⟨⟨Z469,(R (R Z4083 u32 32) u96 96),Z469,Z469⟩,⟨Z1321,Z5978,Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R Z7055 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2979⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1500,Z6306,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z7300 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3301 124) 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R (R Z4828 u32 32) u96 96),Z724,Z724⟩,⟨(R u27 Z1585 27),Z6388,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u49 Z2502 49),(R Z7328 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z175,Z3517,Z175,Z175⟩,⟨Z1003,(R Z5173 u78 78),Z1003,Z1003⟩,⟨(R Z1886 u104 104),Z6724,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u124 Z2663 124),(R Z7456 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z329 87),Z3767,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5753 u32 32) u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u40 Z2065 40),(R Z6929 u16 16),(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨(R u87 Z2817 87),Z7764,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4276 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,Z6070,Z1350,Z1350⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7141 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z4872,Z808,Z808⟩,⟨Z1753,Z6494,Z1753,Z1753⟩,⟨(R u113 Z2521 113),(R Z7360 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z191,Z3575,Z191,Z191⟩,⟨Z1029,(R (R Z5317 u32 32) u96 96),Z1029,Z1029⟩,⟨Z1949,(R Z6776 u16 16),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z7517,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z3827,Z353,Z353⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5772 u32 32) u96 96),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2175,(R Z6962 u30 30),Z2175,Z2175⟩,Z2867⟩,⟨⟨Z565,(R (R Z4559 u32 32) u96 96),Z565,Z565⟩,⟨(R u27 Z1378 27),Z6140,(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u109 Z2316 109),Z7191,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5002 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z6542,Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z7393 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1083 87),(R (R Z5454 u32 32) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1991 u104 104),(R Z6830 u30 30),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2749,Z7593,Z2749,Z2749⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨(R Z1301 u91 91),Z5794,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2213 43),(R Z7002 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2952⟩,⟨⟨Z604,(R (R Z4575 u32 32) u96 96),Z604,Z604⟩,⟨Z1466,(R Z6244 u16 16),Z1466,Z1466⟩,⟨(R u45 Z2333 45),(R Z7258 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨Z147,Z3460,Z147,Z147⟩,⟨Z931,(R (R (R Z5078 u32 32) u78 78) u96 96),Z931,Z931⟩,⟨Z1833,(R Z6596 u30 30),Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z7434,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,⟨Z1128,(R (R Z5610 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2048,(R Z6892 u30 30),Z2048,Z2048⟩,⟨Z2779,(R Z7700 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z474,(R Z4124 u78 78),Z474,Z474⟩,⟨(R Z1330 u30 30),(R Z5994 u30 30),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2238 107),(R Z7060 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u45 Z628 45),Z4745,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1515,(R Z6314 u30 30),Z1515,Z1515⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R Z3314 u96 96) 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R (R Z4849 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1613 87),(R Z6414 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2508 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z179,Z3524,Z179,Z179⟩,⟨(R u88 Z1016 88),(R (R Z5212 u32 32) u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1890,(R Z6748 u16 16),Z1890,Z1890⟩,⟨(R u124 Z2669 124),Z7464,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z333,Z3793,Z333,Z333⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5757 u32 32) u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u40 Z2069 40),Z6936,(R u40 Z2069 40),(R u40 Z2069 40)⟩,⟨(R u87 Z2823 87),(R Z7779 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4332 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1354,Z6084,Z1354,Z1354⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7174 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4894,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1768,(R Z6500 u30 30),Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1034 88),(R (R Z5363 u32 32) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u40 Z1956 40),Z6782,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R u113 Z2718 113),Z7529,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3843,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u88 Z1243 88),(R (R Z5777 u32 32) u96 96),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2180,Z6969,Z2180,Z2180⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z4563 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1386 27),Z6182,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2320 109),Z7200,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z904,(R (R Z5015 u32 32) u96 96),Z904,Z904⟩,⟨(R u43 Z1792 43),Z6556,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),(R Z7402 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z251,Z3680,Z251,Z251⟩,⟨Z1102,(R (R Z5467 u32 32) u96 96),Z1102,Z1102⟩,⟨(R Z1995 u104 104),(R Z6839 u30 30),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2756,(R Z7600 u30 30),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u91 91),Z5818,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2225 43),(R Z7007 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2965⟩,⟨⟨Z609,(R (R Z4586 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1491 u30 30),(R (R Z6260 u16 16) u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2337 45),Z7274,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨Z158,Z3467,Z158,Z158⟩,⟨Z936,(R (R (R Z5138 u32 32) u78 78) u96 96),Z936,Z936⟩,⟨(R u40 Z1850 40),Z6638,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u113 Z2617 113),Z7440,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3737,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 Z1134 88),(R (R Z5615 u32 32) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u40 Z2053 40),Z6907,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2783,Z7714,Z2783,Z2783⟩⟩,⟨⟨Z481,(R (R (R Z4152 u32 32) u78 78) u96 96),Z481,Z481⟩,⟨Z1337,Z6032,Z1337,Z1337⟩,⟨Z2242,Z7072,Z2242,Z2242⟩,Z2989⟩,⟨⟨(R u109 Z657 109),(R Z4761 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1550,Z6334,Z1550,Z1550⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7311 u16 16) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R Z4789 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1567 u96 96),Z6350,(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u128 Z2480 128),(R Z7318 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z163,Z3495,Z163,Z163⟩,⟨Z989,(R (R (R Z5152 u32 32) u78 78) u96 96),Z989,Z989⟩,⟨Z1873,Z6694,Z1873,Z1873⟩,⟨(R Z2650 u60 60),Z7446,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1139,(R (R Z5709 u32 32) u96 96),Z1139,Z1139⟩,⟨(R u40 Z2058 40),(R Z6919 u16 16),(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨Z2789,(R Z7736 u30 30),Z2789,Z2789⟩⟩,⟨⟨Z489,(R Z4176 u78 78),Z489,Z489⟩,⟨Z1342,Z6050,Z1342,Z1342⟩,⟨(R u43 Z2249 43),Z7097,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z755,(R (R Z4863 u32 32) u96 96),Z755,Z755⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6430,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7350 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z184,Z3553,Z184,Z184⟩,⟨(R u88 Z1022 88),(R (R Z5270 u32 32) u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z1924 109),(R Z6766 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),Z7483,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z341,Z3810,Z341,Z341⟩,⟨(R u87 Z1190 87),(R (R Z5763 u32 32) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6942,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2834,Z7828,Z2834,Z2834⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4514 u32 32) u96 96),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1359,Z6096,Z1359,Z1359⟩,⟨(R u45 Z2309 45),(R Z7180 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4942 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1773,Z6526,Z1773,Z1773⟩,⟨(R u49 Z2530 49),(R Z7375 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),(R (R Z5377 u32 32) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1976,Z6789,Z1976,Z1976⟩,⟨Z2731,(R Z7537 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u88 Z385 88),Z3861,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u27 Z1267 27),(R (R Z5784 u32 32) u96 96),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2201,(R Z6992 u30 30),Z2201,Z2201⟩,(R u49 Z2902 49)⟩,⟨⟨Z593,(R (R Z4568 u32 32) u96 96),Z593,Z593⟩,⟨Z1427,Z6218,Z1427,Z1427⟩,⟨(R u109 Z2325 109),(R Z7239 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z920,Z5021,Z920,Z920⟩,⟨Z1807,(R Z6572 u30 30),Z1807,Z1807⟩,⟨(R u49 Z2579 49),Z7413,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,Z3708,Z264,Z264⟩,⟨(R (R Z1121 u24 24) u30 30),Z5473,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2022,(R Z6849 u30 30),Z2022,Z2022⟩,⟨Z2769,Z7627,Z2769,Z2769⟩⟩,⟨⟨Z460,(R (R Z4012 u32 32) u96 96),Z460,Z460⟩,⟨Z1315,Z5954,Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R Z7044 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2973 124)⟩,⟨⟨Z615,Z4616,Z615,Z615⟩,⟨Z1497,Z6296,Z1497,Z1497⟩,⟨(R u109 Z2358 109),(R Z7297 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u124 Z3295 124) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4794,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6368 u30 30),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2493 49),(R Z7324 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z167,Z3501,Z167,Z167⟩,⟨Z997,(R Z5157 u78 78),Z997,Z997⟩,⟨Z1883,Z6718,Z1883,Z1883⟩,⟨(R Z2654 u60 60),Z7451,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z324 u23 23),Z3763,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5713 u32 32) u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u40 Z2062 40),(R Z6925 u16 16),(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨(R Z2810 u23 23),Z7746,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z501,(R (R Z4215 u32 32) u96 96),Z501,Z501⟩,⟨Z1346,Z6062,Z1346,Z1346⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7137 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z774,Z4868,Z774,Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6440,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7355 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z188,Z3566,Z188,Z188⟩,⟨(R u88 Z1026 88),(R (R Z5275 u32 32) u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1936 109),(R Z6772 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2687 49),(R Z7492 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3818,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5768 u32 32) u96 96),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6950 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u40 Z2846 40)⟩,⟨⟨(R u107 Z551 107),(R (R Z4556 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1366 27),Z6120,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2313 109),(R Z7185 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4982,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R Z6536 u30 30),Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R Z7388 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3639,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1071 87),Z5384,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1988,Z6801,Z1988,Z1988⟩,⟨Z2743,(R Z7588 u30 30),Z2743,Z2743⟩⟩,⟨⟨(R u88 Z393 88),Z3874,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1287,Z5790,Z1287,Z1287⟩,⟨Z2205,Z6998,Z2205,Z2205⟩,(R u113 Z2937 113)⟩,⟨⟨Z599,(R (R Z4572 u32 32) u96 96),Z599,Z599⟩,⟨(R u124 Z1455 124),(R Z6236 u16 16),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),Z7253,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3158⟩⟩,⟨⟨⟨Z139,Z3455,Z139,Z139⟩,⟨Z927,Z5043,Z927,Z927⟩,⟨(R u107 Z1827 107),(R Z6586 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z7419,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3716,Z270,Z270⟩,⟨(R u88 Z1125 88),(R (R Z5598 u32 32) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z2044 u104 104),(R Z6854 u30 30),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2776,Z7693,Z2776,Z2776⟩⟩,⟨⟨Z470,(R (R Z4084 u32 32) u96 96),Z470,Z470⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨(R u107 Z2235 107),(R Z7057 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2982⟩,⟨⟨(R u45 Z622 45),(R Z4733 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1509,Z6308,Z1509,Z1509⟩,⟨(R Z2381 u78 78),(R Z7302 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u124 Z3302 124) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z738,Z4829,Z738,Z738⟩,⟨Z1588,Z6406,Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R Z7329 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3519,Z176,Z176⟩,⟨Z1004,(R Z5179 u78 78),Z1004,Z1004⟩,⟨Z1887,Z6727,Z1887,Z1887⟩,⟨Z2664,(R Z7457 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z330,Z3769,Z330,Z330⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5754 u32 32) u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u40 Z2066 40),(R Z6930 u16 16),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨Z2819,(R Z7772 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R Z508 u78 78),Z4284,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,Z6072,Z1351,Z1351⟩,⟨(R u107 Z2275 107),(R Z7142 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z810,Z4878,Z810,Z810⟩,⟨Z1754,Z6496,Z1754,Z1754⟩,⟨Z2522,(R (R Z7362 u16 16) u30 30),Z2522,Z2522⟩⟩,⟨⟨Z192,Z3579,Z192,Z192⟩,⟨Z1031,(R (R Z5342 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1950,(R Z6777 u16 16),Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z7522 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z354,Z3829,Z354,Z354⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5773 u32 32) u96 96),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2176,Z6963,Z2176,Z2176⟩,(R u88 Z2870 88)⟩,⟨⟨Z579,(R (R Z4560 u32 32) u96 96),Z579,Z579⟩,⟨(R u27 Z1383 27),Z6160,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2317 109),Z7192,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R (R Z5012 u32 32) u96 96),Z883,Z883⟩,⟨Z1782,Z6550,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z7398,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3668,Z244,Z244⟩,⟨Z1093,(R (R Z5464 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z1992 u104 104),Z6834,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2750,Z7595,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1302 u91 91),Z5797,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2214 43),(R Z7004 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2953⟩,⟨⟨Z605,(R (R Z4576 u32 32) u96 96),Z605,Z605⟩,⟨Z1477,(R Z6256 u16 16),Z1477,Z1477⟩,⟨(R u45 Z2334 45),(R Z7260 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z149,Z3462,Z149,Z149⟩,⟨Z932,(R Z5082 u78 78),Z932,Z932⟩,⟨Z1837,Z6616,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z7435 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z3724,Z289,Z289⟩,⟨Z1129,(R (R Z5611 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u40 Z2050 40),Z6897,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2780,(R Z7701 u30 30),Z2780,Z2780⟩⟩,⟨⟨Z475,(R (R (R Z4149 u32 32) u78 78) u96 96),Z475,Z475⟩,⟨Z1334,(R Z5996 u30 30),Z1334,Z1334⟩,⟨(R u107 Z2239 107),(R Z7061 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1516,(R Z6316 u30 30),Z1516,Z1516⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z749 u16 16),(R (R Z4859 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,(R Z6416 u30 30),Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R Z7345 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z180,Z3525,Z180,Z180⟩,⟨Z1017,(R (R Z5237 u32 32) u96 96),Z1017,Z1017⟩,⟨(R u45 Z1892 45),(R Z6755 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,Z7466,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z334 87),Z3794,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5759 u32 32) u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u40 Z2070 40),(R Z6937 u30 30),(R u40 Z2070 40),(R u40 Z2070 40)⟩,⟨(R u87 Z2828 87),(R Z7787 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z512,(R (R Z4429 u32 32) u96 96),Z512,Z512⟩,⟨Z1355,Z6086,Z1355,Z1355⟩,⟨(R u45 Z2300 45),(R Z7175 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R Z4911 u32 32) u78 78) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1769,Z6506,Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1035,(R (R Z5373 u32 32) u96 96),Z1035,Z1035⟩,⟨(R u40 Z1959 40),Z6783,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R u113 Z2719 113),(R Z7532 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3847,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5778 u32 32) u96 96),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2195,Z6982,Z2195,Z2195⟩,(R u88 Z2879 88)⟩,⟨⟨Z589,(R (R Z4564 u32 32) u96 96),Z589,Z589⟩,⟨Z1413,Z6194,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z7206 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z905,(R (R Z5016 u32 32) u96 96),Z905,Z905⟩,⟨(R u43 Z1793 43),Z6560,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),Z7406,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z3690,Z258,Z258⟩,⟨Z1105,(R (R Z5468 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1996,Z6840,Z1996,Z1996⟩,⟨Z2757,(R Z7601 u30 30),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z5819,Z1307,Z1307⟩,⟨(R u107 Z2226 107),Z7012,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2968 u60 60)⟩,⟨⟨Z611,(R (R Z4588 u32 32) u96 96),Z611,Z611⟩,⟨Z1493,(R Z6264 u16 16),Z1493,Z1493⟩,⟨(R u45 Z2338 45),Z7288,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨Z159,Z3488,Z159,Z159⟩,⟨(R Z959 u23 23),(R (R (R Z5148 u32 32) u78 78) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,Z6640,Z1853,Z1853⟩,⟨Z2626,Z7441,Z2626,Z2626⟩⟩,⟨⟨Z296,Z3739,Z296,Z296⟩,⟨(R u88 Z1135 88),(R (R Z5616 u32 32) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u40 Z2054 40),(R Z6908 u30 30),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2784,Z7716,Z2784,Z2784⟩⟩,⟨⟨Z483,(R Z4156 u78 78),Z483,Z483⟩,⟨Z1338,Z6034,Z1338,Z1338⟩,⟨(R u43 Z2243 43),(R Z7073 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2991⟩,⟨⟨(R u109 Z659 109),(R Z4763 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1552,Z6336,Z1552,Z1552⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7313 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3238 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41260 ok41260)
