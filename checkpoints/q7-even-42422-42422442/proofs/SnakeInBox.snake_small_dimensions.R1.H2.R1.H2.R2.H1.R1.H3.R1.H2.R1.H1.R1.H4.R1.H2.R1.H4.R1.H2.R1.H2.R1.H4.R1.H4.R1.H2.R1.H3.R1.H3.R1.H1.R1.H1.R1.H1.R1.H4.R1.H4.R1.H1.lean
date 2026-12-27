import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s38249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 57349) (lf 57349)) (node (lf 31339638579237) (lf 9297915704756752678942) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448525) (lf 8855355999663247949896) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014928) (lf 8707800041680603316260) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403045515) (lf 900827139535339566) (lf 10403045515) (lf 10403045515)) (node (lf 35738222026781) (lf 9371873817837565493278) (lf 35738222026781) (lf 35738222026781)) (node (lf 1007643) (lf 14966636582) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 130854501072956) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959676955) (lf 1144030866671910996) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 9002857859474782650376) (lf 15906676901) (lf 15906676901)) (node (lf 140204578824383) (lf 8560226106682844512324) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104447385737) (lf 109955995090972) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 927851479636181050) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 6936714443421567451156) (lf 7584194637) (lf 7584194637)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 64325524299813) (lf 7379508364282998194206) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 1080976068271931468) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 64329148440629) (lf 11408965674) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 13892706443) (lf 1135014320561684532) (lf 13892706443) (lf 13892706443)) (node (lf 68723570810909) (lf 783718698031890472) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 15973736558) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 129757942218856) (lf 8389615675) (lf 8389615675))) (node (node (lf 122058542669978) (lf 86865311154204) (lf 122058542669978) (lf 122058542669978)) (node (lf 1630279) (lf 9371900848231422787630) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1153011673955860492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956250817) (lf 1153055660998295662) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 2885984269) (lf 1135012667535654940) (lf 2885984269) (lf 2885984269)) (node (lf 112713566560397) (lf 1135023662652096570) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929871) (lf 134150351650836) (lf 62129856929871) (lf 62129856929871)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 112163272884252) (lf 13355786375) (lf 13355786375)) (node (lf 846776247694688404) (lf 1116979577060016158) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 680007) (lf 9298239993616737894484) (lf 680007) (lf 680007)) (node (lf 139104933028021) (lf 7674692304856976687146) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14026907785) (lf 105559559241763) (lf 14026907785) (lf 14026907785)) (node (lf 69823350956063) (lf 8855301938875533361192) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 1062963868517163088) (lf 778319) (lf 778319)) (node (lf 141304224768189) (lf 1044938474622779448) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 98967322140804) (lf 918826688060915740) (lf 98967322140804) (lf 98967322140804)) (node (lf 99135754527527676485877828) (lf 1144013269854797876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 17181016076) (lf 132506789388457) (lf 132506789388457)) (lf 3375389)) (node (node (lf 61027123585067) (lf 1144026463994478620) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 9371846814931498893376) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 8560036937906308562980) (lf 140203773485263) (lf 140203773485263)) (lf 3440975))) (node (node (node (lf 1122437) (lf 927848736225869854) (lf 1122437) (lf 1122437)) (node (lf 1405158271937314856) (lf 8855337962174994251806) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 5973385289) (lf 950367282910494732) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 130853829984306) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408787) (lf 927853686511222860) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 810743594331045934) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 93467615510536) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345000124) (lf 1153029269363392572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 1080959575597105180) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 8855392017465150701620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 1153051256375050252) (lf 16846266603) (lf 16846266603)) (lf 3391789)) (node (node (lf 131403384938639) (lf 1117024657037197340) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 9150539929242110165056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 17181212708) (lf 62129856913489) (lf 62129856913489)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 33538661834773) (lf 7084333437505344225310) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 9371900862525073948744) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731804368) (lf 1153055656032239652) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624500363) (lf 107214061436974) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860085) (lf 9298113863140357341214) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810635) (lf 1826872) (lf 1810635) (lf 1810635)) (node (lf 141303956300009) (lf 129755123646526) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 86871821664394) (lf 136352529055840) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 9298023799943902789678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1153051256106614792) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445881521099197104318) (lf 9003074065242245660740) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127554691580040) (lf 6442926108) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928820162629) (lf 1135017065582231610) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 6567806583544469602324) (lf 139104127639757) (lf 139104127639757)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025196665124454420) (lf 810734800788160542) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 9372062994310682837068) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528305913909) (lf 114360618450986) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745353871) (lf 113262784528442) (lf 11745353871) (lf 11745353871)) (node (lf 12886450356) (lf 8855220874082240544808) (lf 12886450356) (lf 12886450356)) (node (lf 6510321693) (lf 122608163455032) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 130857722298476) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362330141) (lf 927828389891653660) (lf 4362330141) (lf 4362330141)) (node (lf 13893181639) (lf 1144009971320225838) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 7674611223571009454092) (lf 62129453998121) (lf 62129453998121)) (lf 1157564758855909568)) (node (node (lf 7315218445) (lf 954873077803057180) (lf 7315218445) (lf 7315218445)) (node (lf 130306960662733) (lf 138546787385402) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574767) (lf 9002812830075578630164) (lf 69826572574767) (lf 69826572574767)) (lf 3457353))) (node (node (node (lf 891803995215036551) (lf 116561319460892) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1098981675319459988) (lf 7527136360068471586846) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777875) (lf 1117024657037197408) (lf 1777875) (lf 1777875)) (node (lf 139104664461525) (lf 1153024870108856362) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13959807116) (lf 1116998268757737507) (lf 13959807116) (lf 13959807116)) (node (lf 69823216607263) (lf 900812290893873192) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 1099008065611399276) (lf 2089183) (lf 2089183)) (node (lf 141304224719085) (lf 936856480001851448) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125356406513796) (lf 1080956277062172700) (lf 125356406513796) (lf 125356406513796)) (node (lf 99135754527527676485877768) (lf 7822284277342989189172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 7010609501709550452748) (lf 136905372803273) (lf 136905372803273)) (lf 3490077)) (node (node (lf 61026049777679) (lf 1117005965339246620) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 8855355995265201438784) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452463) (lf 8707628904894762926116) (lf 140203773452463) (lf 140203773452463)) (lf 3391829))) (node (node (node (lf 13490004101) (lf 1116999920575774750) (lf 13490004101) (lf 13490004101)) (node (lf 33539064487963) (lf 7600977379558972555294) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 1062972117136277518) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 12751192120) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295670933) (lf 1117004870861127756) (lf 14295670933) (lf 14295670933)) (node (lf 4362575929) (lf 900815587818029102) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 103363220307976) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 9002947960054632546364) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 98959939239964) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 1144013269855109172) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 103363622961166) (lf 16040943819) (lf 16040943819)) (lf 3457327)) (node (node (lf 1071961176664260750) (lf 1144050653250650140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 1116998268757999680) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657386792662171728) (lf 846766893926121508) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 64324987412501) (lf 7822203200455068467230) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 1144024264971386952) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 114360350015526) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474035109892) (lf 1144021519413788718) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362575925) (lf 1134993975838244894) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 14966833214) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812360920) (lf 114362363281476) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4093878285) (lf 1135039060579942512) (lf 4093878285) (lf 4093878285)) (node (lf 117111478853765) (lf 7822338317239982850094) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 9002650696090946486284) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002353) (lf 8781695128555888640080) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 32438747488267) (lf 139646432919580) (lf 32438747488267) (lf 32438747488267)) (node (lf 100344827939109294114947140) (lf 954876376337989690) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 9002776801278559600660) (lf 139104127590605) (lf 139104127590605)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 13087014947) (lf 13221666949) (lf 13221666949)) (node (lf 134702859460787) (lf 9371756724247253647390) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406084) (lf 1117005965339394126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 134151828045866) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113810124955787) (lf 138551552344122) (lf 113810124955787) (lf 113810124955787)) (node (lf 16912982196) (lf 8855247895680004816936) (lf 16912982196) (lf 16912982196)) (node (lf 8389369933) (lf 936852082156765244) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 17181818990) (lf 2072701) (lf 2072701))) (node (node (lf 158336117375004) (lf 1116979577059786780) (lf 158336117375004) (lf 158336117375004)) (node (lf 13893165191) (lf 900818886352912436) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803303) (lf 103363488743436) (lf 136905372803303) (lf 136905372803303)) (lf 3514795)) (node (node (lf 7315365901) (lf 1135017065582231580) (lf 7315365901) (lf 7315365901)) (node (lf 130305886822541) (lf 1144052852273938490) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 9002857866071852417044) (lf 140203907735787) (lf 140203907735787)) (lf 3375437))) (node (node (node (lf 1188989884648439812) (lf 138551552344092) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12752142502) (lf 8855301933377975222302) (lf 12752142502) (lf 12752142502)) (node (lf 1728711) (lf 1144050653250650208) (lf 1728711) (lf 1728711)) (node (lf 9298276040563618513108) (lf 8707800044979138199594) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 106115691307167) (lf 8855364989270316662824) (lf 106115691307167) (lf 106115691307167)) (node (lf 106994141370981130044981282) (lf 76974940848136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653501) (lf 1099005860212703288) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745435815) (lf 810743593928343580) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 9298023803242437673012) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 8707709956493916209164) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473695)) (node (node (lf 105015105904807) (lf 1080980466318344220) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 7822347334334842257472) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 103365099356196) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539285))) (node (node (node (lf 13490266249) (lf 918841537642201128) (lf 13490266249) (lf 13490266249)) (node (lf 94905178124558541550665770) (lf 9150503881753393463326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 1098994317488193556) (lf 16711885001) (lf 16711885001)) (node (lf 2023667) (lf 15972810808) (lf 2023667) (lf 2023667))) (node (node (lf 1212552) (lf 113262784675918) (lf 1212552) (lf 1212552)) (node (lf 140750441922748) (lf 95663954542638) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (node (lf 14093884494345342271550) (lf 9003074060844199149628) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57728185999397) (lf 927840484519739420) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214667) (lf 918839882200645690) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 1044913185855307790) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424565)) (node (node (lf 11289920812058490978322) (lf 756691602709479454) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62127843434569) (lf 9298239982621621616704) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363565) (lf 7010609514903689986084) (lf 141303419363565) (lf 141303419363565)) (lf 3309929)))) (node (node (node (node (lf 873778601320824964) (lf 3416479) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339638464533) (lf 9297942726354516951070) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 8855392030659290234956) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1044926379994841126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 954870335466537012) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 9372026940224896368670) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 15839420524) (lf 2056395) (lf 2056395)) (node (lf 1153058410315186392) (lf 127557308317776) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4228112399) (lf 1144052856904466556) (lf 4228112399) (lf 4228112399)) (node (lf 7822338331541218279556) (lf 927837187193028654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 90169349013516) (lf 16040911047) (lf 16040911047)) (node (lf 141304358904001) (lf 1153051262549065832) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 128654538793098) (lf 954868679756480540) (lf 128654538793098) (lf 128654538793098)) (node (lf 100344827939107644646129676) (lf 1144027563506122810) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135039063399416012) (lf 104463537258516) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 107214463729692) (lf 2617319431) (lf 2617319431)) (node (lf 103915996881045) (lf 927828389891883038) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 1117009263874277460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 846770192461004842) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600842271574514024582) (lf 927847081589604387) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35738356244511) (lf 92365419659304) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 140750105501756) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 9002857882564526833714) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3557105701) (lf 810740295393411100) (lf 3557105701) (lf 3557105701)) (node (lf 57729796874309) (lf 98962489425972) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 127552744914956) (lf 136904835915945) (lf 136904835915945)) (lf 3260681)) (node (node (lf 34637770743847) (lf 112156629106716) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707800064226900869260) (lf 900825485033406528) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058031) (lf 1153051256911921172) (lf 132507192058031) (lf 132507192058031)) (lf 3490125))) (node (node (node (lf 1122439) (lf 107212987383838) (lf 1122439) (lf 1122439)) (node (lf 35737953542185) (lf 7527172388865490616350) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023623) (lf 950340894631034892) (lf 2023623) (lf 2023623)) (node (lf 9298262528114529304756) (lf 11945836594) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509587) (lf 1080973874818842696) (lf 46731190509587) (lf 46731190509587)) (node (lf 17114325167) (lf 1116985074618466344) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 8560027915313891016712) (lf 1876163) (lf 1876163)) (node (lf 139104664395965) (lf 7674701321951836094524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745419399) (lf 918829986595848220) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 7822338320538517733428) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 1153029266142167052) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211559)) (node (node (lf 131404458746027) (lf 131948912312348) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 9298086860234290741312) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 127554355527716) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3318163))) (node (node (node (lf 9597722763) (lf 1135014319756378152) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124557991190806554) (lf 927828391100006430) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 116009483042852) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 107764756545596) (lf 2039929) (lf 2039929))) (node (node (lf 1769608) (lf 116561319559252) (lf 1769608) (lf 1769608)) (node (lf 565315) (lf 1144009971319914542) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 140746615619592) (lf 15638241477) (lf 15638241477)) (node (lf 141304358985919) (lf 8560226103384309628990) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10920940896786378424328) (lf 1116991671687872540) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13758980235) (lf 1080969471201902650) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930661) (lf 1153052356020912142) (lf 68727060930661) (lf 68727060930661)) (lf 3211577)) (node (node (lf 16308920467) (lf 7822176178857304195102) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 9372081002112122585152) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 9002857874867945439268) (lf 141303419347177) (lf 141303419347177)) (lf 3441009))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579221) (lf 9371702681051725103134) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448521) (lf 9150503904843137646664) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731837160) (lf 9003056033251550101540) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476787339) (lf 918841538044854318) (lf 11476787339) (lf 11476787339)) (node (lf 68723839311931) (lf 954849988864278558) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608356753915930) (lf 14161362986) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543862660726840) (lf 134153036005436) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3959644179) (lf 131954482479200) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 864786792409727022) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1153024867827154952) (lf 16443547845) (lf 16443547845)) (node (lf 140204310388927) (lf 8707800059272789360708) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 92919873962120) (lf 112155286781980) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 954873077803057210) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 9002749779680795328532) (lf 8389501005) (lf 8389501005)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 64325524299797) (lf 7527082316872943042590) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 1117004865827766348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 103365502009386) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671480967) (lf 1144021519816441908) (lf 10671480967) (lf 10671480967)) (node (lf 8389107741) (lf 7084333443002902364200) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 16376291444) (lf 6510321749) (lf 6510321749)) (node (lf 8523833403) (lf 130857453863016) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459918) (lf 864777994168942620) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302198343) (lf 1080959575597514798) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 91268860657676) (lf 1908841) (lf 1908841)) (lf 1157564759124410608)) (node (node (lf 7315218469) (lf 1144019866924613660) (lf 7315218469) (lf 7315218469)) (node (lf 130305886871693) (lf 1144030862041055290) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897103) (lf 17181081620) (lf 62129856897103) (lf 62129856897103)) (lf 3375433))) (node (node (node (lf 11208351879) (lf 113254932439068) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319574692) (lf 1134993975837933598) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974931) (lf 9372026969911710318676) (lf 974931) (lf 974931)) (node (lf 136905641205973) (lf 8560136020396645777450) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9530605704) (lf 105559559266368) (lf 9530605704) (lf 9530605704)) (node (lf 34638576082975) (lf 9150449844055423057960) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 1062965524495695952) (lf 1040479) (lf 1040479)) (node (lf 139105067245805) (lf 1098981670956531768) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 125356406538405) (lf 927833887449874460) (lf 125356406538405) (lf 125356406538405)) (node (lf 99135164195684672269221896) (lf 7379562419573154644020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 1044912086343680012) (lf 136904835899593) (lf 136904835899593)) (lf 3391773)) (node (node (lf 61026049810447) (lf 954876376337989660) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806795) (lf 7600977398250670227520) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485231) (lf 93469494558756) (lf 140203773485231) (lf 140203773485231)) (lf 3457359))) (node (node (node (lf 11342520453) (lf 954870333990141982) (lf 11342520453) (lf 11342520453)) (node (lf 1405189058732695604) (lf 9150485867354883948574) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8120901717) (lf 1062965519932293132) (lf 8120901717) (lf 8120901717)) (node (lf 8523800691) (lf 134152364916786) (lf 8523800691) (lf 8523800691))) (node (node (lf 117110136283283) (lf 954875284275494988) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356260921) (lf 7084360467899201519662) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925315) (lf 6936741458422261956616) (lf 1925315) (lf 1925315)) (node (lf 9445872513899808129212) (lf 8560226102284798001212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31338833174565) (lf 1116988373152940060) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 1080962874132398132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1153055654421626892) (lf 15906726091) (lf 15906726091)) (lf 3457325)) (node (node (lf 131404458745999) (lf 1135039055815114780) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 9298113881832055013440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 801730897383931940) (lf 62129722695761) (lf 62129722695761)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 64325524299827) (lf 7379481342685233922078) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 1080973869248675912) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011597586640) (lf 93469628776486) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7453250302387237781643) (lf 1080971124630487086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094124061) (lf 9371900839435329765406) (lf 4094124061) (lf 4094124061)) (node (lf 2056413) (lf 12617146428) (lf 2056413) (lf 2056413)) (node (lf 141303956283625) (lf 130854635290686) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 138551552344160) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 9371810776238875213870) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1153052355618258952) (lf 7047274535) (lf 7047274535)) (node (lf 9445881518900173848766) (lf 1153051260133146692) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127554691563656) (lf 131948912001052) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535388872717) (lf 1144024264971190330) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 765693304271880212) (lf 139104396091621) (lf 139104396091621)) (lf 3326269))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593222676) (lf 8855247890182446678046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330671253) (lf 954876377143345230) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329300565) (lf 127554758180906) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13892837519) (lf 116561319460922) (lf 13892837519) (lf 13892837519)) (node (lf 138551351550132) (lf 9371729708147047514152) (lf 138551351550132) (lf 138551351550132)) (node (lf 6241820749) (lf 127558314950712) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 134156257230956) (lf 17114816755) (lf 17114816755))) (node (node (lf 6509813789) (lf 954849988058529820) (lf 6509813789) (lf 6509813789)) (node (lf 15503794375) (lf 9298239972726016966702) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 8707628891700623392780) (lf 66527500509225) (lf 66527500509225)) (lf 1157563659344281792)) (node (node (lf 4093943821) (lf 109957605818396) (lf 4093943821) (lf 4093943821)) (node (lf 130306155323533) (lf 139646433230906) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856700463) (lf 846758097833099284) (lf 62129856700463) (lf 62129856700463)) (lf 3490121))) (node (node (node (lf 1122313) (lf 13087014940) (lf 1122313) (lf 1122313)) (node (lf 12819259559) (lf 7600923336363444011038) (lf 12819259559) (lf 12819259559)) (node (lf 1827033) (lf 1135039055815114848) (lf 1827033) (lf 1827033)) (node (lf 139104664461493) (lf 8781505956480817807402) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13959807112) (lf 1116999922857476160) (lf 13959807112) (lf 13959807112)) (node (lf 12953575599) (lf 7822338313941447966760) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 140753327874156) (lf 1826975) (lf 1826975)) (node (lf 141304224719069) (lf 140750642249784) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1368103) (lf 1116985074618007580) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 864790090944610356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803241) (lf 7231970430594467725324) (lf 136905372803241) (lf 136905372803241)) (lf 3522845)) (node (node (lf 61027123585039) (lf 1135020364117164060) (lf 61027123585039) (lf 61027123585039)) (node (lf 100948774286038799349235726) (lf 9150503900445091135552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407143362735) (lf 1153014974101405732) (lf 131407143362735) (lf 131407143362735)) (lf 3424597))) (node (node (node (lf 1384585) (lf 1135014319085289502) (lf 1384585) (lf 1384585)) (node (lf 67624059232307) (lf 7822338308443889827870) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 14161182740) (lf 14564368585) (lf 14564368585)) (node (lf 16712130791) (lf 13959299128) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 1135019269370642508) (lf 117110136283269) (lf 117110136283269)) (node (lf 1441187619047702584) (lf 918829986595946542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 107761266884616) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 1153035866433257532) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57728185999399) (lf 864790088797028380) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 9150666023434607001652) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 127552879132686) (lf 16040943787) (lf 16040943787)) (lf 3506479)) (node (node (lf 1071961176664227982) (lf 1144052852273938460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 1135012667535917120) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657386792662138960) (lf 1044925280483213348) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 33538930286629) (lf 783713203023888414) (lf 33538930286629) (lf 33538930286629)) (node (lf 1745107) (lf 9150666034429723279432) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758472331) (lf 107214463778868) (lf 13758472331) (lf 13758472331)) (node (lf 35738221977629) (lf 1144001175227203614) (lf 35738221977629) (lf 35738221977629)) (node (lf 1728715) (lf 14161576004) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284712) (lf 127556503011396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537050976269) (lf 1144046259834699888) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377247941) (lf 918829987938271278) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 81373255860236) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002305) (lf 1153049061915164752) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 129204361715851) (lf 900825483422728220) (lf 129204361715851) (lf 129204361715851)) (node (lf 100344237589254090412032012) (lf 113256140750906) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 97866467393556) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 107212987154460) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 864777994169171998) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 1135020364117311566) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 17181261866) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 139651063988282) (lf 96217938911367) (lf 96217938911367)) (node (lf 138551351550132) (lf 9150395800859894513704) (lf 138551351550132) (lf 138551351550132)) (node (lf 6241755165) (lf 950373883201585212) (lf 6241755165) (lf 6241755165)) (node (lf 68727329366077) (lf 17181868148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 1134993975837704220) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 918833285130829876) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404873) (lf 104463000387596) (lf 132506789404873) (lf 132506789404873)) (lf 3178761)) (node (node (lf 1351139265865924620) (lf 1144024264971190300) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 130306960629901) (lf 7527172407557188288576) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090799) (lf 8707800032884510294036) (lf 132507192090799) (lf 132507192090799)) (lf 3391821))) (node (node (node (lf 9740205152082650513412) (lf 139651063988252) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16510337202) (lf 9150449838557864919070) (lf 16510337202) (lf 16510337202)) (node (lf 2023635) (lf 1144052852273938528) (lf 2023635) (lf 2023635)) (node (lf 9298276040563618513076) (lf 1153035865225297962) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013756563) (lf 927851487487967304) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117039) (lf 9371873823335123632168) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581)) (node (lf 141304224522429) (lf 140753058463800) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11342766215) (lf 95661404307484) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 9371810779537410097204) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 1153024868095590412) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490079)) (node (node (lf 96218744414351) (lf 1117009263874179100) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 927847082797678656) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855513644349823500462) (lf 104464611000356) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067))) (node (node (node (lf 1138699) (lf 927848736896958504) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550665754) (lf 9298077834343338311710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777865) (lf 14161313828) (lf 1777865) (lf 1777865)) (node (lf 17114783975) (lf 16375513144) (lf 17114783975) (lf 17114783975))) (node (node (lf 14496727176) (lf 1117005970372755534) (lf 14496727176) (lf 14496727176)) (node (lf 17181450430) (lf 1080959575597203502) (lf 17181450430) (lf 17181450430)) (node (lf 7852564549) (lf 17180983304) (lf 7852564549) (lf 7852564549)) (node (lf 115457101795695841518534718) (lf 1153051259596275772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112224777) (lf 954862082686615580) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 927847081589604410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 140747018272782) (lf 1941613) (lf 1941613)) (lf 3506485)) (node (node (lf 12148170899) (lf 7084306415907579953182) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 9372026958916594040896) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 7674692301558441803812) (lf 132507192107217) (lf 132507192107217)) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 9371729702649489375262) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 9150539935839179931724) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7674692302657953431590) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 107214464090164) (lf 43433863667727) (lf 43433863667727)) (node (lf 68723839311901) (lf 9298275992726942973982) (lf 68723839311901) (lf 68723839311901)) (node (lf 1663131) (lf 15838576735) (lf 1663131) (lf 1663131)) (node (lf 1153058410180968664) (lf 129756331606096) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 86441664369572064459407374) (lf 756691601501437980) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 9298086850338686091310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 6936714439023520940044) (lf 16040911015) (lf 16040911015)) (node (lf 141304224751857) (lf 1153052362060709992) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15704875146) (lf 105559559241756) (lf 15704875146) (lf 15704875146)) (node (lf 100344827939109294114897932) (lf 116554675683386) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 127553281785876) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 13086703644) (lf 2617368583) (lf 2617368583)) (node (lf 134702859460773) (lf 954849988058759198) (lf 134702859460773) (lf 134702859460773)) (node (lf 729171) (lf 1135023662652194900) (lf 729171) (lf 729171)) (node (lf 134706483601589) (lf 1098971775351849002) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9597722761) (lf 927847081589628992) (lf 9597722761) (lf 9597722761)) (node (lf 69823350956091) (lf 1144006672785031208) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353229) (lf 140751649865788) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 9003056040948131495986) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517145063557) (lf 92362869375004) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 1080962874132086836) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 129751768203276) (lf 128108608430249) (lf 128108608430249)) (lf 3293449)) (node (node (lf 25841409253391) (lf 1080976068271767580) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 8855337980866691924032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735759) (lf 1153055654958497812) (lf 140203907735759) (lf 140203907735759)) (lf 3539277))) (node (node (node (lf 11342520455) (lf 878307491057238046) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023605) (lf 7600959365160463040542) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568621060294) (lf 14161117196) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 9298276040562678857908) (lf 104465550524466) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46731190509573) (lf 1117002671837872200) (lf 46731190509573) (lf 46731190509573)) (node (lf 17114325151) (lf 1134999473396383784) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (node (lf 139104127525053) (lf 1153025970828460092) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503581351) (lf 927837185984806940) (lf 15503581351) (lf 15503581351)) (node (lf 128107668971721) (lf 918833286473154612) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052578913616040) (lf 8707800028486463782924) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424553)) (node (node (lf 131403384971407) (lf 136347495694364) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 9371873836529263165504) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 129753378816036) (lf 1974385) (lf 1974385)) (lf 3375457))) (node (node (node (lf 10403029131) (lf 1144021519011135528) (lf 10403029131) (lf 10403029131)) (node (lf 1548349) (lf 8855364983772758523934) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 1004406082002976804) (lf 761883) (lf 761883)) (node (lf 66528306077753) (lf 114361826410556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 7379562416274619760686) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 7231970428395444469768) (lf 15638241445) (lf 15638241445)) (node (lf 141304358953199) (lf 8781587032269226901566) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 92919941079177) (lf 1135006070465789980) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 1116998268757737530) (lf 15772278987) (lf 15772278987)) (node (lf 62129722662989) (lf 90169885884436) (lf 62129722662989) (lf 62129722662989)) (lf 3227961)) (node (node (lf 133052988022930) (lf 756691605259616286) (lf 133052988022930) (lf 133052988022930)) (node (lf 62128917192777) (lf 7600977402648716738632) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 1153024869706203172) (lf 132507057856721) (lf 132507057856721)) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 64325255864371) (lf 6641611579735509680158) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948559) (lf 8855365006862502707272) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587536) (lf 1153049058962374692) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624270987) (lf 927848737299611694) (lf 13624270987) (lf 13624270987)) (node (lf 4094124085) (lf 8855392005370522796062) (lf 4094124085) (lf 4094124085)) (node (lf 1827037) (lf 14966669354) (lf 1827037) (lf 1827037)) (node (lf 13872496542763149099064) (lf 17181409340) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671579283) (lf 136347495694371) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 8855301942174068244526) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8707745983091911983112) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099734106334) (lf 1153035866970128452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127554691580068) (lf 113254932627484) (lf 127554691580068) (lf 127554691580068)) (node (lf 42336231399437) (lf 109957605818426) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 1153011674492731412) (lf 139104396091627) (lf 139104396091627)) (lf 3473723))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 7600869293167915466782) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 1135019264605683788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867061) (lf 104465013653546) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 107215269134394) (lf 11745222791) (lf 11745222791)) (node (lf 95509714830349899919687708) (lf 7600842277067709333544) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 6510321741) (lf 2097363) (lf 6510321741) (lf 6510321741)) (node (lf 17114833147) (lf 134155988795496) (lf 17114833147) (lf 17114833147))) (node (node (lf 122058542669966) (lf 900806791724777500) (lf 122058542669966) (lf 122058542669966)) (node (lf 6912811079) (lf 1116988373153349678) (lf 6912811079) (lf 6912811079)) (node (lf 66528037642313) (lf 93467883945996) (lf 66528037642313) (lf 66528037642313)) (lf 1157564759124410560)) (node (node (lf 4093992973) (lf 918844280247222300) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323589) (lf 131948912312378) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856897071) (lf 801722101290909716) (lf 62129856897071) (lf 62129856897071)) (lf 3408201))) (node (node (node (lf 13355835527) (lf 113254932701212) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675319574676) (lf 1144001175226892318) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974919) (lf 9372062998708729348180) (lf 974919) (lf 974919)) (node (lf 136905641205941) (lf 8707709972986590625834) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 114358739894408) (lf 107215269396544) (lf 114358739894408) (lf 114358739894408)) (node (lf 69823216705583) (lf 9371810772940340330536) (lf 69823216705583) (lf 69823216705583)) (node (lf 778271) (lf 1071984269629177960) (lf 778271) (lf 778271)) (node (lf 139105067245757) (lf 140750105313336) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125355601207428) (lf 954855485616750620) (lf 125355601207428) (lf 125355601207428)) (node (lf 99135754491495030974873608) (lf 7527136372163099492404) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136904835899561) (lf 1062926485121597452) (lf 136904835899561) (lf 136904835899561)) (lf 3440925)) (node (node (lf 34637770711055) (lf 113256140750876) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 7822338327135587500096) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407411798191) (lf 6936741473815424745508) (lf 131407411798191) (lf 131407411798191)) (lf 3490127))) (node (node (node (lf 13490004101) (lf 107212987695134) (lf 13490004101) (lf 13490004101)) (node (lf 1405189058262892584) (lf 9298059819944828796958) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6510288969) (lf 1098994316951322636) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 17181327410) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925125) (lf 112163273048140) (lf 12147925125) (lf 12147925125)) (node (lf 4362592317) (lf 810743596881182766) (lf 4362592317) (lf 4362592317)) (node (lf 1990851) (lf 7231889363602151653384) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 8707800054874742849596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 22542605918217) (lf 1135002771930857500) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 1116991671688233012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 8781415869095107444750) (lf 15906726059) (lf 15906726059)) (lf 3506477)) (node (node (lf 1071961176664260774) (lf 1144046255204073500) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092016033906830) (lf 9371900858127027437632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 6936777502612443775012) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 29140480991253) (lf 7527055295275178770462) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 1117002666804510792) (lf 16174948553) (lf 16174948553)) (node (lf 7852679219) (lf 11140530214) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 1116999921649516590) (lf 1155085) (lf 1155085)) (node (lf 8389107771) (lf 1080950779504492574) (lf 8389107771) (lf 8389107771)) (node (lf 1810587) (lf 14161510460) (lf 1810587) (lf 1810587)) (node (lf 141303956283609) (lf 134153170223166) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946329101) (lf 139651063988320) (lf 1946329101) (lf 1946329101)) (node (lf 112713432342661) (lf 900815589428756526) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1153055654153191432) (lf 7449927719) (lf 7449927719)) (node (lf 9408965512754617893054) (lf 1153052359644790852) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400875) (lf 136347495383068) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 954875276826345530) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 7010528441314304147476) (lf 132507057823949) (lf 132507057823949)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 103915996995749) (lf 9150395795362336374814) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206549) (lf 8855392031758801862734) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 129753781469226) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 13087014970) (lf 13892968591) (lf 13892968591)) (node (lf 138551351550132) (lf 7379508369780556333096) (lf 138551351550132) (lf 138551351550132)) (node (lf 8389369941) (lf 17181696056) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 17181802604) (lf 17114816747) (lf 17114816747))) (node (node (lf 6510092319) (lf 86867861291036) (lf 6510092319) (lf 6510092319)) (node (lf 13490512007) (lf 9372080992216517935150) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487591464) (lf 97865930522636) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293443)) (node (node (lf 7315365925) (lf 1080973869248479260) (lf 7315365925) (lf 7315365925)) (node (lf 130306960629957) (lf 1135039055815114810) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 1098959680723943444) (lf 69826438324271) (lf 69826438324271)) (lf 3244363))) (node (node (node (lf 40134925950983) (lf 131954482479132) (lf 40134925950983) (lf 40134925950983)) (node (lf 16577454259) (lf 7822284265248361283614) (lf 16577454259) (lf 16577454259)) (node (lf 1777863) (lf 1144046255204073568) (lf 1777863) (lf 1777863)) (node (lf 139104664330421) (lf 1153025969620500522) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13959790728) (lf 1135014321366990912) (lf 13959790728) (lf 13959790728)) (node (lf 12953575583) (lf 918826689403387944) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 140753462091886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719037) (lf 1044949469739221048) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10846892702916925472774) (lf 1134999473395925020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912455614661) (lf 8855301945472603127860) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 7674692288364302270476) (lf 132506789159081) (lf 132506789159081)) (lf 3359007)) (node (node (lf 11142328850567594852390) (lf 1144027563506122780) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100949364644900102929465358) (lf 9298077853035035983936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 97867541135396) (lf 140203773255855) (lf 140203773255855)) (lf 3473749))) (node (node (node (lf 1646729) (lf 1144021518340046878) (lf 1646729) (lf 1646729)) (node (lf 34638576115755) (lf 918821191845249054) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 950362885400789012) (lf 16711885013) (lf 16711885013)) (node (lf 2040055) (lf 15570108472) (lf 2040055) (lf 2040055))) (node (node (lf 954862087049461892) (lf 1144026468625399884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 141300197744829) (lf 927837185984905262) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047258181) (lf 114358336749576) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 8781695117560772362300) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241161) (lf 900818886352863260) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 9298239976024551850036) (lf 7181279307) (lf 7181279307)) (node (lf 16846250155) (lf 129751902421006) (lf 16846250155) (lf 16846250155)) (lf 3162419)) (node (node (lf 1466419) (lf 6420223629252828135454) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1144019866924875840) (lf 62127843434573) (lf 62127843434573)) (node (lf 1657386792527921232) (lf 1098968476816965668) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3309923)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 33538930286613) (lf 8855220868584682405918) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 8855365009061525962828) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472325) (lf 878307492533633076) (lf 13758472325) (lf 13758472325)) (node (lf 68723839311925) (lf 9150666011339979096094) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056403) (lf 15571083368) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284696) (lf 129755526299716) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663780156267462668) (lf 1135043458626453624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 9150503890549486485550) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1153002877862707212) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969585) (lf 1153051260938453072) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11678343306) (lf 918839882200645660) (lf 11678343306) (lf 11678343306)) (node (lf 100344827885064449117683724) (lf 1080977167783411770) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135039063399416036) (lf 9932570644) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473729))) (node (node (node (lf 7231862348606289805445) (lf 107213658325020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 900806791725006878) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 1144027563506270286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320629) (lf 801734195918815274) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113810124955783) (lf 900827140743299136) (lf 113810124955783) (lf 113810124955783)) (node (lf 1564735) (lf 864783491727310888) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1062965523153518652) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 846774590507515954) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 1144001175226662940) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 927840484519788596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 107761535320076) (lf 132506789404841) (lf 132506789404841)) (lf 3211529)) (node (node (lf 1351139265865875468) (lf 927853678659469340) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8707854109071898132676) (lf 7600959383852160712768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735783) (lf 9003056024455457079316) (lf 140203907735783) (lf 140203907735783)) (lf 3440973))) (node (node (node (lf 1188989886728839174) (lf 878297595452440606) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 16510238886) (lf 9298023791147809767454) (lf 16510238886) (lf 16510238886)) (node (lf 1827015) (lf 9298276037806919712880) (lf 1827015) (lf 1827015)) (node (lf 9298276040563618382004) (lf 9003056036550084984874) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 945853788618653843) (lf 954873085252239432) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 140200686117023) (lf 954855486422417448) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 738665109437841416) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 140753326932024) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503532199) (lf 864786790262095900) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 900818887963639860) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 8560172032700990390284) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244321)) (node (node (lf 131403384971431) (lf 1135023662652096540) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 8855365002464456196160) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762365821102) (lf 107763145932836) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3391835))) (node (node (node (lf 1006739467) (lf 107213658783784) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550600218) (lf 9371864810638310735902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2040025) (lf 14966620196) (lf 2040025) (lf 2040025)) (node (lf 2089207) (lf 2097208) (lf 2089207) (lf 2089207))) (node (node (lf 1769620) (lf 1135020368882270286) (lf 1769620) (lf 1769620)) (node (lf 17181450428) (lf 1116988373153038382) (lf 17181450428) (lf 17181450428)) (node (lf 15906709733) (lf 846751500763332616) (lf 15906709733) (lf 15906709733)) (node (lf 141304358985975) (lf 1153052359107919932) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 57728185999369) (lf 98962489376796) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893214411) (lf 954868679756480570) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930667) (lf 7674692289463813898254) (lf 68727060930667) (lf 68727060930667)) (lf 3522869)) (node (node (lf 16308936883) (lf 7379454321087469649950) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 9298276011418640646208) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 8560136017098110894116) (lf 141303419363561) (lf 141303419363561)) (lf 3375473)))) (node (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 810734798238023710) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 9298113888429124780108) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 8560136018197622521894) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671480971) (lf 1080971125033140276) (lf 10671480971) (lf 10671480971)) (node (lf 4094074909) (lf 9372062969021915398174) (lf 4094074909) (lf 4094074909)) (node (lf 2056347) (lf 15839518828) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 130855843250256) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 783713199668314140) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 954858784957300782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 7674584201973245181964) (lf 16577781927) (lf 16577781927)) (node (lf 141304224751809) (lf 1153055660595642472) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 128654538793098) (lf 1080969471201902620) (lf 128654538793098) (lf 128654538793098)) (node (lf 130306155323595) (lf 1080980466318344250) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399366860) (lf 129752305074196) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 107215269134364) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460757) (lf 86867861520414) (lf 134702859460757) (lf 134702859460757)) (node (lf 729159) (lf 1144030862041153620) (lf 729159) (lf 729159)) (node (lf 139104933028069) (lf 7010609518202224869418) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14026924173) (lf 927848738507571264) (lf 14026924173) (lf 14026924173)) (node (lf 35738356146207) (lf 7379562412976084877352) (lf 35738356146207) (lf 35738356146207)) (node (lf 138553297895628) (lf 1062965523690389572) (lf 138553297895628) (lf 138553297895628)) (node (lf 14020088509751603462204) (lf 1153051258925187122) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 125906229469349) (lf 864783491727163420) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 1116991671687921716) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 130851279847436) (lf 136905372803301) (lf 136905372803301)) (lf 3326217)) (node (node (lf 61026049810471) (lf 1117004865827602460) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 9150485886046581620800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 91270471270436) (lf 140203907735727) (lf 140203907735727)) (lf 3359055))) (node (node (node (lf 13490004103) (lf 900827138461597726) (lf 13490004103) (lf 13490004103)) (node (lf 66524279119913) (lf 7822320294045380313118) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 14966423564) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 127555295051826) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1135017070347386952) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551768223) (lf 1144006672785342504) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990887) (lf 6936723444023752441864) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 7674728343549600366652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503515783) (lf 954858784151683100) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 927840485727911988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960523) (lf 1153035863212032012) (lf 7449960523) (lf 7449960523)) (lf 3457321)) (node (node (lf 105015105872015) (lf 138546787385372) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 954868680561950784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 130852890460196) (lf 62129856946281) (lf 62129856946281)) (lf 3408225))) (node (node (node (lf 11476770955) (lf 107214061125678) (lf 11476770955) (lf 11476770955)) (node (lf 35738222026805) (lf 9150512888952648220702) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007691) (lf 1098994318561935396) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 127555966140476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080612379) (lf 1117009268907638868) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 7674692286165279014920) (lf 16443613413) (lf 16443613413)) (node (lf 141304358887615) (lf 9003056047545201262654) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128104447402149) (lf 1144013269854748700) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 1135012667535654970) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 6567779561946705330196) (lf 68727060930637) (lf 68727060930637)) (lf 3277113)) (node (node (lf 1482805) (lf 8855193846986918133790) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 7822338331533634011208) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419347153) (lf 9002893903664964468772) (lf 141303419347153) (lf 141303419347153)) (lf 3482023))))) (node (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 33538661834789) (lf 783713200473751582) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178579145) (lf 954873078608461896) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837136) (lf 1153051257985663012) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11476885643) (lf 954870335063883822) (lf 11476885643) (lf 11476885643)) (node (lf 33539064504349) (lf 9150539910550412492830) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810643) (lf 1728568) (lf 1810643) (lf 1810643)) (node (lf 141303956300021) (lf 127556100358206) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10671579275) (lf 136347495694403) (lf 10671579275) (lf 10671579275)) (node (lf 55531042054213) (lf 9150449847353957941294) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 8560226073697495678984) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1044928033423917192) (lf 116553870163996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710733) (lf 1080973869248479290) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 93468420816916) (lf 132507057873101) (lf 132507057873101)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 7822230222052832739358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 1144026463994642508) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306045013) (lf 107763548586026) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706439) (lf 109964249595962) (lf 13892706439) (lf 13892706439)) (node (lf 139101174472885) (lf 783718700582027304) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389402717) (lf 2097375) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 17181769832) (lf 16980599027) (lf 16980599027))) (node (node (lf 999903581552459918) (lf 918821190502694940) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 6912860231) (lf 1135002771931267118) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642281) (lf 6936741460621285212172) (lf 66528037642281) (lf 66528037642281)) (lf 1157564759124345024)) (node (node (lf 7315365931) (lf 927851479636181020) (lf 7315365931) (lf 7315365931)) (node (lf 114912724033677) (lf 136347495694394) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 6936777493816350752788) (lf 69826572574799) (lf 69826572574799)) (lf 3424585))) (node (node (node (lf 13356032135) (lf 113262784528412) (lf 13356032135) (lf 13356032135)) (node (lf 9002857884217955877012) (lf 7379562407478526738462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974871) (lf 9372081013107238862932) (lf 974871) (lf 974871)) (node (lf 136905641074869) (lf 9002857878166480322602) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114358739894408) (lf 1080971125838446656) (lf 114358739894408) (lf 114358739894408)) (node (lf 69823216705567) (lf 7527172394363048755240) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 140753059438696) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 1044939574134423608) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1026919682362613892) (lf 92365419511836) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527523827993837576) (lf 7600923348458071916596) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108474212521) (lf 140746884055052) (lf 128108474212521) (lf 128108474212521)) (lf 3473693)) (node (node (lf 61027123585063) (lf 1080977167783411740) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197556239) (lf 918839883542921280) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 7674611236765148987428) (lf 140203773452495) (lf 140203773452495)) (lf 3375445))) (node (node (node (lf 11342520453) (lf 1080971123556745246) (lf 11342520453) (lf 11342520453)) (node (lf 33539064487979) (lf 9371846796239801221150) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 14966439950) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 12616958008) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408773) (lf 1080976073842098252) (lf 14295408773) (lf 14295408773)) (node (lf 4362592313) (lf 864786790262194222) (lf 4362592313) (lf 4362592313)) (node (lf 1089999768121016514) (lf 9127264264) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 9445872510601273245884) (lf 8781587031169715273788) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 57727112241189) (lf 1144009971319816220) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 1135006070466150452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 9529917454) (lf 16846282987) (lf 16846282987)) (lf 3359023)) (node (node (lf 1071952929991475342) (lf 1135043453861691420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1080969471202164800) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171752) (lf 9002812838871671652388) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 64324987412517) (lf 7600842271570151194654) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080978823360118984) (lf 1135017065582428232) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16577896691) (lf 103365233573926) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167620109) (lf 1135014320159031342) (lf 5167620109) (lf 5167620109)) (node (lf 68723570860061) (lf 1116979577060327454) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056415) (lf 14966816828) (lf 2056415) (lf 2056415)) (node (lf 141303956185305) (lf 17181425726) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4093878293) (lf 1117024662070427760) (lf 4093878293) (lf 4093878293)) (node (lf 125908377215173) (lf 9150485876150976970798) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002361) (lf 1153055658179723332) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3959808043) (lf 138546787074076) (lf 3959808043) (lf 3959808043)) (node (lf 59928551661581) (lf 112156629106746) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 8707628896098669903892) (lf 139104396091597) (lf 139104396091597)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 103915996995733) (lf 9297969747952281223198) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704470204565) (lf 9371900865823608832078) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389300) (lf 130853293113386) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 96217938911371) (lf 136352529055802) (lf 96217938911371) (lf 96217938911371)) (node (lf 16913006781) (lf 810740298346299432) (lf 16913006781) (lf 16913006781)) (node (lf 6241820701) (lf 950367286131720252) (lf 6241820701) (lf 6241820701)) (node (lf 1144052860663513322) (lf 134156391448686) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 6510092317) (lf 1080950779503951900) (lf 6510092317) (lf 6510092317)) (node (lf 15503843527) (lf 864790088797077556) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205353373736) (lf 9395699724) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3350935)) (node (node (lf 7315169293) (lf 1117002666804314140) (lf 7315169293) (lf 7315169293)) (node (lf 121509793800333) (lf 1135043453861691450) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438094895) (lf 140747420925972) (lf 69826438094895) (lf 69826438094895)) (lf 3293515))) (node (node (node (lf 1188972292462395396) (lf 136352529055772) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16577454247) (lf 864777996316704798) (lf 16577454247) (lf 16577454247)) (node (lf 2023641) (lf 1135043453861691488) (lf 2023641) (lf 2023641)) (node (lf 134705544077493) (lf 8560226092389193351210) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10403094675) (lf 1144021520621748288) (lf 10403094675) (lf 10403094675)) (node (lf 17114341567) (lf 927833888658145320) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 140753864745076) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 1062963868517138488) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811084653856798556166) (lf 1144006672784883740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 9150449850652492824628) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 8560136003903971360780) (lf 136904835670185) (lf 136904835670185)) (lf 3408159)) (node (node (lf 11142328850567594852366) (lf 116554675683356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929432590) (lf 9371864829330008408128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 11006312484) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3490133))) (node (node (node (lf 13490266249) (lf 900827139132686376) (lf 13490266249) (lf 13490266249)) (node (lf 94902964506261946789871642) (lf 8855355976573503766558) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777877) (lf 1062965520469164052) (lf 1777877) (lf 1777877)) (node (lf 17114783987) (lf 15838576696) (lf 17114783987) (lf 17114783987))) (node (node (lf 14563844233) (lf 954876383787122766) (lf 14563844233) (lf 14563844233)) (node (lf 12953567420) (lf 954858784151781422) (lf 12953567420) (lf 12953567420)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 1153049060572987452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31338833158153) (lf 918833285130780700) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181295691) (lf 900825483422728250) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 936826793187803150) (lf 15772246187) (lf 15772246187)) (lf 3326259)) (node (node (lf 32439150206995) (lf 6641584558137745408030) (lf 32439150206995) (lf 32439150206995)) (node (lf 53331750412361) (lf 9150666030031676768320) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107241) (lf 140748494667812) (lf 132507192107241) (lf 132507192107241)) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 64325524332597) (lf 9150368773764572102686) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990867) (lf 954875277631717452) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 846767993437749286) (lf 16846315699) (lf 16846315699))) (node (node (lf 112159649513604) (lf 927848737702264884) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362575901) (lf 9298239963929923944478) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 15838576723) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933528) (lf 17181474884) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302559) (lf 1144050657881211000) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 7822347324439237607470) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 6272631652368769122316) (lf 16577847527) (lf 16577847527)) (node (lf 141304358969537) (lf 1153052360450097232) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15704899755) (lf 927847081589604380) (lf 15704899755) (lf 15704899755)) (node (lf 100344827939109294114947084) (lf 1135020364117164090) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152652) (lf 103364025614356) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 107214061027356) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573461) (lf 918821190502924318) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 1080980466318442580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 9002812842170206535722) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113811198828687) (lf 918841539252813888) (lf 113811198828687) (lf 113811198828687)) (node (lf 35738356244527) (lf 900812289283145768) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 1098994320172548156) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347516) (lf 1098976173398360114) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 783718697226534940) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 954862082686664756) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 114358605185036) (lf 136904835915977) (lf 136904835915977)) (lf 3227913)) (node (node (lf 1433647) (lf 954875276826345500) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 7822320312737077985344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192058063) (lf 1153049057888632852) (lf 132507192058063) (lf 132507192058063)) (lf 3457357))) (node (node (node (lf 1188989886728839172) (lf 878300893987373086) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 16510337190) (lf 9371810767442782191646) (lf 16510337190) (lf 16510337190)) (node (lf 2023647) (lf 14966390792) (lf 2023647) (lf 2023647)) (node (lf 9150688575524852891828) (lf 1153051258388316202) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1220629) (lf 109964249792584) (lf 1220629) (lf 1220629)) (node (lf 12819226783) (lf 1080956277062631464) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 6936714436824497684488) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 140753863868472) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127004935774343) (lf 900815587817930780) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906181) (lf 8855337974269622157364) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 8707745985290935238668) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162407)) (node (node (lf 105015105904783) (lf 1144030862041055260) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 9150512907644345892928) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762097385646) (lf 114360215797796) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490139))) (node (node (node (lf 5033287691) (lf 1116999921246863400) (lf 5033287691) (lf 5033287691)) (node (lf 94905178115550791936065562) (lf 7822347315643144585246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 761931) (lf 950357388916310052) (lf 761931) (lf 761931)) (node (lf 2023655) (lf 104466221613116) (lf 2023655) (lf 2023655))) (node (node (lf 14496727176) (lf 1144027568137027662) (lf 14496727176) (lf 14496727176)) (node (lf 1597507) (lf 1135002771930955822) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1044909887320424456) (lf 16443580645) (lf 16443580645)) (node (lf 141304358985967) (lf 1153055657642852412) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10920940896786378440712) (lf 1080962874132037660) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15772262603) (lf 105559559241786) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712141) (lf 9003056021156922195982) (lf 62129722712141) (lf 62129722712141)) (lf 3178809)) (node (node (lf 133602810945683) (lf 7527028273677414498334) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843418185) (lf 9372062987713613070400) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363537) (lf 8707709969688055742500) (lf 141303419363537) (lf 141303419363537)) (lf 3408241)))) (node (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 33538661720085) (lf 7084360459103108497438) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 9371900864724097204300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 97867943788586) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 1116999922052169780) (lf 11745222795) (lf 11745222795)) (node (lf 8389107765) (lf 9372080983420424912926) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 15973638254) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 17181573200) (lf 8523849851) (lf 8523849851))) (node (node (lf 122056462254222) (lf 810734797835190300) (lf 122056462254222) (lf 122056462254222)) (node (lf 8412670172895966150788) (lf 8855392014166615818286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8707601870102859120652) (lf 15503777959) (lf 15503777959)) (node (lf 141304224686273) (lf 1153055660864077932) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 4093992997) (lf 1116998268757737500) (lf 4093992997) (lf 4093992997)) (node (lf 130305886871749) (lf 1117009263874179130) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 130851816718356) (lf 1957999) (lf 1957999)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 109964249595932) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 1080950779504181278) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 9150666041026793046100) (lf 974937) (lf 974937)) (node (lf 139104933028053) (lf 7231970447087142141994) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14026924169) (lf 954870336271843392) (lf 14026924169) (lf 14026924169)) (node (lf 69823350956079) (lf 864783493874843688) (lf 69823350956079) (lf 69823350956079)) (node (lf 794719) (lf 1098994320709419076) (lf 794719) (lf 794719)) (node (lf 141304224768237) (lf 855787287454646328) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125905424130181) (lf 900812289282998300) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874249) (lf 1135006070465839156) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 134149814779916) (lf 132506789388489) (lf 132506789388489)) (lf 3244301)) (node (node (lf 34637770743823) (lf 1135019264605519900) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 9298059838636526469184) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191861423) (lf 6936723459416915230756) (lf 132507191861423) (lf 132507191861423)) (lf 3408207))) (node (node (node (lf 13490004103) (lf 918841536971112478) (lf 13490004103) (lf 13490004103)) (node (lf 66524816023593) (lf 900806793335734302) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 950362884863918092) (lf 6510288981) (lf 6510288981)) (node (lf 8121147507) (lf 129754318340146) (lf 8121147507) (lf 8121147507))) (node (node (lf 12147925139) (lf 1144024269602144328) (lf 12147925139) (lf 12147925139)) (node (lf 1144019871287591070) (lf 9372026945722454507560) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131196) (lf 8560172059089269456956) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1035923583082487942) (lf 95663954444316) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7969930299079227113608) (lf 954862083492184116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 1153049057351761932) (lf 16040960235) (lf 16040960235)) (lf 3375405)) (node (node (lf 131404458746023) (lf 139646433230876) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 8855392024062220468288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 134151425392676) (lf 62129856946257) (lf 62129856946257)) (lf 3440993))) (node (node (node (lf 13624254603) (lf 878307492130979886) (lf 13624254603) (lf 13624254603)) (node (lf 4362575931) (lf 9298086841542593069086) (lf 4362575931) (lf 4362575931)) (node (lf 614427) (lf 140752454975524) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 129754989428796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 1135023667417153620) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 7600923345159537033262) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8560136001704948105224) (lf 15906676933) (lf 15906676933)) (node (lf 140204578889919) (lf 1153052359242137662) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 128104447402121) (lf 105557411708956) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 1144019866924613690) (lf 15772246155) (lf 15772246155)) (node (lf 8389533805) (lf 738671706507608084) (lf 8389533805) (lf 8389533805)) (lf 3359035)) (node (node (lf 33538930286643) (lf 9150341752166807830558) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178595533) (lf 918844281589432392) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419314385) (lf 8560226089090658467876) (lf 141303419314385) (lf 141303419314385)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p38249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c3fc503d88da40f2860c70f217f19a434a472d848642dc122400380061f6439650578c9a415a21ac413097210d285ec06d2177103406550b98822035c21150b7805e051285ac47300da03340658079012e00a407950b38fca1f3a3dec8250f7942c626186610b5217ac37890030fe942b626490aca07b104c81e50af8822118c06e8629095e108a810c41320413f462098fd0a15b1c442de87088ff71ff43fd50ab8976163c36e5045893e1b74822858f070142a633585310d2110c61878430a14f01f469750a589921c3c3348706a07b18fc81e5057882612e482b509f8996047c07c80f5013a427a79cce1302ea3ce2851c71b2001428625d86e2a13f037c83b509d90561da63fe8768a137104c82b508d8d02205e8468816a1333ffc3c85097852a399a075d0790d01038e07580e30031425625c86e4a1270dd424f50918ae61b92847c5bd0e55423640c8806a1171d243f2881ea1131a84312908785121ae2842d04b0cf9417e33a905ea10711bc07a505f89921c4c82f50818822188c211507f814a032a80cc099203141f62468485024141ee0368f46a0f314b4403507780c2016400c50758e3e0bd2839c25b20e318a4340506f81f203d40119040a0db19847f7506b90321e02834c411060a107a2e1c5c320c9419e8018804a0cb19bc33984e6886b11bc21a47978f321e5a831c82b0f871ff43e150618b1e102c1dd505f8d4a1c1a82ec6250d01416e15382f4a0b3118c25a84110c461ae40878422a0af03a421a505588d21494341500d89860b24806505388ca0fec2664f3f81563cfa828c5150aa9413e7938018a09b10141f1504b888a0d22824c66d0d29411e29e84e7208b161435486dca08713ec0a1504189960b3481f803d024940fe26582cd20163f4c08280188773104422f84cd08420f9c18183b8a07b12e421a503b815a3cfa81cc0df003140de0368554a06b127437050338cd6199c27350319032205c35d4fdf9fbe208a817c4c905aa1c1c24e8120a05b1ab435584e6a057105c3558618a053070c740502781560f7a812c413096e10d2811c413086940861858430a03f10041ba83b6a03b13d42ca501b86d20ef280cc08d0185405e20984308fc71f943f14fe78a7a3f9a400c50f09ea200280ac5c30b92139a809c6350c8a139a808c6a105061ae2807c5b10b6a139a806c5a90ddd402e26582cd02414026083809d023d401e23885490d311f267f587c8a00b1f6c801c8251045400625d858f0dc53ffe40c88169ffb206c7f884229ff71f2c35c880b10353fe61a58ff78f923fd640c87a49fe711d407a4ff190161f2a7f7c4c30d3e3f6c3768fed902e3fae40c88269fd3143c3824f439e86205a7f3c669099214c427386ad0b621c127f2c4130c863d2c2734fe38c6218f427347538fca1d4a3a1c8190e853f863f187e5101d3f7e412878e9fbb19d41294fdb8d3e1ae27ecc6691faf191c7eac46d0d293f4e08381209fa312dc18584329f9f01f47e6c1d50bad3f2e28f851d08b53f262b585d09f8f19d43834fc589c2034c0fd4fc389b63f0601f815e9f7f00a404b4fbd89ea154a7ddc4f70aa53ee636b84fd0b353ede28d85d09f6b021c24f4fb388ea19a434b4fb18a06194a7d7c0d1046e3d727d6c49f1e4e0e8404b479f8fb21e7a7d5c0971f530e8c1d9849e9f4f0cac1b24fa5865a00627d1c46b08b53e8627b8554900317bc2aa472f967204ac4b4469b8e5e2002349c693089e1a6a7cfc55f0b293e7627081fa9f3715ac0cb4f998a0216527cbc07d03353e5603e8f6a9f2715b424f431f85fa0ec418f46e7805e08e40a4439f875a0e7c24f46df8dbe122c3734f9185fa0c7a7c7c04708b53e3628785549f1715940a28f89800e066a7c3c02b02813e16021815e8eaf20443ab4f838066141c0a347ef89a21cbc3f74f81805605227bfc02f1efb14140a44f7b85fe01141ed851906693de62b08563093d3dde2af85d09eeb139c00c815d09ce3dce33b82568edb1db440887769ee30bf4019850706353dbe37e87289edb0bf4019850706393dae2b2819a9ed303b47b3c46f01f13d9625b83b4877f0efc24483b89ec70de41dd479d88e60d9239fc73f10061e727b0c0330a0e05127afc56f0112066a7aec61303f53d6e282861303f6167600481488b33166426a859c8e9b20943a64f598a1e1542790c4f90aa1343627f86dc99f333e419e8f0e8a17343478e40398072142c0a74d0d9e3e17747904cf999f219ec6864f57889611240408085093d3d560418f538aca06727a8c80910161e4a2adc55b13ea298c2938a609e9f20343d4c7fd0f513d365108a2d0a4a28aa2adc55b13fe14944fe455b8a5214ac54a45598ab6134c2ac4f3d898e3cf21abc1d51e990d3e1ab834f08b53d362b585d2824f3cbc0938367820e00621b0c367089a0d827a5c5690ace127a7a4c47301ed3d1e23980f88a5f1f74296c8190f91133e29784cf0a593d16083808a9e8720643ee4f4186d60e4a3e2c37d07c91bfe264845b0dfe127a398c7310f893cfe263832906ea0ff41ef4f3d86520f8a79dc37507693ce666d8ce702d633ba2ebc56b033917562eb84db0ba93cde33a82de9e6b11d407c4f3381fe0a1c1394f31810e066a797c105024d3cb627b85509e5716242c884e69e530a5c13f89889e4f01ec03f849e9e4b1354791c02f0291) (ReplayFast.packedGroup 6 0x29c00c51d78a961a4a88fc31d09fe0eea059c71b223d02be05780b300313cee1ff8f3aa10b14ac84251d58e2a474e3348698a3a33fa42aa51cf80d603c28e6c70f0d4a472e3348704a39345c48e3c0d7238b012c07851c380d603e28e0c44d01e546fe04c83cea37b15142735171a1ca1f4c8b851bb8a0e3e428dcc7c30fc146de291867ca36b0c0c86551b38abe165a8d8c3030c36405a8d7c2db024146b618183929ff30c142558ff9219546ae0758422a353167c37551a7805a0c6a8d2d1030d69468e1e490630dd546868728348a33f19d416d8252a33b12641de519b8cea0b6c38651998d3e464633091908ea31f0c3a850b98c3642e28cbc5a90ddd465634f86eaa3271a5c2918348a323169c375518f804e00841df518d85ae44e28c5cf2b06ee0ed28c4c67103ea18628c3c47d0dd546164138fff2275460e34f91818cc21baa8bfc4dd0ca145f62e683e09fef3fdc20f517b8d4645e633086ec87b33d2c1ec8380a2ef0ca41ef50a9a15243b4370517586f20eda8b9c32307953c0e7818027063145c63118525210945be27e8594a2db01bc2a680cd01960d84016916b80f2025a8b4c02d012d459e34f86b48a5f14bc20f5165a0c60f221c8c30521960e448b1c7b70f9945162518629228945861e790630ddd457e865852d22bb1f7426650ff89560c1487f90caa2b70f242f291598e621ffa80cc3cb20320e5a7fac3411fea0e428abc66122ab1a7c376515389360f92861c4710a9e430c1b1515183e603528a7c5030635453683c841ea2970dd41ee465b86460f3a32ac65b09ae19528a4c36b0795451e2518623228b13342978422a28702641e5514185ae07aa135c26b0f41000e00187d6a27f19d4383513d89f20c6a89dc4b50d420a3c35c41eb82a207aa89cc15104ad44de0a98256a26b01f404b512fa25e19f2899c525069544c60198507029144be2228340a25b1494342512b8d4a1c12894d10d0e09449e1b583c8a20b08cc0be8254a203153c1b290c388b21a5a826c0310635411e1ba83dea03705441284fe7873a127a7f2c54f06c1209634f900c903304f409d8f90902719b434b48118b3e0f8a405c023004e10ca404c04108b5200e18990168ffb00bc21b47f38982406a1dcc4bf07711fb629890468fd718cc7f247e988de430a3f2c4752201049e26581268fb31c547f34799844644120f8c4c7209900e60b68038829b04cc0a64135826a07c20a7c133029d0c2617c8308879713041e544238822108a20fc411083d10962088424899b12fc26646ed89861bb208dc4c502351bbe26186ee8dd7130c37546f389861bca1e7c4c1079d0f2626083c8879b13041e647898f321e223bac7990ee9120e3f284828e931f943a447ab8fca1eaa39bc8030e6d1dee401877a8fab204c3ea479b90261e6a3dbc7fd0f6d1d8e3fe87628ebb1ff43ae475b90161d6a3e9c80b10111dc640587708f5f20643d747b390321eca3b0c8190ec11e8641287d28eff20943bf4767904a1d9a3c6c78d0f410dce3ec83728e771f6439d477d8fe61df2268c8110fd213423ebc7ed09a11f563f584d089071f5c24147d38fa6120a3d7c7d509050dce3d783728f5b1eb41b95053897e414a892c19709c20654891c01303f5408623584b720411bc626186f0886312e42184fe989923fa2869c47521a5437e23990dea15b1a948564fd389963f4a7adc2351eb50d5e28d83568f8b131c3e2431785fa0c5a18ec2fd0639186620b861881ab106406a4439882610e2219c413086510de209843687030c041c0431985fa0c6218dc2fd06350f7e26383de866b0bfc19a43e1898e0f821eec4c707b90f8e26383e287cb131c1f2470d89921c32382c4c90e091c262648708824b132c092411f8996047a090c4cb02411c1e26487068e17132438550a58d4a4292890c2cf20bd40ae337902a9e5f132c797511f8d2a1a4c8548667208d447635686ab0b6a3f9c8098692a2370b5c09151198656116a88bc30506854456194840306c9444e1ba83baa223402400c41238996048a887c2db20f910c6209864908613fa63398fe8a21b192431b900ea217161483251098a22155a883c4c70652116a882c21d044a37a2861c0f501f2038483b5009899640227fec35308b51f3e20e8ca28f9718b47fe47a7a1861e9a210c461082212d42be8305220a10843e787cb0fca202c40f87b50d7604441cd5105896a043c08686bb0736207c3dcc7e50f713ff620884b505423ff2881d0b3103d3fd67fa87b29ffb1ae406e8ffca20319a434a86990c6a3f9a87fcff7068143f604e80a3003143ee1b0835f09ee144c2a950f98cc21a7c25a82a10c4a423435c50f7900e19f287ac0e9210543ce1f790c49ea33d4417550f187f617aa877cfdf05d543b635486a709cd43ae20083b4a1d3123424e86e4a1cf1e4c872c80b0f4d43862c590e0a1c70aa475f474b8f321d2a870c58509cd437e03680f2a1bb1a9416e90aca1b718e4325900ea1b3198435182bb21af1a0c4028823904a130c41186eca1ab19b47f5c6410d291e067f58780a1a719b434c50d18c821a4a1b3c4cb0152032c08f805900c204141b3501b8bca0f242b9901aa19f13242dd86750e09409e26583290806409a82bc46f20ad3f1e26582db1f8d433604a8018a197104421050c986d60e5a863c3051e0d43161918348a187)) (q (ReplayFast.packedGroup 6 0x5c463a473f9d1a38c40e08eae812305cc673401f803e0c2439f8090a69f1e3439e4da5a69e369410f8de2a69f08241038d7ea69b1c747f5534b8b5e1bba9a4c32307de0f2a9a3c5ab07e60f3290cc8e30031304e23384651825305627192d32432173a602cc0518020fbc60a53458432080c6e64bfb87f20fcc1fd8bfa980b0fac1fa8c049d9f157c2c94db39b66380410c8ece9e8b11b425c863f202d16de2db832f07b902c60588f44a6870d6427c802706394cae23a80e9204a4cac21b516388c2458a9a0c4f509fa1a4299fc46507de133299ec0cf0102006299dc4652673129c26651978d46465a99bc2cd02494cd61f985a726661bac21f8445099a46e41e45333905620b43e187e3079210f4266533188de018407380f2a65f11941fd8822a65b34c46e881af1cfd15162a28696a65719b434b80f72653009c27c835906354c9e2b293258a02165a70cc5270a4a2b226e0c02b012d337e4268525107d336666f8deb1b8205a466c4cdf9c32058c0b78cde9c3333dc0b28e18a6471fec3f05321897212ec7c8531f89fe140c36f52f7935a149c49f515d87ea4572558c9490a4a24fa556cab10a4a2ab266dd2f702e6059c66d52f7a5ee334a98ecde10356350291ace7d1bb2067c7154e458ad648d26e4ce7d1a7206ac6ec4dc59b8a37cc0d08d4c9b8b06940cf8d1c9a53390469481ab1b8d349e6e48dc51a4e068c68d4dc5835237126e4cd511bee06847224d1f9a3e06940d58dc89a3f34ac0cf8d1ea637059c6e85319802a002c04b5317827a192c12153159212149446b5313804a4c462808144a61f4c3498788d907f22342987c3fb07ea239a986c90311ae0fc4478530b825628ea984c50502854c0609c9300a60f18a49805305831e38f26e2c1af1b894c0e2b58f969ccb07547cd4da39cca39d4102820304023acc6d18f7f1bc1343625c86491a1a405a136ce591cd209b47105301a15e03743e8877504554bfe0c78dc2a5fb04e412e8deea5f73cc424f5257a4ae1a0a97ccae5031e2ce297bc16d1b794bd6095898ca5e7387c72f81a31b994bc600980eca5df405c07652eda5da4bbc6f3821d1af94bbe10d82191b514bb675b8da5044a378a975d2970156174a974c50102854b9e01480eca5cb12cc0478114a5c712e42c586490db94b86384870b0ce640b296fc4a509994b7616a90fca5b712941fc84cca5b312941fa84cca5af00bc21c52d5805e00cc21952d389be138c2e952bb8dc64aec37052d18a6a16e430452cf88fa0f22966c4fd0ca54b2e206854d06c94b262068f70a58f0df400c52c587c2126c0914fd188d63f42961c56307014b062358364a57f136c2a852bd805200b421951658b5e0c8c1b591650de543f695190fca5771a948859128a1fb43f40924eff8b5e3bfa95cd0650e154ade04f80a500314ad6031805b00314ace0159260a5631a8435c45c38e0e170c384515d860a128c7a087b322b94abe19190ff06821e943d9810d1e814ab63518822a55712641da52a9876a126485552a78662029c1ef52a589c2195a93fc06f24fd4a8e0828120a5431034066529f820a035239dc73b0fe145b6206916ca53b041424f529b87d64a661b583cc88430fdc210528da51a36da590cc2f0b562c8294bc2d1252b02a40925293889e40ba948c2d102494a3e2de8602a51b043c777528b8d4215f435d528989c2165a3a8c09b0ea2046a8b1c4ab060a458a943c483103d4a160ca819b03b61dce356870c844f108c3b98226a507076c0ca52818b061aea93fc54d081a0d8293ec6250c462d7a93dd27b24fa388c0d58d24a4fb067c0d08d30a4f7374468c81a51b8549e60cf81a31cfd49de7418d3f034a38c293ac525216149ce04c811aa4e302b4065526f8de249b680284cca4d7144c288845a83c7078c1ef52698946108a933c3f71ff1078e0f183dca4cb41e4211523f89ee48fa931c19f1c65208e41184cca4c314040a4525f8156047a92ec3052195496e8818fdaa4b31f8c26652579fc2133292ac4630c4612b48d54773a1661dca929c0711e8d49462de870aa49f163c79d524d8d3e0b1c89d8fed0dd948a633692289047208c3ed524b8e921e1a924c4bb0b1e0ed2923d1b9079d44763348707223a1c2a922cfff0d71490e2d486f0a483020c00c523f89ea1b7a91ec0b707c916962ae85a50fad48ee34f87caa47315947cc47518ea20f3a91bc6a3058a1bb291ac07d033148ce2df83ff07c148c68078704a45f0c0424f522d8f7a196a915c5050ca148a63909006a44f16ec1ee52258c5a421a911c50f2059465e1629196a44340b4382521f8106066290ec6610d0106160a881848a8f14ec2a384e6a437157c273521985a61c1a90bc717217d421e3509086a42b1f5c3cf8308a4273a5c20e8da2a423171c2e084e6a41f408c80b86dd01ce483627f831aa417041c058811ea413026408f5207866a116a8b1c41f22c60e6a902d0790cf9480e35087a0a40343948fad1f5069147fe26e8652a3fb09cc3c4c789104147ee1bc83bca3f3184432951f78b1e162c18d51f5809603e28f9c32907b947c680487e8a3df11f41cb510b8b16442a8f6c36b0f4147ae2c7840b0c1547a60168318a3cf0c6428451e589360eea8f1c02d0a060c728f0c323224d477e23a91dd8a961a628afc4a308be0fd4182915ea3b70334065809323b3) (q (ReplayFast.packedGroup 6 0xbfc26f84d908d64fdaa03c71d0c821b7aa01c72105e94ff6227825491434ff4475858112212266a0188990c462282a02c4df09b2155c9f58552a80718a431288fea80301ac2aa4ffb8c5a3fea9ffc45f095a188c7fdcffb08454ff62c1857f11cd4fee4138fff0d694fe67ff8fdaa7ef0d741af806f0aa54fd63118f1ca7e30ad417953ef8cd21c5c9a953ed88124f529f4c4d909c620d42ca53e785fa139426c846f0866405c0748652a7cb188c66c4c1589be19a438b8c14a7c711d490b535580e23712980d3d511b1403633092ac9ed34bb46d682011b0537f62e883e49adf12743714c15982a1c12648c5ab0b4e224241ad3e309be136408b8f6900da01ac2ab883519221c4c38f93f11ade37f40058301082a005c00a84d905960bbc36082a70da6051c08493549bfb243448184e309be17449fb88889adf4f8c7b4806d19221c7c9f8871300d620d4025812b109a213c41f88530cc235bc12e8839054e415c1778849056a128c9f3932e9adf19841fd846702564154402880d101e400c3d487e3218a13344238479094a1bb48068841023220dc20080ad1add324617a800b1ed201ac26c905b028e20d49f184df00da155c00b8015022e09ec08493e519224fc46fe812b1212226c47c862904ba4c026fec4e509b2195c4278839109218a478e4c91a7c6139426c905b1ed201ac26f806d0aae20d40058147002a005c08b810927ca195c07682fd23d63244095884f107e20e442488410c5204e41828dfca7cb0bf41808415097211bc80b86c526ab3abc24f4f698016005c9f291cf26aa416c7b45355a6aa4f949f184df09b21c7c9298550a6ab4f8c6e284d927ca473c0c593e927e24fb438984e309be4d5415a93ef0ba24fd44818889121a4fde2d48ea2a7eb04ac41b884d109e20fc42993f387f642c29f8d3150256337c4275315a62a240a9f7d3e502a206229f6c00b09b2416c0a453e98dce41d29f2d3e30016138c27284df09b220d49f2871f20b6051c9f58557085e4fa49bc53eb881a4f529f2d3e327d24f9241ac875025620d29f4c00b002e0b2c07880f905de11bc15380eca7cf1a8c41d53e589be00440af84d90aa637149f3812b120621d498a93e4a7cf137c008815f09b2154c41a884f19be4f967368cef02d2384a6e2c2fd05fe11cc1b14d299b8a34a29f1c71d05ea11d417e8f450016005c15380ed01e94f862059248826f04dc69381ad1a3d4f7e10093db9c42068c7374c91915a212c07f8011002e00540058c91029209ec44d93db11f212bc06e8ff31212195c31490af1b22360c3e881a127bb1d2c08a53db85fa12e49ecc46f08654f5e264841505fe238633a845a91a723841f583f511a5238647083ef11a1492617e830124914f5617e82ff27a701b4239835ea7a310149e7c30105fe489a9e6c12b10d9435623a90d4a79721a4095884ea79311b421953c788ea105417f93c58cda116a9e1c2cf1fb94f06094884aa77f190423a90c0a77b22dc18288bea77723b446f830512011e9e1f890c50f4e17b28dec0a106fa0f7a8d2c7152395336e22f84cc99b312b48d28422885f336c66c4271885e0c72137c271090209ba29cc53923791af6287856709cd1ade35b84790d79451e2339146a507020c9415005899a401437753b9991e31d40cf8c84993b323c63a81ad19390c7e01684ff063d4dc69b893b7a742323c63a819f035a32147ca8c9ca76b16e42d984e6a7670e947b8538f85be054412a5371a71e112c9b893b302894dc6280850509f64dc465353b3805e03d29d8c12b13394ea600280070171223e44784e6a71f112c8e14f53832a065c003938e826701f47a94039826600e2648c19b09c60062550cc9115414e960159310a71f13540a24c91a7523244170938f045e08f411c84570992132c16f825503a231d464281a3194e4e9464e53af80fa06529d6c4fb275700ac0a253a988ae0ad4129822f271d4e9e0948a92a74b115c264844b0da21c9439385f90d2d4e8e2b281d7032d4e8662e8c750356323a9cfc23d0d294e762a58726a2bb023c234915ca73713ec0c09398a6e3123c22b84c9090a112c3729370a73300940a2539789b6165a9cac515272717e47de5391825629029c7c44b01e94e3616582eea71723149c4c85b025620f29c3c23304a92a865508c8ea70b29341828a46a7072c0c0958a08a70329549bfc12b1341325606f91509903320464a816b1911315e1648b7e95bf14549bc4ad398ea32240b1816f02c23abc6408c5715a300fc555c51502bd2a9626384c9154a2aac26384c9154a16ac5694aa58b52169c5524aa9898e132456f8aa90b5e2b429bec1f304a5328615a82ee84d70cdc20741c79942071c648426984d209aa9bdc465176d4de60af801109cd4dde09589f2a6eb246c9b9c12f13f54d5e094812d128d319e529812b17d1071e0db81cb038e319c9ab8c80a6e31a5c392536f857e0af415b8a44829f010c0ee80b8807700ec0e4814ea6db00fc00c4aa185d23222286caa115560b1c4f6414f8a1a053a9b5cbed26d304ac4d1536785be094a9b2c9f302562afa9b1c6990d2a14c4809532b8c8e4caa9b0cadb26bf04ac500535d93e204ac49d535b825624f29acc51b1f094d5e26384cb0106010c05c4eaf9d5e32229aac06b0316473c37382eea6a711d434c5351842a08646fc4eaf992a) (ReplayFast.packedGroup 6 0x408aa8ac129025a25d2a88c40d0c15415609695108d0b149423487d30d0a111482a512f87ee44baa89c30306c1544609489dca2930fac8a44c4184ba3102a87c5270a4a2af2a86c3052a19439e8738340a25f12ac1828525225d2ade55b8527170d543623184ab083d53f6a7e927d16cd446633b9118862f13fc18b512f88d244baa85c711219d503e15c940ea13342641755509a0ee03c2a83c0711e915416129950382a20b7aa80c25f05d553fe2589010a9fb07f493e8629187553ee325863909cd427684e81cea9f3198408082c70d46530c8bc8827105241ac3e9867d042e081413954f78b7e0f82897c41f0f9a14b43d48807225d3106293867e870315bc1c04b6d8b3e53ca5b0cc4116c22db27d2c2ff1f4953d6255852524ba30142968445100e41528d8c2c921611a163e990e50d0a46c41a054f38cea0b6438652518cea0b6492854f182a2060aa77c4410f5d53b633a8704a9d7153430254e98d3e1a845bf54e789ea154278ac4b11e29197e31186b88007197c00154dda9ba0062847c707211e1c32a3cc6a1096251e2a72c6492045538e19985209e7b100c79e54e18a4a0fdc2f5414d829a1cca856c2d92159537e1f6809b28a553760a9805b014e0cc402454db86d61ef43d08441224d5366a6c8b7705822eaaa6cc2b9058e2fb2a6bc5bb2915535615e82b915e1534e1618b02a3ff134c8ff54d19d86087c6f64da59b4a37a475a820d1b5531065b086291881533e28d8188a99b136426f85509bfb137c17f84e3060237f28d5c4632355532e1f285f707bd532615a917aa98f095c128867103f54a8603692a0a37700cc8dd50c78a4a431aa62c319062e3dc401384f90315530e33086a3058e435aa60c02f028d52fe2c085eca97b100c93854bb805e4982a5cc18f0b0238b2a5bc4d509ae1aba944c0d103f53e8e044819c9dfb0cb47d14d7789ae4a22666cf5f093d2a9677e81191aed0e6e5528ccc872b0e5423b839a9e5b062c0c185151e5952d617a82ef059e1c8aa59c5db0a4e2ab289ec355227952c62319080829b1d5c0a654af8a02051aa56c44f04a55216227948504a952ae30886aea95313542708652a59b527496654a38d3e528a89fc2cf227d529e0168f90849b093422d54a58cea1c2aa51d3fb22ad5286225849ea93f13247af807d093e1ab40cd546f8c2651baa4ec4d709c2164aa4dc2cf05dd480e2629202a933118c2348c06a92f0dac1f585af26661bc2a4ac565032d524e1f592de84570a7c1159490a3b302848ec47718e320bca115c13910361dc411554918b060a7c35b548f8a0a051aa46d48d058e0b24578548d97560b0c594548b880a0f82a44c5bf015a0f82a43c4c706523e8a8a6c52b09560c148a6548582a60062a41c18f1c65520623384a50c5214baa3fc18f1c9151b6a368814a8f33c54146818f28f151f616288229e2b1a8478a547b8c4614baa3cc78904e951de163917a9e2b0a349404e539dd6394c0d38f14a8eb198491b547387d62f52a38c329237914be1fa83050a5e1332a37c5050ca53b3e27e8ecf0ee6164aa36d00322ad2d86311862516c151ae351946987ea208a952c4d52549519e3148422a8cb0b4c82f5463831e09d2a30c5050dc9517e16392aca8bb202c079545b902e19faa2cc2b70b560bac2f587fb0f29515e14a86250d7151562d5945322b217a2a29c5ab253147be35d87d588f247ba2bdc6250afa1ada2bbc57b0aee1f52a28c5350a8240b2a27cddb24f238b25a4d44f0c4a188c5a4544f96a218a45f1544d833613540a4544b85fe105422d52f7a8820fac4d34ab1a5ee14ac5585449894a414aa23c4c9082612e43528f26a88b20cc096884aa88711bc07080f2903320640c5544187d20fd44e2514d88c64532a02c0a502b250126b3cddf1d56068c7184d3f9a7e107468943c59cd6359c1e28e70a87f135426d8556a87b112407a543b889e03d2a1cc5f92566062aa1bc40524e150d697481430a0a1b72a19c453082e07ec12a53fda7fa03e26cbce791d0610746cb54319cea0ba4742542da85a50be17482e71ced50b673482e51ccd501619680489b8b01b4a028dc4a8571a942de87110e0941c62319070a853104425587aea84f212400c4ff78bb6149497b40579fee0d0202ac0e9239d000602a800100ad19fe33f843f0d0950964029003283545368a68684a407040490153e588c64f9289cc2d90cea44e2a11c86b003103ae23484ab060a18a40755421818203c2a0fc6a505ba1c1a8bbc40322ed507616b8124a81f09fc175528b8936047a942c4ab24b9499e258928aa28b020c942512d88c2499a87fc46722893fe62308ff8980b118487f47e58e2a1f92554c46522592a965528aa897f72fec602409182e202429a8c21d26a10dce17d83728f5b0bec3d654078992503a7bfc2a7280d336e2518cda84e3140c13840b186fa02c26e0c07d1b81185630a84e109ba174c30b870c88d708fc7bf443188d610c2a0dc6a3057645e2a0cc5a7259e1bba963c3e307c20cc49635417a0a60fec339c7e10ff617b2337c6730cde40b480787089f47104c7d140eb81d6107a846c3ef06460f221ecc49f010a0f621a8c661211a3f6a020c04106a20cd2a0ac2490482184c328541381f2402483b541186d64d22a07c41505fe11d4a06c66908b5502e141928aa8130f9420753f785fa)))) (q (q (ReplayFast.packedGroup 6 0x453625c84bb139e26e4314914ca1cf1c443528fe90aae162c27b86dca15708ac3528711219e04b412f90710a5611a433c90571312273c76989c506461c4435283371fd2155c27b90ab1372503ca20830521cd55f68c48f2b0dc900d623980e7006941c683d956a8797030c066809907ce0f2a833c6612836419c838556b825204b44d5552b8e2216f42c7840b0c0d501699185eaa39315343945095852225d2840c5270bd5415602e94049f234c7c7c84d018c6e54a2326c64d2129203e38886a5215507c605685bf03e110ae3d487e084574154115937f17d508ae82a91c92ad62f9c680842b0c4641ec5dc952b169608ac1f3880f08c612b440f881b216645c48e39080aa57118c3e586a116ed08ae1159055239255ac5f3842b0c46340483d8bb90a4a231433c872b08c612b42088b772276205440f920321660da4840841f01ae0c0c8e7952b0ab204346af556b825634028e4d055045610ac680812b20f6472420580fd0c4612b4ab58b4b01ba42bc15087d10a5a1d2c40381152a2a0234aad8abeaad708ac82a842b1a0204ac462840b08c6188c256841b082219e45bb913b102a207c90190b306d2420420f80d70606473c07880612a560efc2c682af028a5052a95c0f100c2473c04982af2a1245440f9848d048a09041da84fd02894726abe8d018856118c25690552ad634044ce907b13260fec829914723921f7a680c22b2ad610ac311841b20aa19e483d89932afe19544b5952b0a5624f403591cf01ae451c159833f053e3402abfd5812a5725fc2318623095a54ac3a788070fba19f499f899706ea55faac0c40b107a148c295893d00d6019c8e791c3019a062c06f809304665212abfc4472afe1984a6b89a2aaff040404c80ad02360b0c4aa552b8d4212b47ff828d0d7110ae82a842b17ba47e60958998885755fc33c822b23f210ac395846f20aa43d48e1855902562d2c5f38e19054254aaabfc679045610ac82a956b133a119c253957f0fbe1f4cac051f9881247e2ac0c46f21ea470c4b5893d0c4a3102abfc4cd20a60f9c4c991f99fa2039c07491f8885708ac205867908de415487a91c3266210ac25a91f92afe5604ac18b4b157e54544038fff210e2ddaac1c12b08555606312812b169555fe215957da0aa552e0958bb888574cc423791c321ea08ac205867920aa55ac4b5893d094e18948fc89932a2a10ac40351f988de12dc2098fd1061601b48fc80e106be11547d28f2706f2552aabdc8270a5a3ffc82c457b9882201c7ff857aa1f3097487c557986460fa41a15575a37a0284a7b85b708b2057c85ec2df04ad08ae1159055217a2f745e390552aea41ec5dc5577811a0452abac4630c4655ac25a9055060a107c7f8881b101d42f61159055217a51ee0958994a17b415483d812b094e119c4cc947b13250c3e8e18abe8457415487a830f16962f1c312956b20aa11bc8e18abf0456201c7ff880fa2762dda115c25d0c4a54545dc90df01ae08aa187d0f520aa119c09584a7132a25ac312830f133a0fe426687dd08573ffc843897e861f20f4253846726620c3c40787e3099a0f9c1fa83eb1326265c85e806d065246f4053944300310c3e23791c3127a09749988625107a104c33f86812a2a148c33089931346103403690df09920d941b0944306563e94187842b205a3c9c950557389fe13f480b557187e255be191951d813616aca8e556d8b3e4782ab5d0551335411e2009046aad30b0c58551ad86d646b2ab3c12b12d55596292852b1581558e295935a972b04ac4c94b8789b616525c0cb8107f60fbc5ca4b8197020fcc5c35561859e1dc2aafc8292abb1f4c33e555b80d60332a8ac25d2a2955661fa8bb6aaaf455c3e494b09de315fc7785555859e0bcaaa9c7e3267d554669781a91c4147be14f91eeaa9f0a3435d554d88123a7aaa5c40906160eda40cc06f0a9a206493f5549808a116aaa3c81f0fc6414aa89d513219553d61fb94f4aa8b07b40a58254a0ab43ec82a55438c4644baaa0c06101e154fe1418988aa73102c06650fba1f643d409681292a7203d423989cf1356473c31189471312097c29582b905063d42a9cd539139e3fc42568623103640444c4553da39e01ac11c8182a23f447c1db406780ce0394078553b880246f2a9cc0d72962273aa9bc623202154d620583bea71f4e3c129508f8cea0b6484755338132026c0658405138910e63278313862610e2a98c40b019154be2418786aa5b0dd420083baa3df15fc35b431180de033201ac31110164af496a803490431d1c3a587b7104247ba8f0c3e923c154a680a94f2a96312b4a585525825a2772a8ac52b0cfd43eea8a812d025243ec4ee551b87e217aa87dd0fb2a353d467a8867eaa3719e432a82950c4a096c17082ad1d8543ee87d82950c4a096ca8d952908de102c8e1812d025226244a382b91ea219fc291852b13560c2c0368360a1f70a5431282e10cf21cac87d86552a4943eea8d82e12a520a54096812913b211bc33c91c32a5a4084185806d081243eaa96c6790e56156470c952b855a3bbaa94c12d025226e2a93c4ad202154961568ef6aa4711bc8e1552180f203328fcc4990916408418591f909fa0ed2a8fc5bd29e554762f59159079d546ea8a812d0252096c4c489dd05720a0c35084b12a334264a2b551781ae437a7d8c4331f62) (q (ReplayFast.packedGroup 6 0x54e404980191aaa01240ac812b17da2c0c1648b770c3a0a2c351818f1e7749744134d0781e2039406f80d71eae03e4226822b04c2415ca9e8469097635cc33c899b1332128c79d899d0a4a0fec82987db0fba1f843de852d0ff6432c21183030c3642446838401132e0c8c86387f30b3e169c2d589a312aa44a635294f2a18f10044cb899b07f620f404980bd00320124ab7815912a9424641e9367132e55bc4aa81512afd341e4cd899d07f60cdc2ac893d1e263b34683872902de1a946ff94170472424279dcd73045609844cd90571332128c07880d72a7a11a425d858f1186268c330897f058e517c35183ef22f2265c4138f3b0a5a46d285ed205084535567ab80a5008642f2602c3f317692db61ba911f01760f7a461c80f2a7608f40784779855254ea3bbc0f901ea018402c80df00320de4049911e84c335cc3bb8bc70eee1de46b982611696266c5ee80dd215e03f43d4c7d10e961ea23bccd730eee1de45e34811865e116a3bcc779045611bca9e8469238635cc3bb8811157e2fb412e852b29862dda3d4c29d25c91de611584b908de54f419b91c31ae61ddc408867527ae2afc3d4825d0ef22f9c1fb86850ff252fa3bcc6a508de12e43bc4811a0ae2d2a3bbcd7328f620443bb953d1ae652048fc48c18a561a0e12e8682902335cc13095668eef35cca3d84a51ae654f4115846f238609843bb881126d219841fa88c104ba4d6a460c467099a1f7c3e995630d0520466b995668eef11bc20984c90cea4f5c22d83210f5251ec23383f5094a13343bb87de8f531a9423784b9066e14942958ac10ef31c44894920e8eef439423791f48c4f1294a4b457796da2c0a1c8c467094618a49328c40864b0fe4a3942619ae654f41308325178e15dc1c88d7300d62afc2958059009608ac82b8bdd118a045c31380d701be3fe483b83e707d22f4c1be95748c4f35cc115905717ba0c140358abf0a56012c234811701ea50ec22687770696189c3d14777918a0f9c1f48bd3237a41dc0f9915104a6095424d82df03ba0f7a2bbd53d1ae60c945e3822b20ae2f744cd826108d22f9c2bb91cf01ae4a143e38627a00618765f694d922f62dda2bbc5250cf21ca419b8559218e0c648f480e509a3357c0868db6872335cc130832517da1984a9e8bc70456415c5ee830508d20cdc07c80f11eae113406b80df01ca4a1418c87c70f9a400c3d4839109a22afcabf8151160648dc5bb44d188d214ac1a0832317a610147484391918a0f9c1f48bd3286e46f458180190592029c40886f0864b54f46b9947b04560c946b9812b08d212941fa84cd0fbe4394035804b20ae2664182958506950db635190d6864b08ac82b8d7301e204acac14261aa7a08ac6b9914d13362f1c82b8bdd060a11a419b86790cea09848e780f1157e012c030852b06320c945f3855907ee44b4780810d01823552192d18b2ada2f4c3e090e52af1098633a8bc720ae2f7418284b311862304234833703fa19e406b80e5250a0c643e387bd2ada2f9c29283f7225e53d460286270c3a0c94ac3816104c21ddc3bc84d10aee0db41c855878ab23a4aab6c6a50e22462c382956d17a54536095953d045635cc82b958301e2012ca1d91cf08d20cdc8a6899d2a0614944ca92df0fbe43941a583051331453635284690e22462c382859f132e0fbc191914d06925616295893ca29b0fbc3d190e50f7a1f7c8f0914cab07035c4ca915f133154f683d953caa97037c079553daa7a35ccaa555818b4e265aa9ecd7320f6264aa9dc6a50e22400286dc6a50e22203c86d8704aa170f9c8a5518b8d4a542a2a3cf27012d14ee25d840900de4084185863706c214ec8c585468cdf19bc383553386ea4a9aa81c3fb07f22eca92ed06b04e948c61f78bd4a29b336c5e250aba7fa060c838c0d1005e03b27a8c30511c935ce09490ab20e208ac6b9812d1ea22764918825b229948c6838822b215635cc09689d91ea225d482b89cf00ce473c06f91c3089a48c406b89df1096149423489892836209c415852d0ff64a144dc9367138a169c2f5514d8a4a11a48a64f5193b2149492e897504b6470c89c846f12be273c15e86291ea209f44c4525da0ae473c03380df139e035c292884b08d2470c89c844d12be48c4ab789c529ba4d9c05089b90f8a12ac92e859f0f9a1feca705367aa765372918c84b07ce0fc44e291bd29b9433e0188270a057054c0244d73a15608ac08b8d7304b601ac8e7812d12ea40ac03591cf2386113cabf90cf2a0650b2815c6a50e2250c411c823d045e51140c5902b0cea150491850cfa386113c8e7822f2a0a54f2833c189030615040a44f57889e03e26b9c12d215601ac115907108d2470c8e7844f08de4d9c6b9898912ea273c83389de9ae708ac8388469215601ac8e791c3089e4d9c237812d022e1a9438891392862433c4ba89cf12be18a4a998ed71ae61b647d78f5704aa054c05c5367825a045cac0914d0a4606240c5815104664d9aac0c7111ce955fe0c49105030543c629290f0a6af0394a84514f8866453c81150aba6ae04a4855544185720b044c850aba156097c838852b08d204b48a6c9df2986262286bc66121ad42ae094825f20e242ac8a6540fa88e03128a6c52b066e19e42ac8e6ca1cf00bc0a050ab825a08ac12f90710a560cdc33c8711215625d48a690e71da5) (ReplayFast.packedGroup 6 0x36ae6d58dad044235fa84fd09f020a504aa94c6690e2a477aa8ec4ad0c5a3fec7f7c43f1fdd431e8638244aa0b3d1c0349040a9eb129c233866122ae208ca5188290bc6557290ad02d2a51150e2a1853720592e665cc82c705722f6a5cccb7305822e62310c4f30c424852a6cc71b200d530e2538e029007190c2368802a8a70fb4a29526988be49a2702c45f1c0952662339498a50b1184942520f820a047a7d1c56f1f4548062349200a08b454482243b989460ee28b8c46122e1459625c920e8fdb1c6c3f64da383fa368a2d2c3e922c90bee17d85a4a23b1c5488e540b8962502aa4bc3770ae151ce2369472a8f7184c32c51a9864211148d483e4a8e71c7431f9048a8e314f434b5467a686009c18e85030d2d50de2ff85f9077d172e2e583e4a833167c8305369a6d24cfa9fcc529282d4ec631691eea6d34fe43ee4f2389f63c8a9b3c5650b294d6e23594bb0dc90c4e7be831302914c1e34f86baa4cb186c7ed525d8b9a4182828c4fb02fa4142924c6f1088a5062919c69f0ddd37fe19783de980b30146ff8bba980b0fec60252318a72062a917c57f0d751f5e23690248c5715241b0461f8c3e18ac3eb522b85924d2a913c53d0d253b1e2338ec6a42350fc3024ecb9d960cf47695205880651c2899c305226547e62539088a3eb02649a451db86f2022a8dac5912421454620a922ea29b0694719512f894e1aea863d22b0481424e26c84e50cad41e62538fdaa0cf16ec3955061815a41762008f4f86ea0f82766c3ef15fd3b1e25194669d773d0c35d4e058946107a701c6a10afe553a6b8c25b20b935562639092862b0c542194d4386ea48ca683c6230cf90ff61ba83fd23e507968a281e48c3b063c71045338cea0b3c38544d1831e073a1ffc37507fe489a1a3c3ff229509c6202922684c314cc1b0422b8cf208ac6b98261097654f419b84d104e201ac30e88c516962afc295825d068e266c683806b0fd20de43fc85591a8604441548ec09a0f2f745b6c629215e41e433f434780d62afc12e852b118a012c04980c10176266c83b829d02724c1c5ee846f01c24094219861b06060e841a3832106463552215c42b2189187630e8b6d04e201ac268953d066e08ac1308d731ae24ec41fd95670256341c49e4d7180c212ec205858f0ff20efc24c831d0a060aa43724b6d89a208ac1308d7316da380cab3812b1ae654f4138806b2aca0cdc33c855904c224f44ce825d07f63b4c7668729080202fc4cb8d710232026c76382d912a9380e20587f924920de43f44b6d812604ac41e87e88ff312ec830461d84e201ac268953d066e09846b98679018218742ac956502562db21a3c4690cfe3d3c1a3461d84e201ac30e477782723812138d0671ae6098426887f91696431c5ee86292a7a1ddc5f3852508d20cdc11584bb239e035c4cd80fd095e42bc85e87c70f9a1f4429684450cc21ef43fd874b100e2fb433f9139160644bc8a68031063a03b413884f90a0e034470182011d7545368a6901f17a545361f885ab0fe544be046829d0229419e6b984d10ff22d2c8638bdd0c521ddc5f38abf20ce3102863c46f238619e46b984d10ff22d2c3bb8be72a7a149419b8559157e03c40738141212304e46ec47779ae6098426887f9169654f411581171ece2f7431490912a2a1ddc55f50919ae62f742688b4b20cf201c29690af13352aa620091da8ff32aa43fc84d12a7a35cc8e191cf08de035c095899d12d626641fd90fe9bff0fec9184d07933218a466d8fe12a292aa66b9953d0ff21344095893d1ece26744b5899907f609743148cdb1fc22aa25b6c095127a26744b5814107f604e46ff47f98c3a098408b822b09a21dde205955b012a470c8e78779089e11bc83380ed01a2541230ec12b04560984268953d08d235cc3bc896b127a268c29594f912fd15de1458b7689a308ac13090572a7a11a419b84bb1ae619e408b8577009601ac30e88c517ba266c55f84af0a56341c2ac8be70eee2db41f3840117a60c8c862951d0f4a4394581852d0ff2134406b80df219641dc1818379077a15cc2f644d1866e19e42ac852b21221ca426850918d4a53cc2cf85ea8eef231419b8093018202ec83b877701be45442268e9909360fc46aac3df17a5341e82b84bb0816163c5b687770126113c077907721b607cc8a8825504a6126c16f83b503be4d0c302461d825618725b6c061223e0c0424d83790eee41dc07791508c3b15dc0358061009608ac13090572a7a11a419b84bb1ae6266449e84a30a5618744ce83fb20a61f7c87290c50692265c190840116d918766b9822b20ae09844cc84a3107a15dc030953d08d20cdc25d840b0eee113422780ef21b6268c330861d223e126c1bc91512a11187641e8093017654248a8897f0936517c1ef83ef132d15de115953d04c235cc07c80f1089a037c0728d070c3a42445f385250aee0f9c2008bd31aaa54f41918d7317ce1494462951d16064adc0614d5588022f4c1f388c5012602f400c80492ade05645814577819a2f9c46280f101ca037c06b80f90896112408b808d012600642bb8d55019515de82b8bdd095e03f425d81170d4a2ddc084828b093e04541b483750e822f4c3de83f1064655bc2bb83c8a12304ac68348c38a4a505a30ecd0701fa03c407280df01f2113411582611ae6045c20588c32492))) (q (ReplayFast.packedGroup 6 0x349ab32c46f202d4f2626487288cb313842cd44278dce08ecb3186592792109c96a566384763df2b30c06b1e69596eb2d89c0acbf019c00c565d9ec210dab2dc12f184d518e13f9462a3a71c3c8e9565986464582b1ed63d2509595e39082f2a5af00cc96b565584a618540fd5653a35e12748cd565181525072b27c66d08ea3e868698fa10d29593633a8256ac9701ac06151618b5e4582b24c6a30ddd560eac18cdaac8f119c1f7964726921ef43e187db1056133423c9178ac8f119c330847d08ee208ab22c6612c81590e3539188a50312d41519280ac834cfc2d787db0f7a400c8c3d187211958fe16295dcac7b1f1c3de91e0a0c7418c893521788da191c90b563b8c8e1f5ab1cc0e3204558de25c849eac6b11d484f4ff98d2655bc2918ff8a117422c08a563388ea504ab18c02501e158be162962d904e58ae83595dcac5349ac2aa4c9fa012327c83b4627857e189a7fdc4ad08c23feab13c2b505d5441e2389106abab12941f595d4ac4b126c2468409061a02541db5623858a16bc35186f287a70f4c2ea4abb95760b0c1628a02957727c41648aba8eb314143ac4f0d88b60d4c07c4d0b9a163c6c19e8f0cac43198437846018fb21802b0fc2dd016e56dc386476d840a1db2b0ec25b0cc2586e31491aaac3312b4311906ca73b3f549ce8696ac2f1c6492850fb8d6243eaa3dc66d08ea434c34a84f728f5585606f8ff2ac2702bc0eb92a29ff350ec7ab80d700963fe297dcf5f0aca4beab08c2a72c171c7417a489fac16227ab07c91110ce43ec487560d8c5a306ab03d60b1459227eb038a2e9133226444f560bac162a6c3168a86ac1718943148a88ac133a1c74585dd1d1101463c6873d00a1581e3118a2691c3132447056058352370a5c3c4d3170d580e5a48bf517c218b45a7489f91fa227c316891496d7188c3128a2696c32d8462a8b6b0c5a30fab00c3ab0b3157fe8f68f9b0e0949e66e892791c4557f60559336a207188c89d9103296157ee083811ea9a31984aaf94769bc73bdc33d8eee9b5705bc0b48dbe8f3336ac3cc94d0844308846f155f984163ada75aceb5040a086c6f24eb59bd2083c75a55f7a6a613dc9f1476d84ca1db409a55f58f7a400c89384450dd557ce3308fe0abe319b4129522f896a0a8c91755ef8e3a4342af6cff31e6a008c07655eb89a6145432c86968ea30c8c3a855e9858a576c3c09236abcf565c829559b85aa0484acd8124abcb11941fa8f152bc73d0c96f55e1859a0bbaaefc2cb05e5577607f828b28c5576e350828d28c55766350828f01fe09caaebce7505da39a2aeac5af06d64ccc9a555d39f8e574624e91aeab3f567c09255cf808e057a3ecc7d90d564692ae6c6a123fa1ae2ae5cf351fe611d433486a50e1e429486091cb21a60b64318863d1f5e143c273825502fe3f0aac1d5830fb5572637086930d2a1444876405f80be3d1aae3cef31bf6068c724514f8b1a139a405c80b229d191632295c589ea1a4a1b6c2c506d9529e1f592df1c121f6a155c6a505553ae6334870a86ff074c28a8f8481170dfc2b8849d0115379e27c831c9a4f0e2419d83089a3f165410fc4db0aa9082627c94a6840f082410f8d1f0442081c6d442099a4e08246fc82111bc9082610482231bcd349e6be8d810416360a68fc21f1b4e083c6d8421f844a087c1068eb89a2f349c68f81b1034e345a09ac60d0269570e0038144ab83558cadbc49d0245568e27c8556a6af11cc7d2801900be0d7a8bac031076d21de56c95a313fe21dc8ba8ac290ef402443b929720164cdc16695b7020a4d5c87e55bf85aa417aadec0ab080a55b2addc7db2b73400c8cb5249a0061ef42d3958302324922925d24b0229327e05f920e8f5b327c24f477b8ef61eb2adbc2cd02420414aca94c7089e3e1412984dd03f545d6097894a9fa3028c08f430b80da11cc25b830b1fa2102401a835f01c23e940499174ab6b340c19e8ee08a07140c8d353dda7ba1f42ad9c0cf021156c625184a5095226da97ad2f5148156be54b812b13c556b60958a98ab5704ac54355a982562a6aad3c12b10d156960958866a4af119c92b457b854215eaad1d5a3129515ee312857aab4704ac56c55a189da0cf49a7c001269e0c22acfd59502413f86233852520a63f8433e559d903e1f8c66d502f8e2e19a4817559ba05e113caca559987e6336cacbc7dd1ffe530aacac0f901ea00f4011933cab270094ac8c4fb028d563e0418194a967473c03586e703052d5e20c841301d92ab6a598aad0a562d5aac6cea70cf63acaac4d58901e1562e8e7806b2b131b9c0c55587a876094aa2ec46f01ce5172ac2d0fd20ee0254066556da012047c065810520ed530635287111f8d1d6611f94c0807313b401c83090f361d62996d32d2ad9426e237909a8adb15b40cd4eb7ab0a379c75c82131d6d5616ac28df904023b0aac2c1ff040e37b2ac1c7bd20065572178c2cd05e1489e7a1913a8ccf19ac33384e71fc6489aabac5bb0d4a4692ab7c4750d294f2632c93c90ca535fe6bf82111bd94cb6ab78d3b03564cb2ab7c1ad035e34c2ab6cddb1a3206c499655679f96481a8f6c56d032d3b5e9da86029c13130425291ec9b7736ec76b82191c11490e15f9242aac719d4386555d879e0f342229186aa9f16fc830553d92d62d2c0958a1e9f3b00240038f9d0335) (q (ReplayFast.packedGroup 6 0x216c20a82ff11c253048e7846f107a233406b9103117d1fce45088cb2b261fcc32988a1118a231c1f9941f22a223323f9c65311421fcc27188cb118e2314233806b05fa137c46785cf25be169ca668d0b1169507e46388cb277b119c25392edab2e13328a8c65311421fcc03580f9089e44aca0f92d28fe7231446383f311964bb4233806b05fa4f24394872b0d4a03e42378473117e22d42518cdb06461f6c3ee87df0fc21ef43a190e50ff60d049de84bb22a203ecac9883d239e035c1458115011a030c3f980a90b5621faac9c22b10b5549e35186610b5e1baa9e0c6a52cd54b7e32988a10bb623141f984e31196137c46785cf0e521a8c2d391811e2e20b420487e325be22da9bcc2db2b8143de35c8fff21ed4bb6291852526aa22d2852c4a9107940de16d81249fb30b6cadb8fc69bdb117c2974d7f906a219268bcded25da08141078d7e826f04dc68b4da9adb2374a110ceb71b52088475a4da99d6e085c75a4c158e42477a47ac7171d71228623a88f51b52228460a96611fb22134b7095a49fb3137c4544f698256217260ac8f51b52228426f890311e35984454c72108ea19b47f9968d2d1e4122450c65311421f6c47883f3182a336c45448f191e23da260ac8f111421f6c2ed88f51b52414c83d8c149c1304ac42f886b198b0a3c9334c15982a237a478c8a10fb6138c26f85db0ca611d437485a70b9e23c41f98cdb1152414cb70907b10ba04ac41f48a9894e12a445448f18bb611d426f84d9278e470c83d88750aaa235c2948cc4914311d432990031142501c48688bd058e5b8443248a18ca623d46d48e091142129c4784e09a006139400b86a3117a169c15a86eb0cba3fcc12981fb045e0bba450c5db0ca623d46d488a127da305446f933f0fba3ffc704871d1c062462704c5db08ea137c8e1964e982b137c26c871727c64fbc60a85550d4a473c17a823d056122862ed865311ea36a481b88a111da1c5c7ec8ccb85620bd2476c3f311da2464849885301fe0a3c70492670876578a450c65311ea36a42ed903711421c5c47689012126214c20880ff1c11228626c84e30bb623d46d490370b26228466593c6a06f0bf400584e309be13647a2871d0b2e3dfcb6191cf287603c481b93529b53231441e847502565b8442d48f591ea5b8c9e08da8a1271a8c35089189ed3501c4864da990ca23d6b7188f491ef0aec45e48f5825a04bc41948f3a7aa237a478c4a9094622a2477c12f284d22f635185a70ddd22a617e800b002e005400894271e8a214244bc2db214921ce09788488ca7194c47848619ffe549a423c6471109194e32988bd025e211a329c8f10ca6225c43988f5054e211c09595e110c1221623796a290e723c4b6f88f30ca6225c45490f511de21cc47b82cf2c9a211c881812b01ae218494b91cf2d4921ce42396df11e604ac8c28861058a4a5c44246539152139400b81fd03f636a447784e52dbe13640fe88730ca6138c26f883510c20b3423791c3252e4de4128487385fa21cc25c966490e75b7c47988f108ce23d431291f9094e207c3f184cd1ce6097443993e724a612dc4694da9802e13940fe81fb1b5137b69768f69040608346f64da9adbe07f420d909311e618a4005801709b2211c07680dd1b5236b410081491b0506060c09592adbf23c4b6f96e389964f1ab70c66d2dc15b7eb6f8860adc3132ca2556df8256211ab6ec495091e116a879c46521e55b6e04a806501995b6669981a11c4935be2468d6eadaf04ac54f56d58256295ab69c12b15395b4659482b717555b3e5ed85ab16155b3609c8dcead9712e480b56c9805e08e40a0544d845a5132acec4a72b3a4892b63c61b1ff1341e23085251a0d46168ab8623230942a685482fd1e8942a623690a8ad8b576413a86bb03da091406b81a902295b0e00b80ecad831fa458e56bf91020fbc44256bd8e3e5a02178c71f05e1491e99f8323248d5aee1fd8cdaad730fcc2d39582ad6f152c30556b5823e126c81356b390561f0c8f056b186460fc42d392cf23015abe0b18e6cac8718e4b2156ad8baa3ac28eec66d23b95aae15f9274ad53126c1da56a7800e0522b52d33726b2594ab51c0e9086d5a8616e9294a2b30c8c1f485ab29c24564893563b81d258eab4fc0711e6953be34f866107da0dac8cc85a729de468a943d28724cd5a7640a9266ad37035c88154efa9de209a8c6c66d2319559e16d94a4a5ab4b547be4f8f9f1e559a02bc461060a0fa41918056a53b106494e5699812a379ab4bc7e906392b460bf8ad0ad2b0df41f0524f8976493ab49c19303cd5a462569672ad1f3ebc12a568d81f2577c7e0568b8cd614c434c568985963f02b43c23b26115a167358dd702c63842b41c2d105e55a0616682f2acff137433b81fb04a50bc615382f0acfb12e4236863f016559ee1f78e6aacf3006405180c2acef0a9c83a5675859e095a2a1c66908e2150c34c567388c2108a66ecdab19b9488e3348eb924461c1a3ecc6690fb24d4a0ddce0f1ad206ec7115671893a048298fc3a5241942a67a2863f09724c7c854566f881a42d2b36c59b0c0559ae00a80170212454295dd30925ae050239dc4b90d4a4aea267c4f50bde1652029c037067a014c39d84cea27b0e9c89e4fad805a3eb2b34c4f9234d599e2f1867b067e05d42674051806e0074278833b00a2) (ReplayFast.packedGroup 6 0x3fc440890b0d4212d41478887121a22442d185a10b5622248a888f90822118c31191032276036406d8815103e206c3d087ab21661f4c1b883c3083e118c41882f7082a0bfc470913908e621d498a88d7218a19f4183804d00052246425888112160a3c25a86a101fe215c48188a10ca6130444888f91ae623941f694db2d392246425888112160a3c25a80ff10ae240c45086530822118c3119103250e44ec06b88e5103e1eac9f69315261a235c8e290c4910f242c260919929de209c4728fff1ae61ae4441c62311f1220642b89030796194c17e8883121a2204351919111f220a4237905709721f4c80b889b0c3631048e188749107240c32984e3002a137c00887132b7e519443285d3111202e42d5809b1af1220642584af082203fc271885712060f2c45086530982137c2e7890d0d46169c8c888270a5a1ebc857836b1136239415393ed299a4c541458eec90e73fb435d486fab7e4f0242ec66110e1215e1e5865327d621bc2338857107e0c8c1f7956110a6198442e883710e6517c94b883290e71294253884127c2214242ec6610d4621c42d784772345215e43783cb0ca6558443988570cc24f3242bd3eb110212a49f582cb05de0bcc13d871f212604ac42e886b267e1f747ff91f90d72215c31190f510c522069e684a902562174b20885490e7194c45083cb10de55849f584e309ca005426f84d9252e06742ec82cd20fa0bcc38f93e70ca221cc44196bf1102221c447933b0c46489a441c2c50b5e063c725487391221fcc39f487188ce1a8ca3e486f8ca622841e5884b10de2194271801509be004443882cf059624340ce80b91112176404d85af031e3592438c77105e6243438f8661058e242c8c2924d11f2189487a889a90df4a5c44482cd20fa0bcc3b8871f121a242c9f382c5230a23e2430c2d50241201641a83ca8fe7240431189188cff188c87b452f88e6470c6e243cba0f61fcc4508d0b0fe60f2c430852f09720bf42379057202e186c4378467100a19fc0978cde8cff19fc33e825b0cc245444514805900a400ca0d812f22a2214a437c52f11420f2ca66931522a2234a297c3cb10e64c3c20787f31132526445094cd05fa21bc46c890311f6239c25183050a5e3c0433d8ec890df0f2c439930f081e1fcc43088991142533432988ef0d4a21bc2cf85ab1eca0bf42928f0110e20c14a79888690e353cc441486f91424c3c2079499299a194c17e800b002e0054008886f0a4a3c0478892d311a2235490c8cdb0fc21fec89c908110e1235696d91b923c123467a888f890df4c3c20788d711aa234466d87db0f7a21bc32984e309be22042e982b729be3bec16d885c90df235c46a8cdb0fc21fec840913910dd23be987840f0ca60bf427184df0b9e1ca478b8f050b4e4eea439c7f311de21cc47c48ef8fe63d943f983cb1132526432988ef1096128c1f784cd0fb63b2c801941b2a4e214a765d4450fe523be43084bb0fe60f2c45094cd025e4c5446984c90d4a549cb3548d389c6137c4818653121a173c39485a71e3522664508d0a90c322843f98d0b09ca136445087f307961cac4698651299a218498a890b27ea23e2430c4e509b2194c45087f307961cac46988610ca2533417e83f311de237447f852519b63c1c78e87df083a22648728db721e63b2c777828110a13b2e02582fd04723b2c12f818b10f123be32988a10fe60f2c39588d310c20fcca4c800b002e005400884a7099a1f747ff90110c4623ba430c8d9121e240c48888fb07de336c31188610fb9234e450865305fa234c46c890f120624441f786a1094e4cec3ee8fff2022515c44ec61b110a2272469c8a10ca6234c48488db122a0fccacb933a91a722844698d7311425334207930f1e2604bc98a48d39142533496f84b71096337c469840f1e254b7e45093e6a50f1a84260836b250d4366054811e87971fcc1e58f65907e04bc46b43cb8fe60f2c09783cb1eca194c3f988a1109e511423294930fb6400ca0d88530f7a47842cf941101324de27b2c6530fe60f2c1f78f6527c2102c157812f10a20a0c73d4f65825e21021e5c7f3114224241e588e527c2102c485884b0d420a0c07f8f65102a1dfc86c8889221f0adca3150d988164f84485884b05063d942718015033643627b2c4b50d420bf4180913b0d76188c2b98f6511f1436640a90032836243409485bd10ca0b7405481e89ae712dc9f343cb9142194c3f9890908d20f2c43a825f0a5635cc432910f23c2167cb2990d91219443e484852b07d211a419187c10f864394415834128360c14486910f29824f9c47c5151882a0bfc23788e0879724246b9886510960a0407f806b079645443df882723c2506c2cf9653121945463a187b322a10f2e035836b0646023408683cb0f7e14b49428f6711f1454625983e9022a3d0406b830501e611bc47c50a5825a21a2685c909025e213a3f9c8c50fe6228446586531a164544ac990a525bd45461f79150a5bf232c46786610d46119c41182c525bd342e45087f30ca6342ca0f952789c6137cb2885d32ca5507eac988ca9a174e2468591519b8a22d2685c8cb07de530446684a726761f747ff9089112a20f487a913b0c4622fa3f9c8a11196194c46287f305fa49fc45a83ef08ce08ac42d91510fb6342c80188cf2a4e4b7eb28887ea2a342942664d0b8456))))) (q (q (q (ReplayFast.packedGroup 6 0xb84156942ca20b24840978a3ca1e74a247f950db805e564285ec6ab08ea42a67ee928901e91f663ec95d10d4a425e09781291521424e37c81208fb3574435295251265150e35586ad092a132423a90d30a861f6429c926b2c9d41fe0548122a0d30a6c14189689f3b096484b41d783ae563a664c6a101fe54bc13a4cbd83a6563a0c2c185292931be6378cc9083a32f27c4c51b03aa057c00685d6958f0ce45634f6982f63f027b2cf6d1ea33c442838f39804a01bc0a24f1d882e10640fd4f1b88a64412789c02502f60502788c44901f13c1e27a85fb0aa900e619e80389e0b157c2e94ab38cf62aca780c02916ad099633c82649ddb124c2098487223e0c62765c44929413b267648ecb1a4a069c6984ecb836206a47114ec99a7638b40d28e7e9d6f55447374eb3acb62f3a725c4d309aa1742709c46120d1383622c870307b936c6263845107ae127a3ccd4ed05bd085e3cc821726a2360410d8db08443088475a8eb6844357e411042178f324d4410982171b0534fe69f8d349c1334bc6e781a11c412226253846724da460a43fd00323052156311950c906f222442a887f025e20da42ace0910aa222409588369c1357f40014039803a00e26fec01d2b4137b634f94f491f70fdc47d4dc5a7c2436a6bcc71b215112ae20496da80af12ac02b4d278cea57fa278c4f11a4d35b633495f69acb12946f64d0f883250ca685cce72899133e2af84ce99cf08b47ce43819bfa000a044c0890701200e25b880299234f3c0014919a7a2000a480c4bb2af923ee23191328ef344843bc48f388c642f2260c4c129b523be1f6945491db11bc8b24313896e0c4a460c4691181239e256922491bf01bc96548db80b641fa46cc5eb2646336a46bca0502562b9246ac51502fe5a22469c15b04ad234699890fc914f04ac5b448a3ad0e5972450c4750e552276016831f07624b04906489983c24d62448c23101a63d72447cfc51e950c5625b8314911b484c759488b8152563a0b6c16d1e7238340b6c88b19ce05b4736488b82d605a467741679116059c6e7816b1bb1222e6de8e0d02e2384a0b3c1672d5d221e04181249107050c0a084d51f112206ac78195020e048a43ec6252c1921d6a1f860290df11cc435c06901e5072643581af1a4634f40e48d0e90d7385475481c91ad9215e19b83348fe72a0c5488623151d1c2652a8a4d0c46294a33ec5cd05ba02dcb0f812308b2454a329c6a50e221c222d0c45f0f950c1e3f480ec809b220c4854003800601342d088ac809b000c456867d060e19e400187f3009a194c29788a6809b132c18380030cba1984a2588b325261c64026465380064a5c43e83070ca620ec1f784670cf212a426696410fb61f7445987bd0a5a3ffc16a95bf02420494458848d01324f9c9a488ab106311f482c4805a02e08fc21947f380061fcc45243c38b5e0afc378439387862192085d1e10f7e1ecc259836b09820c14b1e942902160e4a183c307000622b23f9c12f10751eae1f584a5087e111426691b9224d19f600188588b9f05c466945a38096148c86245a1825620ea21dc4a506d64cccafa86eb0fb610fc26643cb894a0dac34f9334860f0f2c18344158b4e461a1e5c003107611d4b70812b10b10f0e419812f10b50c1e45780039142000c1e1890f12120f2c183841510d256fc48b86a30ca64a5c427888d0952465c16295d5105a23a43f193ed267e236a20ac805060d0f0e18383cb106a0f2c183871f00062284b408868860f228400183cb0ca6213c183890f12120f0c9f3848d0256402c43443c3922a0f0c14784b501fe1a8417e830111fa104422f8cdb294e1f6c3ee88e90efe3ffc35d8573025621a494b840b111a0ed4aed848d056a04821e1c3ef27d6236a183c8a100062454427828f096a03fc32983071ae624244749267250e207c21d87e325b50c1e4508003109e194c4848915096a23f422f80d987e64bb2001c0d90006194c1e58857109a0c1c42883f327790c1e1f98467060e1f6c26684a108f211dc41a83711066214c2d3919110561f0c1e68099266d0c1e80180db10a656fc17bc83510650366329800301b212a423383f3099a1f6c80180db0fba3ffc45082f7060e2464476913b1ae61fca183c2f70006194c1e580d9060e12a423383f3099a1f747ff87db0f7a138c27284df09b2382494b82d5024a026470188eb28a6223a183c4a908ce0fcc26687dd1ffe1f6c3de84e309ca137c26c93ed0256380c46e886b06464a5c16a888f024a16ac8df42f7a0f60bdc32983cb10ae000c06c84a908ce0fcc26687db2006036c20784bb06e20c1c46f4371899221ba183c0030ca612a41e5846701b20fcc26685250fb6400c06d87e10ff60c1c94b93cc860f32442f542f78796194c42b800301b212a423383f3099a1f6c80180db1142138c26f93d5299a0bdc2928f130e2604ac2e7886d1e224a5c64842f7a7aa23ccadf8f6881b71a8c8c840d9800612a432983cb10ae119c06c80db105a1f8c266933f07ce4c0206dc12b10ce56fc48986612c460bda06cc8570ca60f2c001812b10ce228448880db11ce036448989111ae623ec8c282c505ef4a5c44540db8d4203fc23382fd2926529c3ee84111ffe23ec8fc889d2275036642b83cb000604ac433804d85aa5934b29812503c24b4a001c8571142194c26089031096) (ReplayFast.packedGroup 6 0x2ffe5ff812f134942a6236845a9e8712ec1db4db58a021b9a665c64f20452d860e980c28fb31aac356901525711bd63bf82768d7b1aac356900f2571168606e822682ff05fc02287190d4a332a2a1d45b227505fe0228b6102fd14ce20083dc82ff14cc2a186bd008a1bd40bf85a11e861274430869d08de1174227828f01fe12d4167825303da1f2c61c8a830c4a4224ae6881b05861f4c58e8c410fb1168634e8f4308ba11bc3e58c3682ff1bd424e804510c2150c299812b02fe16845b08a948b4304ac24e88610d3a119c3e58f4308de2a120bfc5330a86011437a812b093a218435586a50d3a16848d18675059e3d0cb3a825308e611bc944865514ba2a1c078817f1b692ab6af38a628deb14cc2a186bd008a42a455686f4a17b0fe4af19266955b1c5c37b849d10c22ab275fc12b14412ab625a8499025628ac5168467155a414c2668a2107ce0fcc8f98a24955b565c51546f5808a42a438b8b65093a218451485330d7a1a9437a82c315ca44e47a1907b155a1564237865524fa3a9237ac04521521c5c5b286f51d7e14cc2a186bd051e03fc25a8f4304a611bc0f6927d2b9942a675f82f300893afe29985430d7a011424e8861051e1ab435286f905a63afc0958a050562065ca3f4ebf8a66150c35e80450df20b4c14786ad0d4a0ac40cb92f91c91319e5b18895825628aa3ecd13915a90116022913322ca011237fc15504ad011675f848b0d4a1aac7d880e701c2035c23793e7112a150c29986bd0fb2011463386ff211708ac52746ff8c4a0a3c09591f92116206c04687d3238627cca8a8c41148e4a845284045893a126424a848b0242047c37f804522213afe44a86a5055a150c29986bd051e1f6424e869d2c06195475f8c670456293452780dd27fd3b460958a52912b1f6435288952c06195435282ad0a8614cc35e828f0fb21274a9e8ebf9d7e048244ac7d9112a1aac352849d09163ec407080e72a7a3ae67e891108d7b1f6435e854316ee12740958eb88d7b1af45b0c4751e851af62a187d9093a1af45b08eb9a35e28ca5b0c12b16ed1af62a1849d0d7a2ce4430812b14391af62998543096a1a7415086bd174e189435c881f216642bc5cd846f1e851af635586a5093a122c43086bd103e42cc1678fdd25123ec49c890af26151af615084b50d3a1ae431293908a873ae435e89690a66150c4c4956113162d844c686ab0d4a1a7424582cf1fba4a247d886551b6a3aee83d89809b6b1894253852520a63b446da87dd042a491275cc6bd0a8655845b086ab059e59347ee92891e8603c4239817f82fe15625b0c83b11cf4fbc38b8d6d059e488a35ec543059e19d435e85330d5612641798f43217a1bdc129844d08ba11cc237928901e2012c5b08eb913b6273c4d588e7103645c41f383f107ba271275cc4a71d72567426689d30fba3ffc8fc4eb987ce0fec1f983dd134d2d862a182cf0cea094c0f68f4308de11cc22682f30e321bdc85e849d235e14cc35e82890d4a126449789d913a22d844d68101094e5674ae683e707de0b0c1ee8eb88d7b150c35e956112ed20e675d84cc8d7b1af441c925312d9424e7ff8f14907325d429984a72bcd1af64ba85330d7a25e425385430d3a20e44a882d3212625b482987dd1ffe0bbc7a1827b08de486435c5093a126150a41cc6bd093a150c430891f058620e44b6909388e63d0e35582cf215120e649c89790a4e176c4ba85330a86129c19b83fb20a6505c2ac87e10ae61fec2f5859f059e582235ec54310721c5c16786bc8a871f642a1899f093a46bc11589228a871f6441e91331e8619a435284c928f64b042a14f439e861c047ee4f43a2661f6441e85429d73271cb0b895a8d6b3d0c35a45338d4a14cc3ec89a1059e1f6435285331342424c17946bd8d563ae49f78d6d0d79424e35285330fb226844ee871713ce119c38c89e3244e1aac2458fdd25123ec44ea84a30c5203d40788473009626c429283fb1fc2414c6d6c44511eb46843ef45338a661274849853324da559a299d26d244e1f6435288f517d61aac352848b0a661bd437c8717189e094c9448fb118761954a7e80dd1b5a0974078806b15b523d63ec86a50256295416792270d4a04ac3ec8a5524da23d2965c4f909ee405a47ac6a511ea2a6c355848b0cea14cc129871925122a5c7d88a8901ba0e448e78a00a5831274245846d1faa1a6428787eaa52704ac521526d8e0249b437b82f2a4db1c043ec86a5093a49b40908a54a4db1f64352812b17d5489e352849d244e49b40908a2ea4db1a94909d21312f5489e352897b0fb22d4416a8a2f0d4a484e0958b668fb31a943ec921312f604bc5b35225825a247a909c49d235e484a90cc62312e5484e8d187d9242625e487d891ea4271f6409781291451483648f812f1451468e8999165a17a1c048d151338df242f275fc6f91ded1f66ae891330fb20a5434e8ebf096a459412d9518a2cb459475f91bf825204bc5474ebfa2ca1f6414a86a505c20ab475f86f9237e04b4498825b1d893afe8b291330fb21a9417082ad1d7e46fe4ed9187a1f624b275fc295025a24c412d8ebea2cb461cae890bd288a45928c3c129230d468e26493c70a85461eae89186a33341dc0795187825e219485e91658df21c042a1515380d63f027d8c46f1f61422e25a80ff211644ea899c2b50d4a)) (q (ReplayFast.packedGroup 6 0xb2c46b439988ea0bccb308aaf1f0e14a407c80c11d322354b42419395c21cbc15387bb16b6023c2c08193277a0e6446b9465114e140c75f8461072a1ecc3ee92db14520b1c18bcb5b277a160475f83f7011e458c30d83950f6a3fc494280d70f621dfc18288a70d4602b407f827b04ea063418b869d0e8e50846ab4747a26247a4913469d9e0649c2281c40321690e561fb830507290c5e45384c3277a10445ad84b30f420da48bb8ebf062e0fdc18283950f6a3fc494280d711190e662c0808f09661cbc07f8ae1054e09ec0db818f03661d7c3b2877f0e921ee485992e501ae140c34e86dd292a1d1c13a847d073210747184747856a417c71d469d8d3a1a9471d95dc8a0712cc57082a70c36384c96a4193854e2b845ad8581011e131c39780ff04f6104c237819311ae063c0d987650e924b9406b903d204610cc36286d7279e34ac7939168832711bc2c0808f09661cbc07f8ae1054e09ec056819320465b2c06b830325ca1d1c3db8399072a0da41fc83f722ee2d520c9c0ad054e11bc6c48413098e1b1436b966b0a0603847319227018639cc0c990768a0711bc219850300da202a281c0ad297a140c06147bb95c20a9c5ad8ae1054e3fd4925872f01fe09ec259808f0b020fb41b59429072e1eec3a592e501ae4b52a14c3f7066e160404784b30bb60dac1cb87b10f761ef43a5917325ca026406b840f277a11bc8b884331016469c06253bd944e04ac5af4ff5895e1cbc07f8ae1054e09ec9258b5b07da023c2c0836b072e1eec3a592e501ae3fd496ad0df1d7d229e4538a309feb160404783ed08c23fd4b63916296b7288c0958b5a9feb0c8c257808f0b020dac18283971fea1ecc29287dd28922d9275fcebf16a9492e5ae812b144938ee16182c5146138de055948a9c6b492caee4ae1859a2b826c8c0ff1b1b198459b4b4181fe2cda59ec1952b1e2cee043811e95c3049459a8ae0966f1a8c0c782c51e7648da59ac0ab00052cce23384cc95c33f4c090849b091a049495182a721fa234483b80ab20f65504973803111270bcc38f86d1019a0ef4207472f854e25a4449872f143a56fc5a08b3909524a5c5708d8d167a198459d8121024a43f4468809901562cdc59a96410b5e2cc4ac1962507d62cca59dc661252e2b8444982b520f62cc4b208b35015656f4ab68b3b07ce49d26c6c2a70e5e287494b9009032a224c38e8f351b1a327cab680bb1f551cbe153872e9b1b00949cd8f7d0d25362e7af83bc9b1312e489892d52d9508466c48d8b1c76084471a4d899b1236441018e369b1308741028d889a27344c0d48d9c99cf339c6c693458dce135c94452f1832e065426a96a699cf50a46738148a4473e1c4419222a02f4b5480b50a781a604227d5cde11c6606846a04d25a44e346668c81af2c09346668c81a31a4936ee6dd8dd29cb339bc9ed81af214e06526f7c00901a63eaa6cacfaf2512034430b92e709721b7268bc2a70db212e463e8d1698f30b244a94c7798ee31e26c9cfcb24d6059a106cdef1b2636541068e589b2708641008d929bdf373c9a28d7a9b773a240d18e2498fb001c9784c7798fa3c741028c769b5f3c749de4da1843608746bd4d8584323682112cdbb044a086c10e8d84844b36bc1128deea853135426b9123a246066aa0fc18f058a38929fac4fb0dcd396e72d8e689daf18c431e854b1dad4fb62828f80a79f3d7c0cb8195254a021c9e74fb59f6a06529f5c2c5058e247272dce8d040a396a747c2c71d1d4f9e0be9042a7ab00940a053d188ea41229e7c413093d4f360d18d9ca783021cad953bd9122127a9ddd28909c203440768007033600bc01489e9126a4eec70482c304ba259c0a8894ea777034494480ed09c2001c014802f033636a28bfc4d322fd481e0079206a6b314547e09358a72f0b3cb265379a3520d229accf3526a33d1c2ac53358cea095c999d6531132049298ac0e901e14c3e7e58fc0a61b0b148c2530181f203c423780eca5db2a9c4fd82c915b94b7e07f95cca5834a8c09294c72cfe3e1255dc6690e0d143655d850ca4db19a40bf8706a45312dc2369016a3eb39b40b78dd8a22b251c096893c95eb11cc88a4af380d652cc0c184fb03112bae20582cd15d34a8c7e9958485e3402c166883721fa0bc45758af125465894574963324da2bd2576c49b091a025420080ab076e009c06242f1859a0bc457687c181560492178c2cd106e0bc44688aee85e32bcc1b5838312a61f047f882f115c20374857928515ea48a457442f1a01603ec578845f08222bcc16682f10ee22bdc57c869f294d1f063e08af1059a59bc09291f515d12bce57883eb06d62bcc96f8aef08be524c3ed87bd25814b7e41b92d3859a2342960c2cd266e402c04c849d079a167c2d3956315f14ae6166927da54658ca936c953025e2b9c41b812b140e0b3446890fd024a2bbc03080ab01e22bb406b80e507de43fc57050eb86ea43aa861c06f21854916352870f0dc5471e95a80f091f7471c47d52279bb638b40d08d3aa44738249748eb6a4333e3c12a51a3a3460a4c13e898ca34725e41408b3ca34351940cb4e739e623332731cf271f7d083e1078e731cc608046ef4e73843608146e6420f9ce6373c1078e58a2e312e4a72516584b20baa899c5390d253fae23a8fea9ddb009c776511189a64e5a5cacb95148d) (q (ReplayFast.packedGroup 6 0x592c223948d24e5078e07e808d0a062434209846f1b12408c95e80e1060e01f47938079012636ec61381190b0231a20e3c13f0da21c4c38e82ed0e3e1b4c15381c703c609b4429831684db09b448b83168a0730f41ccc0dd095e4f74857426d84da244c18b426d84da097418b84d910f614bca66958a862f049444590fd2a8200a40178d2484db0494090826d11665654237847317462e2c2928b6c84db04949519297111639641368eb683c72a6454e8a93126a12a483d8a6707f6414c3ee87df0a5a42bc545846f0d0a470c12e8a02838f04fc38982a715c228c209fc2a7027e1cbc57081e3020203fc48f413f8e3a0bb436682a70732071c09f83170a0604ac163876515b204e434e8dd28a070bb418b812b174d0c5e13d831702561d943a38ab8827f071c09f871d05da1c7c1538503152a1d943a389fc8a07071c09f83990d821b4438e82ed0e3e1b3436982a70a061bd43d687650cc203fc3a389fb04f641ec34e89f51a4a023444647ad8eca27fc09c907b0d3a15642ad8dd88deb1bd43b28f5f13fe220c09c96cd1bbe31d463b821d093e4f046bd46f58cc21bd43d684a90eca220cb66907b13ea156c1fd92568f5b1d943d646f584ba1bd43b289fa8deb0974330818d01fe1a8c13d84a90eca41ec4fa90531fc21f6c10286f48f5b22544fd45038e3a0bb41538a410f5a140c3b289f1112b220cb6647ad854e0bb4368871d14821eb43b289f11f0e0974b6647ad9d6e140e12e876513e1071e09f83990d821b44389871d05da1c7c36686d3054e09ec281889511ae28fc50385a9038e3494511869c838f3d7c0ca8f9b038e021c3d648d782562bc417682c91a663a2472d810d035e06a46738dd2912b09ec44a812b062e312439f8b24912b03fc13d88d70e7e285c44a8d251d6e09744f68a23a39e470c9a294ac912b3d7cac78195032e030c009808709b613840fd8ecb04a2470c7e0473f858a507c2d48f9b1d15140e9d7850301fe1cfc44a88d7942a363454a48958e7e03fc046941f142e284c330888d20f6282a446c4a907f614948298fe124ae1f7410e874302291cfe0958317283e2c92281d3af111a1cfc0958af1174a52342d48dbb0a063a2a39fca3f148221645038581146e024c44a873f0c521fa451d4895812a024c2ea8e4b21d641ecb4b488d912a22347258e6f1d563e0410d8dda912b04aca468e88911b28fc50385a91d512206a468a3c827f1b4417682a7027d02be0578124827f4a5444092a3027e202eafe87bb800643f209fd4c7258204fc69287b78052550209fd3e71e264c0409f95888f6b594496043998e3a0bb4366827b073226244ed8661062e24b409080fb166e1e06b28895e8ebf4f6c6e7431782020b1c18b426d84da373c0fd84d71f01140e7258f8087331c74176871f04f60e6494b888102420494281898d283e258a281c0fb0cc2140c4c58b3712c1140e33080fb0ebe2cdc41b959508de11cc4ae850312ad1d7e41d959508de11cc4c389810a07128c3148fe087331c4c38e82ed0e3e1b341538399131a24843af87810eca140c49d47b188de36223c0c25d0eca24ea3afc98b12a616a416495d71d1a3a2c10d821d1c96374c3738d98873309ec3518399126224bc330875f0f0211ec9298765124a4fac99747818cc22cdc48e8765a0360544a63825701a250ea3afc91b0e8f0974281c1392446373a18bc6a3062e1e048bd43998d46040416383170f0e41ac3f1882728ee1bb437789e1087e167c2d485a725b6258c4e4906113790c5e13981ed1cb5078e368871d05da1b34153827b0e5e2b84351831712f2247ca3b82c703c50c5e570871f054e0e6444a81c90731064e0e48ae1054e1cbc07f9465114e0e643978ae1054e07245149465114e0b1c0c984bb09724ef47fa8503062d0e663978ae1054e28a416386a304f61b34176871d0da22d948bd81e3904e41ac13a818d1b761a7457993e71d0e39a433d8e8c83932b8415385db0e5e04ac25481c9114e1a8c0f182b5058a235c83d82f31d7e1c741fd9053145a3d343ed87e10cc21ef480187fb0dd610542cf8a2520c252fc5ad41e3854e2b840e488a70e5e1a8c254812b01fe09ec0f1871d145a19842338b37265e208c46b8ebf07e601b4a5e8a2483932b84153872f28ca235c0c7946520be1c4c71992f1275e075c8d094951f363784b2580c31f8607220f1cae1054e1cbc0f191972bbe235a0f1c72f0d4612a40958ae1054e03fc13d8827105a1d0c83587e32bba414c46b8ebf00da03c4a5e80d724964b941f9954d1445064e83d8ae1054e064c2ed872f01fe3afc89088a703c6023417983990802492c19185a70e8e592c57981d703ba4be41e98e2e8e8f0a9c3978ae114520b1c1cc83e705e609ec55785290d3a3eac351818d03ae09d4061878320d6012c8728827069210fc379469d82825b24aa0439985e60a9c06680c900d601840eb81411f55078e1538ae103263afc1cc83e707e2492c263837503c63d0c06680c922263bb427f802701421b1c1cf831d2b66420a0f1cae1054e0dd495380951136024c00c84190e5e28a445382c704f60bcc3f493bd095e078c5b284751fe603e4ad980bb1aaa0f7c36284590d29078e45380ff22f619844138b370e86235c08a81e301ae113407a43998e5e2b841538a29114e03fc13d8d4107322d943308e8f166e) (ReplayFast.packedGroup 6 0x453a60dc4752d16477c60d40b3897619040594d9589f6141434b4c1f86ee30762c784bb08161fe4b4c83b49837057c7e0800501da03da60cc87b02662d7260bd07b14ba5584aa78a8b26d229da111c215044648725b5c3e500050d1e51382a116d6119c87c907913f220548e19003089a0d1c8c14bfd87f649d25fdc40729d52f160958a8a971b04ac5444b8182562a125acc2db115646bcb29812521fa167c04c80ab2c4a2e445c18b810cb51fb638d87ed0d252c462d79182868f167c2d485af150a0d1c53b4a6b8cd21c324dbc093219912ae25590fc91c704bc5ba487d978a30645358c1711c626dcad88d9520160b340929595089e52b412b81ed008640fc5fd8c1d10fa2b2e072954090fb305c60d846717fa2e3407f8c1f16b20a1c43e90f92b9a2b2c162876516212fee4718c1914d654145fe8c1f1b2a306c3308c172b622e34b2895fd03b22c445fd88709b2b306453588e325712f166ca8bc49b1b15fca0b4bfd97fa29ac60ccc17025626da5fecc1717fa36345e24bfd971a56fc60e8c17094e0b5447188612b36049438c9595183211ccaf38bfc9b2b36544db4d998e2a44749364d95825e305a57ac06d15e9363609789b69b0b554c41641dd83ba3e126abc2cd21f9345e164809b22c12cfe2c08ea0860f039c18348f1967e23c2653c16702da0094a574b3fa0d225ec1408b3e91e32cbc5a8828f12d51b060558881080a1b04476c0cb00420322454c881256a032a446d2a706ea321236dc5bb0d8f02ac202928b07c11b0605580190d0b4a2c953426d8e8e4b9a126ce291bae067c73d41d9a0ea093447881d90e3e47ac9fa858f20b634946ca92f30326102c446860727c212ec83d82f30ebe08146b390cf076a493c1bb81cd1aae09b4579424d8e3e0bcc165824c88af01f47df424d8e3e416c0ec824d05e61b04363868503261b6c692875f1f7e3c046ca8d1725e608146b386c504aa115c79346db8d8e1c7c82d907b03b2093436082f31f36065c0ca93af0c0650fc63e86db26523d12342c2cb11521a1469248a98e8e3214973815f08de223406080f88d8f1c7c82d81d9049a1b04179806b0d8e1b6e06181d71a491b1e3a38f6725cd1b0638f82f3049a076482d93f50dce1a74792860b0c06134c579840504db077c89085d8849b1c7c82d81d9297616147dc907b0d8e23b463e8fbf03261b6c69582f30b16093416682cb2b6609b465386c10892106483b80f88d831c7c822840501920f6430441d98e3e416c8e781d90b1e16147dc86db0d8e4ba4342943d2a8203d422585470d82064a0ecc71f1b1a180c0ec871f1152416c8e7869d1b09363645491cf0e3e416c82186851b0b03c40608d249153473c83d871f0c1622344548ff31aae155c26b905b20860bcc078943b11aa09540fd87471a49355e25d85572b4613dc9544d0f9ace343c9794d2b8006220426380ab2cd5343e102875e99cf49847be86de990b0014006809698ef33a40cf8ce098d3563473a4053803a014a440c3011101319e7158d39034a39f262ece791a6a06947134b8b9bc233cc0b78e7496bb3a149318de096ab0bfc18083dd00052b7e93c8adf1bb6069c6e14adfa4f206b4a274aaf9cce34bc0d88e6e944701f47ca8a038ada1b8a4ffc285053a26220eccf9b03b20bca48bc07d0e7d23c638f840b0b1e3d7c30393030ff1235e04180c89153181c94193030191229ea4a91ed0dc522567338e21033e373a446c6070a1e182a445c4b90d4e18dc370488185fe1bd4001487ba63a3a123d6c5bf00064ed23d4c881291a284c1628a928f0b323c62e81a519091d1e0098009012d1cfe01080968e5f104cb1b41f98ce200640fc86188deb10141ef46d381ba1ea4857426da0f6525413686d30cda4422369d07b2ade09542ab84dd251207ecaa08013012e1b067048da11b0a377a136c24f0496186456f424d8b161b1c36b806b15e6562c29a8f57049618648704193838e0a9c13d872f15c209b4351850303260934163812b0cce2d94330852f15ca4be4aee878520d61d8c41386f32c46167c5ae84050c0e15cc2c78b5b011e06ca333c4752d1623c2126c50315c20a9c397826d0d46071c9f882f305962814aee906b104e45ec51684751fe619b479a90d320923ebc46a8254839b11d4b458fe30cce55ba0e4c1ed2be1064e1538ae10a06319c15381c70e5e2b8413685030d46072451482c7032606dc0c795dd0e7e16a43c2906b0ed2209c83d81cd039e1bcc8c0814b013619745b28d0f15e62d7412a84752c9e131c197824c8327140c153819315c907260e485038e5e09b43518ae1038e0a9c13d891f02020b1c281818d04ea41ac41386c112ee465caef89508d83140c0e38685a0f60bcc16581d7292a3e6c9d781970c06592c26d88a9287d140e281852f838e577a281c72f054e071ca41895084db44841364317804a4982136cae1054e09b20f1c47520923fcc7d795f0838f0a9c389813f038e045c0f1826d914e25f20f1c1c7022e04fc389871d05da0a9c0f189e904da1d1c4a7426d9322470c8e78af308de4eeca5641e3838e04ac0e3813f0d821b44389871d05da1c7c36686d3054e09ec628890d189a078c1368c3d08de3624b6590231a4a00c407083070106592c3a38adc84db03f406e84af0c5242bc3e3852d20f61d344038c111882149456e88f30eca)))) (q (q (ReplayFast.packedGroup 6 0xc44e780ff182e09ec60f8c3d0d46198459b8b1d059639a44138fff245e30ec09fc13f05e539a6a3b80db150630ac71cc0b70249307e1c18031139e03fc60b827b059e44847ee8c3b056207b411786a10afe48bc40a881d0efe1fec13b818f163a44e456a85270bda179c1f3859f01e203d4025844d08ba11cc8a58c070f4e30aa60bc3830062273c60f8c171871382607f84b5101d305e07f828b1c1230f433a82cf2242094c61d81ed0d4248bc40a877f04ee063c60b4e0981fe0a2c3308b37182d307e1c18031183d36be8f691ca983f273c47c88e7187a1a8c7898ff31e6a30ec011922f20822054541877f058e577460bd38d16392a1616595f0944f2c744fcd62f232d20e64eb947713a50a2625386a1051220e2455c675059e5952341ca270cc2119c35184cd104621c43ef82b514221f4c3b289f90a4e1a0a255ceed142100c643e88ab001e00c44cc8e690062266425582db252a257459e82b7031e3892018c4ab0062274489089d5094e41ecaf389a8895712ac4eb803113a22a144cc82bb182e25748cb882f0f2e307c4e98daf1b8b41ec4d44daf87f65aaa60fc8bf2cc225cc4a2827d22c9305eb2884aa976f0b349c68ae9838e0bca542c4ab13ae1a8c01889d110920b3494b93372bfa43f4090895d0132270cb1282c507e659644d444ab93ae24ac73982c70d4600c44e8907b135211941fd84ab13aa4cec3ed90032492465c37789c328322572255d07b13520b1c4e881e313a61494a7c8973054e49d49c6895c806300c4255889385b62ba2018ca851256275c01889991126274ca0d882720d60aec351884911c62574a3180fb023e41ec04c80ab1352591c4e14a85806239ca449c031095626646d789d50506212447188bf2cc20aa459e895d12e625140c782591c7112ae0188e69133100c642484ab125600c470489d6806312ac49582cd109207644ea927d13a6129c3308030895712acab089d6895707644ea8f4313a6040425394770cc220b43f1907b13524cfc4e1954f2bd22572018c2cd10925944afe84ab12ba270cb2089a8801f22ac43e8031150a003c4494b3585b6396c59a812486a70b5c26584750cda46349e890d304ae094c7d7851528f603dcb27823106a632ec22d48bf89964f1cb1a4893825e12a445f8bdf182e371416d88930d4a2f848cd84670b3e307c87e91af024a1334b128aed01321f6c5db922d17a137165ef8be50d4659445808dc52c5a465a60bc8bf1cb6305a568c4750d2e03dc56882569cb70b6c87e91af00c2127479a872b1f8d305e5f18e8d17be12a45f28727183e594458085a9232e22244138be11ffe19b4932956e801f2a1401888ab10fa04bc0074ae992322ba2007c28b117e003c60b82db15d1305e5f186a101fe2f9460b8b011b8a576c83588270dde4d2c2cf86c717a1003e26580ff29822f9460b8b01001e2cdc3308be0801f1fb40074dafa7c2396a007d3e1097611d4336871b001d306e95180ae801f0734b4591df2ade1aa41bb90011b5e095460d800f02bd311e1548e22983f0fec1f98bb71e7e2f4260bc8bf11c52a160188346912712ec23a93bf239a474c86082a90a1e18c4795924490c3122c24c83b68ef342b438886390ef110ae9f08c1e868f04bc0958a4c806300c4ab0834705aa218433a8fdd2cea594c9998155024a202c97580671f890d1e45580312ac24484254812b150a2a2483d95e714b900c643e88ab188e0d1c60b82cd201641ec21593372bfa41f4405849b017e02f4aa0803105de0bcc44987229e0704145768018982f21f4254812b150a2a1c545907b0cc2297482983fb0fb621c48018f0314210d1e43e88ab188e102c1a3842b859a402c405907d0936550404a9174868f04ac83d81d9081603fc52e8a8715122a2c4318661051e10ac1a380e501be2cdc50892b70192032c0499076868f07645448a8709520d1c44f8c17142110ae09581d915120a3c543866108ca03fc25491cf01e227e4025852b166e2844aa78a77267e0fbc2154c479e26311c7a18475025619b483d91c31e6a3fcca33804b00c2035c7a696e11aad3d3607f84a915122a1452e89f9051e1194829852907f61f743ef87431ffe439408a86bb218a02342b98a7708020efa789cf4303c71c7423a90d52092078c31882cb1e253d0e39086669e6f01b4a0048e788ea4f5c4734f258562500a789c66d21a611d48e18ff326b24a2412a4f038d4604ac5438a85230246442cf906114ed3c0638e95de987f465c91b8661187d311e35186a1188d3bb6545919715091fb625d93e10fd93afe0f695d89d1f0b14351962d22f13a36147828117c51fb6b2186410fd9371615b82c517c9203e70187898f12576a325d1970d4658b231cc80f0c72192c35284c927c2163c25d8dc50cde403c22990651e6e0ddca4b849f020e0652455c8ab130d39d60258f349ce704b44cc4c1f8cda1c6ca6c81cd183e434a734c12d125508de11b86969cb71c6c0e686a908ea02cc15490a29cb31c84aef4e3b8fca384e0bf91a491c7102c1b348ab90fa22ac4714b838a825144807956296b33f4cb2f4ae988162ba2455c12b147622ac2548e13173a374c5cf84671c7613343ed87bd200654145c18e5916b22e8a72cd6b12bfa2e4271dc3fb07e62e0c79f8b909c2704ac51d88ab15d5382638c959a9ba722ac95c4da18b0e) (q (ReplayFast.packedGroup 6 0x203e56a870f15de12bc0949097142628f407f82b7101d2bbe23a9407213d29de140829b14ed2b5620d82d91fba3fcc06895ed151708bca164a89a4ba3e3a53bcb391fd62ea217dc37305f5297627085d2944f02ac82e4a118156411a438c5290bd521262d5908c8ecf0a4c14d8b668bd30fe42f440b5a41602d400c436d880a02ac9624031806204fc5ef812f186d00c609f803117c204bc61c4031909221c4018812f06d91346330924286db2a0c58e8b9b05022e6c15b836d15aa097c175878f0ece400c8cb8c3d05b6594c092859f013213421b6cb9b056e23e409f91c324a61174603852511562d7c12d836d187a0b6c87148aba38611348e7806b2012019c06f90fd290a0064125887381460122438c031109259440978a82909304a401843478d4a1caa018c13f068e2f945ee803108ce4b6c3ed900310922c048cb8b74909304fc5ee8031068e2f9423392db0fb6400c424929529922dd241cc15100d606221a3c839027e2f741a3803108ce4b6c3ed87bd0d4a04fc16d919b024a167c04c80ab25362f42424c13f068e2f720f1c3ed198a16ac0f14839827e2f8c5ee803108ce4b6c3ee8fff198a2dd2333c13f068d130683f80a920aa589409341e38982205209fc13f1092078c49592b90ccd1ee60ca85708ccf04fc3dc866703b22752333c66710fa04fc0f1892b130e2124a8289cf2bca26a23dcc13f13a6078c49589870cce21f44e887b913aa56fc4e789d7094a0fe43308871176e25723dcc13f13a2199c43e84b103c624ac4c388492a0a273c4d48c2b04f657820f1c7b903b204fc4c389d11072078c3dc4839827e1ee44e7866710fa0fe425289d308ce13343ed9003224220e23dcc7b91e8604fc4e98987027e275435087b90cce21f4258956120f6275c4d482c70cc211a4a3489ce8f7304fc4c387b908ea2744333887d13aa12c483d8f3511ce470c4e789a914ee012c4eb894508ca5124a2f85291b591ee609f8987027e274c4ea89d10cce21f44e78467182d19c633882528d07149c858464588ea1c747bf934d21a2444432284b39e6e3d5a1e5d521019507262948b3e827f04fc0ec81c885e34f1c93e41c9827e0724166907d2016127409282ef1a5643f4aca9541295a08bc15841c9827e07640e48eec85a71014a4441c983922e3409f8f430cce21f4169812b2cde579452e42d3950630e4a3b9093104d07263dc9561027f0b4c5ce813f039256fc62186a3252e078c58f962f187d0b4e09f866710fa12cc16983cb173656fc5d1866710fa0fe494b81e305e22e7c2d484670cc24b6c93787db056a1ef434181248797199c43e82d3027e2e845cd83f910e62e8c1e58b9111560b3471c8aee915716a46e98889173d21ce5cd902f05aa2e7c092846725b61f6c3de868381324a5c05582f128a62e42169c2d3027e199c43e868307f21a8c374929710fa41ec16695fd16421754207843b1df60b1458b46838d464a5c51342d38cce21f40e4813f2b7e30f40f18c4508ce4b6c3ed87bd05a512ae26b855085a741ec99b95fd18120264a088c2e839304fc94b82cd2bfa202c95180032a8249f407282f311561c8a09fcb811dda072416986e90cce21f4259813f15060fe434184ab105a1f8ca24907b14b91a0e54186831e0256aa341ca83271a0a9c341413f83920b4c09f81e302562c7416386a3187258b4a3b413f859604fc9c641c997023bb4169866710fa12cc35181c910e62a24508828f0afa1aec543cfed232d21ce333887d02561a8c2598b1d18762094147857d10e50726333887d09660724544828f20f629746158a8283930b4c33381c910f928ee7f69476839304ac16386a3096630ec147857d0d7620549c6877f0596307caec81c918710b4e1698a3b22422a2a51dca8722420b4e77682d314761ee2543c12b187928ee5c08a3b0cce21f4aaa8717178a2a0c5448a87051e119c85e4bc5859e3f740f6812b18762c7414786a1058647f493342d385a651943dccbc518790b4e5c686670f7230b40568a3b10fa3bb4259828f05a62e02616c06d29790b4e3508c2d05a617340f4818d24ce20543bf827703da3f72616cc3d181230aeaa3926694ef0fe41fb8c068f731ee4615812b14ed1ee63dc8b8d971a30ea3dcca3b10fa33040368eed185a12cc1478b8106d615f49339287102a207c22087bd0f724062660ca3b081e3bb443e8c2d09660a3c5c0857d250e16646604eeda6162e6a616c3eb07da30da5c0cb81186d2c865908eed185a16a458b4b219642310a776c5af0b4e2c7a51dc0fd01fe28ea746c0ad1ebe07a2739c17f227d39a60f992b4982f0a3485e4aeb854e12ec3208f7f0b225722333c667070600c45cd471f8802032235ec5e11cf9199e35e8c17070600c44e78c37187a199c38f95e115051c7e17a87211872198438f8c3b096a0a3c35180ff058e4934a3b861b29fa209c3a1906b1ffe5b12333c3830062273c35e8c3d182e30dc333871f05da1c8461c8c1f150623e45754c1f8cc230ec25a827b0d4603fc1639477249a209ca7e906b1ffe09d435d818d0ae636ecaeb82390cf603c49cd8e868ccf0e0c0188c17186e307c3338c38983f0e0c018827b139e03fc35e8c3d0cc22cdcaef8b1c8d7b305c1c180312ac230da337c6bd0cdd305e1c18031182e307c61c8ff31e260ac411e822f27a20bb4af84c1f8706) (ReplayFast.packedGroup 6 0x36b23d6d00923311e4e26c84e50f591cee33a912b0d4a4b8c39d910d201e4624154478f85b62e0a3adc90923e1190e17f830116d5170e35284b922e2340481141778fb2170a0a3c177025204bc02282e108ea190c541932b0eb6051c16f866d1fe63cd48e1825701c259fc7e04147825204bc9958a290526104c43282e108ea19b479a91c31ba64cc4b3e907b0fd201644fd8147055a0964654845b1b260cd41be82d28eb7219438a829b27a1190e0978efb11f10a6e38a86690c86191c319900f1c2505de0228129025e0b8423a8eed26563bec14d886514520a4c3368f35238641ec02589fb14be09642948a3d01fe05dc54995cb15220ab47ce41778d460aec175878f0f261dfc3ad82732a8a05da77dc47509964f1c7f980e128253bb647c8a829cd312d496f4e5b80de3f9271cd1d91e791a46001840516a9190e23686430a7a1a426e9c46d0c8651c26d6c3e922e50c5607383148fef16aca8d45e58bca456c3fb847d206134ae57794f2998307542ec4cab88da191cb1c4c458b764692621d3290d2d30be1f98e9e981319b4236939c91f323e41a94bd18b5e5acc9a547ab8b3e38da313c5af0f56189a5cfd3c70fd1035607080d4973b0f7c00147fda2621ff22f4c57d0bd12d7e5d5818f16511fe6236863f21811db63368fd6846f40842aa41ef9ef216520e6d00322a9052e00192b6808b04bc0a591bf029601145b281cd174e0aec5ce8c4f0d4603fc06e84c3234612bc2089651164a07bc6248237104e1d0c29687af022a0da404687f916be308a0f7c14b039a01145b28ba705761a8c06e91a3095e465c413882f20d614b43cb8f3322ca0bac0f788770eda470c22e84229543483c3604a8b973e090a022c12f0089077e07e80ff148101160a591bf029624240e6804505c22e9c35182bb2ca222ac83d8b2510ee077cb168237a6961bbc61882278b3e1b1a0efcc0d0e5231242ac85291d4d07360a58045025e31420a5c237185e30240a58045025204bc550871b27a218c430d90d30a7a11d4b45866d29b20b845459373098612bc2088a29147a219452f822701ba03fc35181cd21c243b423081ed0846094c12a87c705be077c0e887a106d215c2550c12f145228f45e88a90951719b423a854b271e1a5c30990f2844f12bc5148a5f01ba0a4c12c8461044d08de0a5866d14ee04a411b4a778e363faa11bc2e1008a052c604823715424f1c3368c2f08ea12bc09790972c2a03e47f9907b14ee41dc06b8a5f08c22e3430d93d10d2e17fc2fc8a8b05be027c06493ad00fa0abc56f4a8b9516094a617c129185d08de33684750a964e3c11b8ff2985f01146048c2e987f40cc9b14c2f825e2a4a615cb1704ad307e04c83e09813052c60f8c088f5b1eb4180923d0005307e60b841b08ea03d407c806101da005c1a94c178e364352604c045117e04bc20d8c0912160d4a604c41b2ca230243258b9d11360d4a604c41b121a0d4a603c49702452f4615d8b9c8c970afc15d8af0829704bc0a5829b1206106c1a9414b8296192c5e8812f08ea106c0948a290cda57b47f991c320f6106406889fb14be095412c852926b232ac58b4bd18996106c5dbd3c706a7132c23a941306a6041492f464b825e11d40a58045025258545db88bf14260afc3258a3c978b035c7f9480f962e09520a5c14b2ca20a6a3cac9032c690a6e097880e8297011414d812f02522f1423a841b2ca228a451e8a93057619b4af68ff31e6a470c83d80d1009627ec52f825504b214a40a582eb02ee1d743ca4bc585020a4c59c429b853604bc09496150c822a8423a841b0cda59449e380f501f21a5c83d80d701ca012c83b85231bce297c230912d14da12ec0498379077a2e842b987a714f12ede486941315252e8e02c80f8974312ec80f4b9fa172090258bc45b1f96573a1a9c4750cda22fc7f995ed20f6106406892188537011420d82e10e4e0a6c097909714ee0d4a14dc04505c21c9c0978129173e0a6c20d8353acc20d4c33690d3117e51ec58b4b9f9fe641ec06b84af05c21c9c5488a9314be4f4414d84610c362e325cec29b095e18b47f7923a971b496c2114045808a2e348df4b9b86524f4a5c6c12f008a5a845928ba7056e2e6c1498b8d02fe0b8416d919b16422e9c154930497372e34022812f16c92e461168d24971b01148df8b8185b61c2c09293330156000c4554b5f895e0454942808d254230323ddc0ab0f752cfe1298e6903152ceeae181988e1719d416d8256815f0b7433e92a3000602ba1a3c67505b61c2c1a3870c8ecf35a48148e22808b01143b34b218bae4a0c59d40458fca1c5433482e1008a46942d885bd0b7654a49a985ef0a7a000c0e682b302862c7e56f8e4526591f9648c87e4963b1c5416d95671b3216ec0014a5d89ba2972577c5cd0006405253bc28105362ea23b3c12f0ece0b8453b804515de18f6387863c95df240c17081291cb62a3253bc76708ea240c84f880f82522a323b3c12f101e29dc3b382e1008a18f6577863d2cc211d4334869920f64742577c6692add1d9e4078a7705c20ab43b38e8495ab0b8459a4a77901e19a40fe8a77101e19a47f58aef212e2b5440784750cd21a5430d869915de12bc0948a13147a03fc15b95cd03da470c58bd35904a9203e170870f101e1d9c0948b351fe641ec5148a3d1522035c52f86a11ff5))) (q (ReplayFast.packedGroup 6 0x1fa2183cc53189a15fc608890d16d20ac41838add027214a46fb8d1f1be90c1e183964b010649ea0bcc1390a5237e43458df481732da40228bed01fa045c6288179062631343ae813f095e03743698629215e309c3e8852d0e96201c08a8c41011a2b74b25806b239e31f406690ab0802054c0a880b88ebb2da40bc8313008a2fb42378d890eba071c83d846f0ee91d765b4907b08de470c3ae4775a38631446268c110a4a2b742ac87768ebb31446268c110a4a2b742ac81391be90c4e02281d917d905e66288b69008a2fb407e8c53096a18940bc813f0caa037436990af184e1f447f8874b103604549d886b7011a31342b981af2a6a44c46ef417996d23144629862508de05e462691ef103e206c3a487d318821d7456e8c11239e0c2c06b92e5184d05e62378b6918a2314c3128179184e59bca488c1110361f4c3ae417988de2da46288c530c4a12d418584b7062a30440bc875d100e1d0c08a80d71f6210cc18991cf09ba568c56e813904ba14ac6f5475daa2a470c56e41798816189404695392ab6012c56e813904ba5454295880d0eba05e2114cb69008a2a4c5f682f1008a2fb45498bab01fe24346288819027e12bc06e8629215e440c166950520de1f4462981252546531cb3f94ad18221dd43a596bd197a07b40fd8f5d0452045462684d7034214942a88e54903301145f68a93121a4b4a3f9c8fb25091bfe5c28ab90a561bfa3e6d4c72cfe057a0dcce0f0372388a3e2c7d311811ed63da85a90b4e2bfa3dacbd50b5e2c123c8c2cd0f691de639091dc8e0f0b145e846ff84ba3b02355c661246e1f24857461d84ba3d9a2e4c6a10f95168616b907d28ba2daa2a1c25d2355142631684b51fb50bc616684cb05e1073621f81cd10290a5e3128293896a41b2140c6770dfd07560d78eac825f19246804045825e01120a3c17f2a3d04a60bf908e808b04a40a38297008a07541498a3d050203fc351941b0576209c835827303da01ac0a893fc85270a5c022814713f6097c1498a8308c628f435182bb0a12435a149d0f5008a0a5c4fd825f028e28a41498a3d28360aec87745098a5641ec52f41d5852e284c0a380450cc228f41408b40828f04a40a38281052e28f20a3c1290a860a5c022814715261a9433a850929e6547c89c82d9151a27ec383852704be16845418b6d1452590c12b8e6d1a564e540ea84fb0ebd168689c89fb04be1a94a8f8a8d0a4e53cc2e486aa8a130a5c4328045142618740358509151a16845149057150628f415b91cf24a603e403380d701be297c22685250ef229b494291590f9a29e43fd94dd23b253842cf87c48ef3590c432879114f21de404994dc8f2316ac3fb832307e21fd43bf87bd259e57723bcc4bb0802444c8da914a8b430a5c022867504b61de454185a1215e07b43e882530f2e589a3bcd5230c391426352829710ca0b84388873b23161de4a768a8314f229b42cf85b50b621e445149643103253ec6d690e1298a14223c8c29701ba58f49298a5e8c3b0a5c022814713f6097c51e861d151a149c736907b0ab1187650987111a4e1872284c13d0a821422183c06b28860c1c8e746ab88de12e47fa8e6c8a872d643c88129052e01140a382e115262a4489c82d90cea423c51e89fb04ae1aac12f815b11f22a0c3f991030a86035c29590df14bd1e465ac8129052e01145488a13147a0adc3c8950113f601548e7969b15051e463508045052e1e442968fff20b243d45414b5996b2051c0bf82e1211e04a414b8a13152228a451e804504b63fbc15b909896b34e9c14bc12f2ca20a5a325c0d723810a5e0228b590cc21ba414b90090702192c5c98af1283620bc3cb8f6315ca22aca808aa69ec7011412d902297270a5c022866116822e4c12d825f167222ac55c4b938cc23d8c1758fdf1725408e7b396c08703000c055888107012e4e330941b2c420f0c5d2859f0d8e2e4a648c0df03e64a7a623c2b525292d66b288b5896bf0484246945c96b304bc5af8b5905b62e040928c911fb92d665ac8b5f96be243459e829705c2408c4558c46a047011456e901f84be388280cc9b701992d665ac8f3ca02b19ec73e4c91a54607ec055861496b319d416d91372546574cb2982e1298217dca168c9116b20ab2807c4630a560c141f492ae8e07132c17f83010006512c05583e50e0604927fdc4b721351686257804508c6096c2d04ff5a596154a47cc6ad0916454423780e911f13fbe25a90889fc340947b84fd78d3e48ba2d0c6290b4106ce047858103653ee60c68cc8967f402459f4f7f88c6188c5c64c1f86d2307a7b3c4af01ba586a7b1d243057e43ba21dc3eb0875180638a8600913f227cb034f4d96aa4b1a1b3c79306cd1d6e049875a9e7b0b6c99a4f3384664d12451d6c911453c3625695369e03075c8a2479385fe1e4a776c23528dd13c600e84f09adb1c5c6b64999827e266218ac46f0629374e016913c828f19e40a34dad8b6a16c42dd800309cd18868e685b10b6a55d40018fe285f30be43104d9388e63c32665c4dd2bd5208625888208c032d54300410b87d2042a654c64b2da1109e2828426913f19e444f4c3985ba05da5c1d2cb0aa1003619a800d02110116097804496d70b5c60d48f99996139a3adc40b1ec51cee388873a808b051c8df8045028e1d6c61c4811898e19dc40847d986d6) (q (ReplayFast.packedGroup 6 0x2d605a811e8fa315f43e848178d3e198440b8d709dbf07cc4074ed988c6188c5c6c4ad17193b06160891c9d6b14ac33f4e55895a197a71ac96313d216bc4e44351895a188c23183509c3b2c1c5858b09160212b467ec4630cfd070676c8ee70382390267dccfb19f9386e02289ac9c2f157c7db4d499a9240cc8034de99bd20fd41f58bb49c1b113422c93409c1301149b24df997de01144f04df79da2267a6fac03113a137ce5f4804513b537c601280cc99fb3b8c67e833d1db92e7617f830117391c1627a87049bd70f74706832f244137a65dc83e917a51c1683287049a9313f4ae241a19be238f40d08d489bcb442c8954d53835e354a6efc12b14a136fe73e8e6702ea33a26d9c2c517d91c16a288704960b25840228b049b570094a474da7891a5aa26c0c46d08e23db26bcc48b2339340624691e495832b04022894899bb2f9c02289d899af2c0c022895e837b386c72081bd1dcd05960b28cdd1c2d059666b81651b5637a266bccd702c633d267fcd011af23b040b18df499f733fc76f833f19f533fe19c833b19fd35ee10c8de50406360210cc2010432369a6bcd31b1a01068e0d18ee49a3f347c6fa8cd702ea37a268fcd1f02de05c467f4d1f9d8205cc67a4d1b882642a2680ce1d1b7e05c470b4cc19dca37cc0d78d4c834739040d18df2997b143c28b869897332e645254ca78996116a63dc56b0a363302636c02b00660ef2621c17f2395306e16c94a497ab188c09f4b93996e32bc20e8c6c86370cdc18d4b698eba21ea5b2c0250a0201ac0a24b5981063daa58cc12d125d2b961c489a487174c8c96d40758be646ca00fc07506720e2c276801e950713fc8d34817902e515a53ccbc717ba0c145dc4a6d92aa063c4bf4a29ab02268a410c82111f723ec15b82bf132123ee4a982bb12cd23e6ada8eee918323042d385a912b502e647c85a9017123e661a85ab1651234e49789310a4a2492460c9e512ce16ac4e64865a88225fc16389a2904325544bf82c513452066115892c901b2e9c0c78b24900f08ac4ed47fd933e188c4cc47d189624c1a37fcfa31f2510fe21f86ff18951f167af83b5077600b418e84d51f2d1e4626b84e10b2919fe330869f0cfd1dde1f891728eeb35ec9e68d868e974e145244481895e52c43e88ff10e96206c08a84810cbd1d8e5ba8b7b0c462df23aecf9516b91bfe2c08c24887f15fc2c18c2083bf00a401195388173169c58c4069817201a40ef8b390d460a5c9c68ae5058a2d04aee866120d62d944138f43232e2d8a14bc1930561077e03481df08ea0a5ca0182f11e263cd48e1938d27aa1ea421f8ab9154e2b5c7048ada887f04e46e8429780d2077c78982b083bf01a405c843f20f64e3414b91c3239e01ac23780d72bc20bd409f8c7d21561ea4257819502aa1bac23594bb1d923a0c0468629174e077c59286a31c691bae0c5927b15be50e4a73429780d210fc9c6907b01721e443d4829715b204e46e886d3a7aa050432cc02f01e10a5e33082970cb207642ac86ff22f62d044148b0d0f8a2a9a32ccba916822c9a31fc6291d05142698487fd028110fe03482b1038e10fc57982f30496368a21fc06920f60ac40e381d901721a742ac82f3059610fc6248c0d15b214a4848443f8cc24bf455c8b41154d10ae5698b16884b135c32c43fda75e2d72187c46f036b44c480b41798cee234a034c0b9008a2d2c0348bc7036a293c07e822b17d205e45ee80dd25ca1d147f89285061d05e60228bc704562fa423a817917d63d1431f8f350cda310a0dac04516962f1c0bc8beb011e23140da9661157e04e41a9847520124cc46c480970552346a0dac04516962fa421f83fd17b905e604780450d3e160c940881f103a1d243b18179149e03f497280d704563fcc5f44179808a05e45f49661157e04e40da4179808a231414b843f056a23445ee4069808a2d2c0348425149e08ac5f484750a120aa48e18f351fe657b42158abf00da4f540688be702722ee475a81791bf51426022822b17d211d45a584131b1218fc40182a91af2470c79a866d157e1a5c09c8f3718f649aa212c045118a02e4212850906a62fa2284c0450cc259445bb8b41160510fe06e84af008a42bc3e8874b022a03fc5bb4425899602e48048b9f07fb01144628be90cc22ddc5a085a1160501a60228b4b01722fac25a806917ba037491d8f7f08c22fa4187cbb9056701b479a4069808a01a452782b3169611bc18a822b17d2200c0a483fd1bf604e418743fd8e4e102c212954f06ea16dc953840b096e2314189955b07762afc0af83fc884b102c18a880302920c2c25b846f08262d2c46283132ab62afc09c8c7b173e19b43ad8f8f07fb17e46534069817201145f5869f096a2d2c46286d317ba037491d85090c5a3dfc21f8461102a207c5f48bb9200642cc8aa86eb084a0ad42cf830307fa2f4c2d385af17ce2c0c203854906c201a460d46d3808a23148f84307840234b2114c0d125cd02e6022822917da02e4789804517da02e45b48c53060e04fc06e862d1e4a31349d8881f21665a4483d8c10860f314c05c804517da03f41838f25189a16641588c270b06023c23a8b691aa21b4c7c0866d1b291b4e6138583011e35443698c2707ce0fdc85a8c108da712d4410811501ae50846d94307921a0c2c401831502923c9418383138126) (ReplayFast.packedGroup 6 0x37e4115886b14a2244e022892e90d737e487a9651160a21ac8368b7890d741a4162899d230a2f7a33fc19101b21a7c13d90f506a204fc3fe867f131624bc4f08a3b1ca919fe3fe90f5027e117c253812b147e2a5408c867f20f6473c2ad4421a0120e0483b419183220d4623a80731fe63f7c11e93d105da1c9a173d5bb20a5064606c827b032221ac1708045025a43d44c68421057e0b9c1a890232ca22572435c07301b21c8c0c890f5122604fc435898d02561ff45204913a1ea129c5bd87632be641ec5b748b3902a400c9f891788323239c0c84421894e011434f86612c324cbc6e2419180e61c8c06c819121ea04fc3fe842110d7188c9f88dec8843129ca618421103e04ac3f1907b20a6298a3fec2cd1596202a0c8c0d900e609ec0c88df7045622cc4914191a1ea129c0c888b3107a1ff4af98ded13262084239886b16d522ce23390f5094e00c488186230cfe461406b95f30a4e0ad416280f5287611cc12b8afb02a22af20c8d0f5119623244cf8be10822117c85e907b2ca222ac5de8b07158614a4162819081b301cc06c89e500e603640228bf312262b2c6ab95ac81b301cc06c82e1008a1c9c4c888b327a208f47f948b3808a0b84253827b13d2119c85e8eb3116640447fdc81f0fc6414c467d07b136522ce30d86231ff6275a06cc07301b22dfc45989911596355c82a40d980e609ec837932b08ea233c178813f08be42f4a61881501b21dfc7ef89351ad60b2c4b348cf80e6268c46796d4a0df1a84253807304f61c8c157968120923444a61881f0fc6414c07a8473136604ac533506d808a262a834c045057609ecb0c9061a1ea274282fd07b135d4176022812d1269416e45296348c3f26dc06440d98d42129c0958a752c2a21b491780d91596207c54087e306ea4764829917714cd0dce1b9861e919f233cb1a5059932241560958a44a0935b4c4f44fd39f1a472a568d5f104622b42473c2e1055d01ce15788e700e53a1e6ce8e95083a3aaa70cc45f26f508ee23a8239047603c26c6c97f11b304ac5194579a482049a2bad559001d0bee1f985ab11b1064607f86a1094e12fc1fd9053282e1f6c3ee87e10af215d43bf90451ffe1fecaec827525621fdc2f5860d03220bea6b5c1012091306e323846d102505de0bb8c1b0005303631a9188962b28444cb4b0f9f460eea0f1c0ff0d4212d40f14a918f2e540252ac6050dfa182a40ecbeb0fab01144ee47a7825629523c4cb152bca2c3a3bdc12d1261197e16192b102021e222aed1871335036625380d883cb0b640f244398b06023c25a84cd0fba1ecc7ff87d525010b56074843884ef186c31182d48233035c0749103027d01ce0398119122a09dc54d8acb25b909de039811913ce04ac6274119aac209dc03989e313ba214416793c30cea35c40f9855d126641ec8e780f113623fdc2ac83fb1d323a1c05f81191ad515761678fd3238e3cf213bd56104ee12a403982cf20f62e049e186751ae208b48e780f102561564532855b152e0fec74c88c31bb203040d78d3884ef55840398acb12164b745488c4b17520b3c83d93c30cea35c460781f3239e14942ac8e870586046459392b71ad501ce13b8073131a276c210956113c11086253884f2986207c3f19053135e11cc565806d00be552c98a8019027e481466d83f3139101ceab0807284c711cc950806d00be552c4db407384ee01cc4578ba715964b749c8407384ee01cc25a907b17024f0c11791cf0256298c54a855b1b1901ce13b8acb12124b745478c490afe1a8425a82e103fa41ec9e190f5181a08bc0f9813f239e03c42088461245e2b642ac804b20ee205440e85291cda01cc90187fb0bce1e9c21082630aba1dea13bd56104ee09ec32f89891316129c2bf8e19027e03a486f88c31301386625386230d6e207c3f190b320a652c4a8b89809a23035c07493ff027d197e32f8aa5a1ea04fa32fc2770cbe1a8413d862327fe035c86f91cf156215649e182311d49197e350865f21ea273a32fc9d90afe2a94078804b239e437c4d584691c321e9c4e295431372497432f4aa581ae03a49f2813e84ef558413b42d59ff604fa13bcacb05aa09dc83d93c30cbe43d41189139027e156c2ac86231d490b5616a87bb8f76049213bd56104ed058e0c792ff1c42058c705427784ee04ac5d288ad15960b3c83d93c3272e43d432f8b85046207cc0a8813f256e14942ac8623154909de13b865fa7864e5c87a8231045e08b409f91cf01e2188c7e08fc3170e065c6b342778d422b2c07e84b504f64f0c9cb90f503da08c411681f302b204fc31191030cbe39a4086881502321dfc13b818d1ace16649f489b7256e3442824c2c32bb507ae258928683cb19d40a881e503d5411e11794ac887312dc21c4c1b8b9a306a435c0e510d5411635080ff0f41410634f86a3131d40fe15389e6a07b279c0228bf497b3272c0228bd897e32fc402289e2a0632954022893282ef0b640bb4a2994522672817cbcf179645ec5b85029a6da0952812c6a304e908ee11d939b0d2d408e52680451255405e523804512493f7e3368fde9feb27e450c4fef84ba246a7efcd7101e93ede22883dc9f6326dc1df47078d461c1a7c9c2c7058a28227bfc0c31a4a4adcac74f6389aa4afa3dac7b52d9d27e635189f89e4b08ac4974ee583ea094a6b8c22f04a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c456841638e4211d456582f32c2a2e8c11e816311aa14f42d945bf8e4211d456582f32c2a2e8c11e816311aa14f457982d3015a16fc7af81e695e7000c2d9c019256e30fc2d99692954b3d0c05b46c78b3e16bc3638bd28d5f15cc6dd410b80e6042c43b86af20b12a3649a804514ad1abe43b810b0d5e22ce022812d12412266205861e8d5f21dc08580b7113204ac157869f094e09ec7a1898d1a22473c86f935d0d5e260244cc69f094e09ec51989211e86290433084671a22473c86f935d146a14ac87b8277146e0fd421c48778ffa0aba357c52b19fa2a9228fc52b19f91476390876c86f35944210410b82160aba0a8c3812c69042e08580b705e60b2c3fe8f4302a21a84039827b0462473c078805915ee2cac0ea80b702160bcc07891cf0596016457b8acb21ea01cc05d80c111022c6c04b84bd00f601fc35742319a224122085c2ed0472054403990f5027e117c05b8f430d42129c13d8acb06f2036400192b7021603241f3840b099a1f747ff8f151caa30a2085c15100e60bb41bc8239159602dc06c8003256e1e24128803f02b62aac83d822d0ffa3d0c350827b0182094c2f885b30bea042c118812b1a2227a21bcc2ed155641ec565878904a200fc11c822d02a201cc3fe90f5027e1a8425380b704f63f0c7e0819709a6137426f851b0a3e3dd428e8a8d1a32102c1bc86bb07ba205440f877f0fc6336c459812b1ad6259a28ec9b70a3908f69a98693047a50ea0b1c4751eae4e7c078415182c60b2c11c822d21ea04fc05b8e590ffa1a8413d8acb01b2000c0a892b701920f9c2058cdb0fba3ffc78a8e5514e204ac4de423981be07ccac3422d847208b4ac3415182c60b2c12880b71cb2054483d8789017603041298e6505e617c406c87fd02160b1c6dd425383d23e549088f968217000c83d8acb21ea04fc165825102b6056405b82f31cb21a8413d859f0be216cc2fa82311a22037c4988a6314fa26dc0858a70846343d4a1d82531dca07cc11884e7136e479a0eacfab292a37840ea8d4090eb176430247899eae35c407841638ffa02dc44c82ed02c641ec7a18acb0d4209ec8e78af300d6054c688823901be062c9e58019079617ec7bf93af136e520c3c44163913241ec05b8f4305da1a8443b805902c62bdc5958fab292a3e6c43a8196965708e4116943b04a92bde46a8fc302be2bdc269851b081659b20b1c6a1016e226417680731e8621dc02c90f520f62b2c13d93af017603044408af7163612f404b807b00fe058c357d43b287a03d412a844b1d9607d435785671ef2181a58dcb1b2876037c4db4b1b84aa07cc4db4af791aa057c28d860890ef09ec0788d1104722e2c43b4899816e2b2c3fe827b04a241ec87a813f08be2aac44c8af70a3a030c7e18fc1032e2a3228ed0f5097a2aac1288acb00e6025c642807b00fe057c26d84dd0a3a1abc6b88ecb01e92bdeac78f8522d62a3244cc40b1132220406480cb012601647e080190a3a4df2555d1c3208e473a44cc0432b1e102c25388991f0a2aac34884d30a3a147c302814504a6452c2b981f3260e26dc40f8da90fc60b1416384cd14160fbc50741639a2208e443b81630f112a3626984db0a3a166c5c8825284a3094412b822f287522ce53383ef15010d4615d8f9281b316fc74682d2816f02dc06c8ba9016e036440e80b701b227740398c5318960d4439189f92bbe2c9a06cc0b700e603645d58073016e036445986a100e602dc06c8c4d13be0d44391922f102a1dfc5468d6b2bbe2ca2546c7fd152522ce5f68795808a277a06cc0d9055d19fe52780451259036633f80b704f61e545468ba513b20b1c1a88c4928ee0a4c41382771ffe03623cac67f0d3e02dc03983510e461e544c48ba711663f5a3cac27b0f2a24b44ed857f28ee209c7ff87d10d6e09dc4dc479581fe1a7c13d89f91fae20543bf90030f2a0b1ca3b86ed04e62c9432e81ed0596094a3cacfd710361f4c25a8a8f02322a94330827b19fa341c2938a5f2a0e27ea33fc0b70cfe337405b867f00e62e944ec90f5186e1e54624872327e2461233fc67f055d2b0e4c4804516ed28ee2bf85e68cff02dc03990f5027e0bc439196830cfe26245788ba710ff3f5c2d4887f102919fe2568e03102a206c80187d3232e2c9441b95050cc2341c58640d99e2a308205bc67f016e0364818812d26fd19fe03980b701b219fc458cbf9008a27aa33fc0b701b22fc406c867f116202dc06c867f16f922c6022898e8cff02dc06c867f1162268481e941b105a1f8c87a907b13aa5aec4d848b188ea214484f467f808a12a433f8bf50cc21a8c039827b21ea41ec5df83fb0a4a4cbc42e8c471c3919fe02288cd2c6902de06c8073016e21ac05b80d92b5e01cc1a88723016e036433f827b116240fc499866102022cdcaef896491631a8c254812b13f22a6c50c866108ce0bcc15a932f104629941f98c2d14fd21aeb6b89ea8cff4a4c4c740b781b201cc1a88723016e2ec494b8b2d03232cf4a4140b780e60d4439180d904f602dc4f18bad18aa03fc3308b37252e2caa05bd0f5027e06445d780b715ee22c4565907b21fa2e2415a8bfc816f4a4405b80992d722e5a0c8c1910cfe06dc0c782c5167a0b34726467f859a259409280b701325ae44e5419193f20b3409280992d724a540558b1a81b319fc0c880d906a2) (ReplayFast.packedGroup 6 0x414c3ed90030fbe0fec29284bf14ae1a8c8bd80db23021e845cc859f06d202b41f291a9089a48020a8c057054e042c82b812b2046117c2548d8d08ea19049df8a570d4641ec5238f351fbe012c15a80b48217594403b40b587f6414c99787df0cba1114872919280ef015c15380b5008a04b403b8921123a063c08581510e22194c7cd8e3282a3011402b810b277e247482b907b125e24c449584a31242063c49288d307f6230c17d85730b0224a4493840109761f14714410b808a015c490891d056e0a9c13d82df151a08f4498941b105e1e5ca808aab123501de05a804500ae042c03b94c100ae20ecb1a898d20f6260482b89870946254c4c886612c8256f44c2407780ae02d408594c100ae011447d810b167a415c83d838102a201dc1168045031e09ec139901f0b7e19841bc847b166d16fe455894e86f3011413d941b10ba198441783ef166e1e5c07d9501023e02ac455894284e741ec022827b1366506c455882f152224fa116d05f00ae415c4e98381201232441bc80f101ae03948af8019137a028c20580ca80ef0e044ae896312ce255c22f84a30d46198441183f507de25644ad84bb0b1e02ac907807682170114085898b12a620ec83d9635130226341fd8b812d562642085cb8100ae011447d8b3d20ae0a9c83d81510e52042ca418b0512ba259c4ab84a30d461984997410b808a37e44f48963031e042a05ac057054e02d49c48d8d045a09cc4aa8a6d12460b0c08085bf13464efc1b946538e221a943cc86528b7f015c82b8999054e09ec812878320d63fc4413917b133e11d453b943b0166035c4ca907b250a264a139c22d00ae0a9c05a8d8d2712415c095902304e6295c9df918b0e22294c52586391492457483d901684e7015c1538a09031e03fc13d8f93204a1e1c8358749104e45ec529847514ee50ec05980d725ca2922116c057054e02d46c6827b045a4efc139851f92460dce115899e84e7015c13d82a7016a363411693bf20ae12a4095803114a22824529818f20f6291c29283fb11860bec2b9858114962924200837509761f1488983b52d32393a116c22d12aa29b44ce89a31042248c351919702023cea116c12b14ae29444fc8a0882c716ac87840b580ae08b4a608c91117e2cf4153905720f640241c08163016a268c5f28b7f17ee2f04254818f06f2504c45580f1089a2b14072852b0032028c7e8849b0dea2f6c80783ef179e102c60e8e4e816b41ec648805720ae0a9c05a897f1332267c4c994130946217422683f507de2c544ca40b5895241ec02b94c119220a9c13d825316f62dbc1bc94130cc25904078844d16e6039405580b509361bd2129c4a9097e063c35182c501fe2d0481284430cc21e1c8358bbd0fc6120c413933f06d21bbc3d58bd682c7015c153905720f6386411694c10702402464888bf161625545738b0716022bec0b1941309521a8c33080f10f12113406b82b522be208c57e83ef14222bfa116cb81117e08b402b82a70e522cf4a41825284c72d044fc866117dd094e83d8c9100ae0a9c5bc8b7f16f62dbc1bc83fb0a4a1e2415a90b0845b015c1538729160a20dc58388ab20f6543c2ac8ea682c720dc83b410b8d460adc2d49197104e20ac8358769221e073c07d920880ef0dd4200952d254e26da039c0fb24bd015e02b807700e6207206cc2632cdd01ce03b8057016e01cc48589dd02c6313c56582cb20f643d43c480d904722aac6078c3b00b230cc95b8adb095e403c44c8c2480e702dc02b807300ee314c5d486a313ba2c9cb1f906b104e0b147a19179189d01de039807700ae21ac039807700ae1ff4458407791ce015c43b938100ae02dc03b887704f6042c1b988512082263c4f38933058e51dc080882720d64094139818d03da2b2c165907b0472406c3c4822d05e636a46dd92b7018217c4129437390ee01dc08584a90256015c54d8467016e015c165907b01b22aac3c48a6514fe280402583ef267e0c8c29588f4821716fc05b407790ee015c9c08057016e3d0c13d807712ca263c4f388d5126501de0958a431432364454d405780e6042c03b879506e601cc03b810b17da2b2c05b851f18a2243416590f50f1241ec11c8aab01b230f402c8c11256e2b7461a86230a56015c44c8c2686e701cc03b810b0a3e31441b98a9313be2eac59490f51ad630f43bf8623102a44ea28fc07700e6042c5528bec86e701dc039810b0ffa2fb203bc2af021623143fe8077174e26241b98989096a09ec83d90f505962e1409f8aab0a3d0dce085807304f61ea487a8bd5052501de05b810b118a1ff434f827b00ee0dcc4ed884b125a04041639477104e41ac7ff90251e2a39540c689b9027e09dc237805506261adc4518d1886e712d43fe8acb04f641ec87a82cb027e03645558239045a104400192b706e6461467e82c714be14ac4fd437381fe12d434f827b151e30c4163837320d63ffc81286bb031a1aba1b9c2c701fe12d434f84c30e9e209c37686ef088e167c08d81e9078e3ee203bc10b118a1ff403987a921ea04fc03b89db125a257c33081012bd101de07f84b50d3e130c13d8411230a241c482880d164a2a3c6649025168251e43c3906b0efe111c3328753104e205408d86ef269644ec03b85ad06e5147e28f8ab891ab19840808b36918b2a9415745b390960114462423d8cda)) (q (ReplayFast.packedGroup 6 0x6c5f08bd708be03741f984cd0fb61f743de852d268e0f3c94c926921960dbc191832705f118f629789fb0d4a18f252fd05307f614a4a024a23acc219a423a907b0d323fa47d049fb895601143818bf717de12a4b288b07232e20b43f1905320f62ef243bc0ab2d691c0e80484cb173e2eda297c4ab055a21dc74284ab0e4e1cacb3088a10e0658d407c94132b3e041408f80bb03ae14ba43bc04510ee0a3c143847516a2233484f492ba64643c2483c2b12805241607880e507021ff2480d4e721d123ee2ee8e9c91eb1d647c1802f25dd239e15882f48ffb427c226900901e221cc81c452f85624f5493d44ab84a24f0c805849d23360b3479e8281227e1c64166812520161ff47e292ea884314bc9c64251859a4a8c178929720f61ff42108251258259fc07c80f1005200bca56818b05e603340fd85ff0955238e5ae8a2310f5235638b926c91a702ac8048aa0918b12ec50884511aa9228e597919715c52266166888f85620bba43bc04516f60a3c81e486b808a40f4584947517f121960158ade903b163c37291ed1d9120662469034901b1dfc10c4671808a0a8c1458b7c83eb07d4338480b9a8e19ec6b148079bc63b123f6c07328051f162cf90f08f6b12d482247ab8bb61ed23d4c7111bc91e6624884448f2b01cc4474793808a4252396c0730e590866351963e8427084c10c4789808a23ea14bc073052d1e0e03980688f030bb4733476b808a51123b4c073262d1d4e09f90228e9f415c3d8464d80e61932398c07303f50aae03982aa848f01cc123424580e60912124c0730491090e0398242848301cc12042b180e60ac2154c07305510ab603982ac8de70ec454146c780e63e1a357c073276d1a7603993708ca71c6c76b46458e3a2baa31cc0131bdd16fe1478cc8898701cc48040b7816e52d2260c0731515120e16b84c088f701cc34e44458832481a1bcc66b1995015e02b90c686e7015ca0a42a7851e39a2139cf1d111d098e0ec864483f313940fc4251859a202a11ec79311c508e693d8f6b2659073e07f828b166d042e03982ee80ef0bd4039c057054e01dc0858251137201cc11c823d215a26244cd892d0572335c329818f0b3e16ec4e2809b039e1dac83d873123c226aa11ec07300ae530411cc10b00ae01dc03993bf13b60a9c11e881880e7042c03b8057054e01cc496880700ae305c11c4073aca2015c085807713be09444dc8989054e16cc13d8cd720f658d44d589db0cc21c1c59b8073138908e602b8077054e3374085807700ae0a9c11c892d0456276c23a80570c82042c03b9057139e09444dc8f351fe6204c83d804b01ae148c89689aa8473042c03b8057054e266c4c489df04721e02128c057054e094413187112a5618e2131c057054e01dc085899b1312277c15d82510b6609ec3f689db283620bc1158797125a5404455894684a3015c1538077021608f4496822b13b6015c153807708ea2e8c2d99615136e415c25d90d50cda03e483d86d128ce47ec83b423daca2015c0858077054e266c4c48cdd19ae08e44ef93bf13b6206402b82a700ee042c4cd898904722e044ef422d89763d7ca4a822c84770dd420092a71aaa041c7814239831e0adc35185a9232e209c415906b0ed2443c0e780fb0202026408f892c845f0b14812422d832e06549d78087077a1354003872f0639042e02b82a700ee011408593bf17d2422c5c0810b80ae0a9c03b804502162fa41169651211508b602b82a7008a01dc5bb8bed02162fa4330822d20ae2f7425784110d46130c07f8cd72c7e1e1c8358483104e0da4b118bd3045e0b7c202878904a216dc8a9422f808a335c3308b770d4658fc8358827058a1b1c379422d80ee011402b82a702162fa45f68b7704f6098c1158cd72ca2293a085c0570cda29dc33680570c820114153807717da2ddc2d98cdd20ae11d486a823b01f23fccb0a8fdf17ba204c368804b01ae0394117852313f240a412a8cd703a2349483d8093177244b45e340db831e258a06cc3e7180a02ac1ba80c500c2447a05ac0b507f62dba05ac3f307f22dcc79f8b7081672bec0c78b6e80ef02cc09680450216015c1539445016a01dc06c8925047a24a419183ef20ae408c2518921267e1f6c3ef9003045a24c4a0d8a8d0e2250ac227910b2402148c94740b580ae0a9c0859057016604b481184a3008a248403b892f20f6249482987db0fc2400c3fd80b5126243c4a0d859f22522a3205ac10b00ae02cc0968045125e0a9c82b90230946117c83d8925124211d432093bf151a0aec35180b48167015c153810b00ee4e2406d89230472267411e80d9132e264c1f7837300ae415c4cc82a708ea190438d80b31ff2265211cc057054e042c82b80db1332128c22f89231b1a08ac4cf84750c824efc4d188650d4641ec4c980b59cea02d206dc10b00ae0a9c095807701b6294411e8a4b271203645239057204608b4529915d149254ac11c8a56847b131caa781f1080a0b4c05684510912126406488ed0a8d08e602b82a7021604ac06d8a51045a294c3308d8d0d464e2406c8a4720ae408c22f84a907de45744118a49056a12ec2c7875b047241dc3c4422d982e015a0a8c71b27a1036e02b82a70216415c09590230822363407f84a900ee0544529907b148e0fec82987e10ff6036c35294f32272167c84089f281b7) (q (ReplayFast.packedGroup 6 0x2d478983b988ea2e8c8e195ed0cda3fcc0688a8504aa0de61bc815e816b04fc05a96112c2a2b2c039800f20aa11d45d1845f0256003c2548a3f1486216434f801906a61f6c80182ef056a1bbc2d4938d140d0d4e266905307e628d49028a38816b01cc05a871d2bde3fac91f866b096502d605a847515962e8cb0a812b027e117c0078a9f153221b414790bd14ea26dcacc8a8123b21c7a05ac475027e585405a86a3025603fc039813f0822003c25484bf06a61f6c3ef877f20061e84872836907724e3410c8a1487732b2cb0a86a3025601cc22f800f232e131c23a91c31e6a4f1c9c680d913da012c8ec852907f64de21a9c47517462b2cb0a812b027e117c00784a9099a0f9c1a9886723b200649028a6107ea187c537435380e612a4007812b08be13341fd8353104e41ac10c80d886a7465c06cd07b271a282a05ac0030d4604ac07f845f0822003c25484bf15962e8c05a8827105a14b47ff87af0fc60da406c8a7b152e529c99f8019051e29bc53080930d76437c2b980d707710366254845f099a0f9c001812b001e414c96d83f314b629a40369018816b1a8c0958073001e02d453d938d142a0b149a540b5825601cc0079197016a4e3450740b585de0ad445e400f801e12ac06c804516fe02d445282db11a102d605a835329820f3a1a9c00f09560d4c0228763055a2df45ba80d916fe2dec05a86db16e62e04597865501ba0a848a384811dee0f9c1f59653235e02345b885f11a0102d61e7800f095601145bc800f0956011445290090fd212a41a9800f095601145bd8467016a13343ee852d16ea42bc5c08b2e879f12ac06c8045001e2dfa1a9cefb06a502ce38786a50166288a1a9c00f09560114452835284a7137c27185d116a9036600784ab008a1ba41e780d90e06003c25584a9008a22945bd8b75165e037487f9651016a41ec5bc95bd04a514be2d4926e864f14ac92b40d981b201cc193800f095612a402288a516ea402483d8b6f0a5e02ac08f848d092e126c24e8105047641dc5b88d6522be186c06b88192382532c394452faca2094a193c327001e12ac02283cf914a47c2193d65109561c0c007804507022dfc83d8327001e12ac022876316ea2dbc0558d65023e2dc424684970f810c9e02284a90956003c129cae716f62dbcb228b72826f0fd499d40d9808a12ac007905a816711d431090be80373db48678242801f006c469800323e241ec007801b079e036425580b30cf20114a6082ad064e2d2432a8e8281670f3c06c84ab0166594429740b38036234c06c84ab2ca212a402280b317662f0c5e78afd07de2172059c467095201146f484cd0fba14b48578b43168e2b8c3838b52801f006c1e788d301b219e42558045081608f4154828b167a003ca9d8b490caa3ba472380b3031e3b32007c01b167a12ac14582a9008a0e0c007840b079e036407f857504a60e64046955b026d094e06c8679003612ac0228ae304a62d4a09bc4bb0b1e207498481368aeb19e45a486550e4a3bda1e7c0d917020dbc06b84ab2ca214bc88180e50702324403986792012006c022941321fa006483b844d056a028c7e88905091a126c24e815d0dea0f3c2ba964321c21b9430d92690f8e14b480187dd205e37a466d4575979a457c5df452f895201142ba8b0110ba2f921e7cb812ca20e04648836f01ca402400c9077120a05747e8849d0936123406b80d90cf2006c07f84ab09520e0c205911f001e0a2c0469103022a1d043a290031fe221ac934861b0985036683d801b01b2234c00191f081b312ac0228e19003659443818b0717c203645a782870b9240f4a60825317ed036625580450e065944583801b17022fdc1458252803741ec1e784ab201214bc0228b4d050e231c00d80ff11921fa42558045177619e40189481073203745e4808d21fe12ec06c43cfa0f60f3a3fec2ad0ff90f3e255801b0a5e19e42548045079e470c8e7844d08de035c01888a32a0643fc5a1915f1689228eb2884671422301426690ff0fc22d0c5718b470ff6058a1e7d651003614bc33c83cf01ae228c018846f01c2240416d93d711a1240623796510702504a451c4ab09520114451905316860e4455e43cf8cf20f3c84180308f83127411d43cf808a12ac1e786790ab2594425488a319b6414c3e08b4301ba36da451c679095601143ed87dd0fc2400c29687fb215e2d0c4518b530f8b1f141a348c98cf20ab419387fd8e563a12297d07b14fe2a0cb5089fb00d60584804801b0cf214bc074803101be039406b807308ce03fc25584a9008a0a2c0ca8e85119213343ee87430a5a4b9408a92692196023430d87fd1bfa19ec67a47fda3861134035900900e62a2c45b8afd00321ff40c78fd102ae24047214a8b9422000cb3c4a83803619e403984ab0e5229da455d65117020e044554a7f803619e403984ab0e5629de1458e8493f7006c33c84ab008a15641e78073003619e42558b810e520a2c777452f970214ba464c3e7180a02ac092811f0dfa126c1f047c187ce3014a8180ab06ea0f8431ecf6f0f8114be00d867909561ca40398679008a473c2ac928d079f543cab28bba86df4024b288c9107025422193c28711e10be63448ffc803718f425580450a5e27ec3528bef2d4212ac0228b071196232425482db1702466c09290fd11a22d3c2cf80990156) (ReplayFast.packedGroup 6 0x470c0d985591402156c391825d1da506ce167817f07ba558a08ac0d902560a4c20a81b305120d0c08a835300ee11bc233800f2cde470c18a41158d420a3c25481370fb61f743ef87431ffe439408a86ba86870a2403b846f001e12a45ad90890c4a59bc40d8a590fa6470ca8a89f68513119c147800f09520a2485e8a2b2112207c3f1907b026e2982144c07708de003c2548b5b14de4224312881f10361f8c3e991c320f6414c62089f4836705e4007812b082a28b406c8a7105260a3c2208a952cde298c232813707ea1f6c3ee87df05121d0c872811587ea119403b846f051e03fc25484bf01f2420c02580d7022a0e3c1c381b30685110685e846520f6298a149c12b02f203640078a371482105450e800f00ee11bc23391c305264d742bd8a3e882b43d403b43dda72e19d4264907b23863e3c2e68b1682f301dc0bc9217072105e60078179252603640bc812b00ee11b400784a9146e470c83d8f4313e228d451f85290afa505a0d9c4410f6905e609583dd001e2a7c06c807709524cac83d8f4303662a5c0bc87db2b7228621eec12b01b2241c33683dd0d4201dc2368413001e05e420a8a9914de28548e1907b058a2984aea813714f61f6c263877f1d7e203a0bcc46d01f2420c3368413059605e454287651f5e4a2434b84d7265215546c984852cc91056147800f095210542329053217a1f6c53a95b9141910560078575001e41ec52c8a0b150e33121eed32b00ed0e662958ab687230b3c46a4293aac2470c52290f913e10366095829301b201dc237908301c243d433c8d73096e470c47a840b0fd20c4c0648083056249ea18aca2114ce43e44fa429381b201dc23786790826003c8e1907b0ab615641c887231d4d0366149956101b10a4e06c800f05264e4400795a902560c521c8c4c9272e19d48e18a89162d0c5603b800f09522a541858aac852701dc90b871702fe4fbc7f493e3001e12dc264966b239601dc40184b7001e3cdc18587eb0626510c7c681090102592a06cc0d9120e003c14992f485cf027c064429380ee03644838d73062a12dc007812b15360c2c2058a6308ca43d4516908306261fa407080c90eb647642b98a7d07de0a2206cc00f01b25b4c06c8723025601dc00784a914820c2caef82e681b301dc06c812b001e12a454c8a45153e530c40f87e30616414c53340d9825601dc00784a901b2290c51f8fd7103e1f8c829830b1469036606c819785624e3206cc00f07320a4c1c882b100ee12a484180e1032e186c8438815103e1dfc3f18219142a414c06c43999fea2a5a0cbc4b7061e08840fd84e10f22065c56f4391896628aa149d63b00ed08c6ab78693247e40ca0e7c5a914bd06ce54b905314c9058e311823081cb039407880250046092205ac47502c501de09f80b5036604ac00781cf148a1c64739800f039e01dc52241cf801e0764521845f2476287403981cf1482188c17782b50463555c0878292839f003c0ec8a4308be48ec3f68a1c836704ac05a81d9039e06cc05a813f001e227c11883538e3239ca118c45f001e08c4007845f06a612a483d82cb271a1d9413d8391145e2a7c50080dd0cc2150a1c8c45f001e12a42e48a3114423ad44f7435386a628bc54f86ab14310d4e2e48a31261a2812118ca2d0b922a6a0e7c12b016a59dc05a81cf00ef1c6403b41cf836602d4039800f271a073c54d8a9f1d1e28620e7c073271a41ec17782b5159603fc09f800f09520a3c35081cf153a08c431191cf01e250ecae6805903da0954122917f02bd073e208800f230a298c50b800f10d21a8407f84a9097e576ca3c818f0f0e41ac53885bf0fc6209c2058369267e1bbc53e859f07c20f748ec844d01be03d20d9cf43016b04fc05a81b306a604ac0078a3f143a290406e90ff07f6073a05ac12b016a06cc09f845f001e0e4451585c922422a5a1c8c1b3016a0d4c89080ff027e003c44f8415153628bc06e828707220e6487f8a01011a0f9caad441588be003c25485c92276207c3f190b3099a414c70283e707e628841818b9b14490d4e05a81b30e2e11d46b693ef02fe3fa479b80f8836701cc05a81b304c71c4c17a41b3816e02d438b807682c7191413140b58256058c05a813f001e12a451f8a41148a06cc50e86292be6073e83d8a348367003c520866110b228fc09f845f095201cc56581b321be017c06f801906a648143ed8a392006169c65086f083672b2c520866110b228fc51a90532be614941fd87db0fba1f7c31187bd200614b48728a43082a1fcc51c8a37097610041ba92a7223e26dc06f91cf0ab23a620b1c0b5027e058c095800f0366073c5188a9901ba43fc1fd8575a0f6299a0e7c1b3001e12a433081cf145642bc06e86291ece1f1c479825d2006148c4fe9237107228520e7d07b039d12ce4fc8a04839f06cc0e782cb271a0bce17984ab838e0ac20e7c00f0952073c5108a0b215e1f248cb41cfabe60fec314885d140906ce22f800f095228b454e923b20f62a6c21082e682c704ac03980b5001e073c54e8a99001e41ec9c68a1b0952003c53390530fc21fec3ee876107f60a2c0c7816303662a0453a84011cf5073e05a807320f64e340e742e7952a285c1738a62839f003c25586610966073c50a44b3801e12ac33086a3095212cc99782b5021512ce4fc8a0a89572a544fc8a16816b)))) (q (q (ReplayFast.packedGroup 6 0x258a080d07b039e07640ef9121020224d44978925123a18844354101839e076483d81df1562448408089e512ce26cc0c7957107f6273413c89c1094a16044614279898e10041168e4e820304040e781d920f6077c5588467097e1a8c310866129f25344a3b861b104e20ac416906b0ff61f8c163897712c2415c0c7813f04f210442518cdb03da1ebc46883e7048a1cb400d8369097616441da42c78d46119c83d81cf25b60b1c4b68957134a415c0c786830b5212ec13c83f30bce07b44d38573048a006c87542c78cc243c41fd932f0b52336c2508951213604fa116d1ed0459077e0e78077097251cc0eb9057061e41ec0ec938d0ab204ac2ad9235275e37220ebc1cf15d2073c89081d71e26076483d8503056a0b2c0ef8763114a24bc609841513c1077e4c6898b1322188444f41d7839e076403b81cf28e6075c176812b20f615642ad8ea683af2ba40e7c8990562526c06c80b71266263c0e7966113ce214415889eb28ee41eca91806b239e209c41689b105ea04fc06b852d0fc61c8c251915f1d8e4cfc4df897b1396077c06f8aa8839f195444c81d7016e03644f581cf13ce198482086550a1204fc251845f082225344c782b1097e24cc08082c728ee517c83d882707ce4e344d8906b0f5e259429583fb07de0da40c794d113c6272c13c861b254e16dc0f6815f04864ff47a9939b1c55073e284813f0946036405b894d056241eca01938d1362278c0e789648cab142409f80d9016e25344c782b112f60a141dc897b13ce195412e86291d85142605b80d921ea263c4bd8285129a04e4158846f0a12374232fc1b11d59169e0d28e2483af0b3c08540b78d62226405b86b1104502de3b0813f0d6201dc83d82b1271a02dc7a182ef056a0d4c56581d700d6470c8e78f572afe035c06f824b0b4e52141e583e7081610148a386f48b4f04fc3f59557109d075e35882b105de0ad409f80770b4e188c4c680db135e0a34af28e23137a075c9d795308b4f129c2d389351322259c146865e8b4f117c3a8828d131a260449d852b0b4d1d4634f845f171a41e406b8815103e03d480187e3089a1bbc8ab8cdb0ea2167ca858e3486a71ac415883530caa201474140b78d621d8403b88cf016e1d84358807705624e3483d813f08be129c33684752cc23fcc79a80d711e61a5c30d888f13ca15fc40e48f3a7361de446acb8709ea3cda467c6b1056204fc1a983b90e4619544028ef6911f1a7c5c68cd9051a15fc4c54823859e223a402c6230c5a25e23bcd32d275e2b7a3b0d0f5032d1bd64f489bd1c6a272434f843a832f548c0cb44379dda10da0cbc1970d620ac40a092e911060ff60158ec8832f548c0cb4353853e0a344b441978d620ac40cb932d15be4e349d7419787fa065c35882b101b20d4c209846f05ea0bbc9c680f90bf20ad4a4a93b9261e059c49d894b12721bd44a746ff81061bfa2a0d131081654d430585411f0105e611a81788a3b3d8440243fd832e1ac41c8c2b129690bc627d8f5883ab12dcab941978cda065c3908fd50a3a11b43bc93090d62396415883fd03a9065e17886b126560e4406c932b094e065c497891f126a15fc14f9307103e1f8c829907b1249065e0cb932b08da1d844bb896113ca0a7c411861b20f220543bf8d6b1315208e336956f0d2e25dc8e193592086252412b813905da37423b0c1972656129c2bf88cf0c361d8414f91ef11e63fea3b0c97d12a21d8441148cf832e15fc995846d0cda129c34b852311aa0a7c4799417119d23ce2539307102a207c80187e3104a414c83d895691ab25f44a888250b5220ac3fd8a3a846f200c11b482392ee25f42bf9166832f1ac40cb4621a7d61884490441f88be129c31188d50d3e19842d391572946208c413852d083e0ce457248d5936635944e04751935e04dc4de45a587d216942d784470ea1055e0ab818291a3262c4dd946b1359232682992db134922f6233866112a225b44bb85a907f649ba452c89f135e258c4a588a387f61f242d4882b0ff621c244fc4671fee21b435194f91fde435a436c953130224ec435c3fb0d051d8e4d989e513d214944a785590ec521a623290bc90cf12dcb32485981a209520a5c0ad029520e620c8ede903b27944d993f9129d1fce71c800308062d52299c40327ed08561ba853284273694109821503fe35f23f5c85300ee24323e8c495091e49ac87647c993c2465c4c647c192a2465c4b4476384ba39b23b0cfed104907363e881cd21791d161c494a28d6b15f435a92da8e830f744ee46ff8dfe067238fc5e31cf91c1e25a80dd0c5a59ca37ad46d23f11aae12480d10485191606f81f300ad18861638c788c3f174417742f985f258a208cc28f023201a22e8c27b0f0516fe22680f88b4f1984311955f22ad15ee24a90ed0a32329a2bac28700d1150e257900e8967044469e444188d2435a20acab129f10e660b0839887bb01a41ee8ba9050e2d9a1eec2a1051e2ce21c3c3df07c20cbc7e4434380ca030c066840327510c9e49c894712962504a40893e862b198492a4293854201a2144cad900ee252a08ac249022a09120bcc2331fc210da08ac2332cb9036603b846f025604540078415145e05e454d80d914e60a242548353153e198483d91c314ca28041fa825d064d0a2608a817900ee104c007812b15361054517846f20f6) (q (ReplayFast.packedGroup 6 0x37c0b0872d275a136473e8dbf0cf603bc060806d20ee39ec04983890672204c601414d817602f46748e7b09e20cec3cf878d0fe21cf4b3380011cfa05849d6405380e608fc74180e900520c7c9d28e7902c201ac2798ce9003a014c05e916b1cf60e0c19d934e80a701cc074831f1cf24e940358ce9003a08fc74184f302c235a401b804f0e6a1e6c029838307560c2419d8e7a80a701cc6b493a500d633a40b080e9063e39e4733823f1d0600a404b8dc1057201ec0a685db0bf239f433d8052829b01cc6468c8f029a39fc2cc93250d9e3de20a6c14d273603040368e7d1cf60ce42f18389180105366b48ce9003a00dc15e93ad02fa058470781bb029a013a15ecce91cce39f46df867b00a616046fe42b980e63a12139c3771ef20ed212ac255140e2be41608ae684ab095415e8c5684ab291415f8a328447052c06141f988ce40320ebc66120e505de1fa911682b7117c25186b482a71a7c314845f0946209c414852d1ffe1f4c76382230d7104be0bd8254824f14a4ab840c58e32239a045d0670e49021666e858103c10106ae380411c0e069c6e54041833e06b472b400d82b612e4209846f11c219d40939487025e0b6c042800d2b66054a006c41308de238409384b922a2056c0068085010e04bc37e8081288e022cb32834d0cea521c02080c4810b003409786fd05b219d4093948708de45440ad86a503ae12e420988e109921cbc7d181771f4a511c042808b2cca010407c41e1978e01144dc41a1808a26d20bbc15b097211bc07081538866010407b412f8d4a558c33a84c9024e3bf4a43843108de45440ad841103ae12e420988e102a604bc5779665204207e4020834d288e05dc1ec80c482ef075c33a84c9024e3bf4352915102b61044a438153025e10c4ab18aef03f2511c209846f11c212e4b32834d0082170c99e80c482a71a94ab1815b20ae12e426485d304e63f72093c00d0e1e11bc8a8815b02a61044352912103ae415c25c841311c213245c181770662049c19a86fd0b9a0f441ea849f1fba068406981e08343132420986a50972127c387905701c256cca2380871eba4a24b3284d7209a415c25c83bb0da21d3c161804505ca34a41cd83fb1302405c15c81a08737011449694d503410b968d18f2907360fec29282e51df10e6e022898104fa25b2161cd290586068410d896b05162cba161c39b07f62dbc57d82c3148d0e6e5bb94d3149d0cd6006817722a2104c23788e103ae056c19883350d4a12e4264908301c200647a6944706fa127c043808b2cca4c7c89081d7082611bc4708177066245440ad800d066a420c0708019288e132435284b906fa127c043808b05521b92045c6490c6e1b2404584e6866b075c209846f11c20cc4352815b097245441ed83d71b624cf404094f3086a45c431b86c90f72139a093c34705b63dec09341e19eba10d20bbc41308de23840ad8335099219d440480f8801b45440ad86a5224212e4209846f11c219d42648fc7225607847a585c102ee111400641778d4a12e433a912b22a2104c237815b224234340bb81e109920e6c3ca9253101d0e6e25c86e31116486a0a9d151082244840a9804504ae44840078cdc84af29440958be683c311bc68684e70552222a0a9c6a502b6075c25c841308de23848a886750992054c2e1812f05b253cc2e680e12cca095c7c7804103c23e941a6940e82a74544208839b22422674352815323362c620a9d15102b619d420881d720ae12e4209846f11c2132420a892f05b6467c3858273162e054c2e983db024d10568a8841122422674096839a8823448439d439ba24233721b4cb7b008a2632142c12d12d5086e14e8285052225fa0aed37513e5056e1b4867708de415c25c841308223f2c28d815b02ba055428a84cb0992123c95d8eaf073610d434b80e104361052227caa3008a24da10dc6d1195a333c63f8cc704362aca20ac6dd038e0b7c3e6439b8d9a1b5c301839a882319dc26e905704aa4a2484143698cee137426d81d708de415c209874f06d209549db911908b60ccc89184df08de12e4209927b15be1bccb3284330d86038482743699f96056c9d08c9d02664ee2187c30f1d323a842ef8ea2861f0c3c2f185e11d510c3e47d8e9a84a7003c03441d7897251720e7c1a51b0e107471341018202073ca918076839f073c89081d703b2279408089912a46473c8e1907b2cc204fc06b844b136610844f483fb0a4a457c4b389c1031e0bec11689cd080238a20ebc1d70202073c12981d91316548c8e1907b2cc204fc22e89810842263425183fb0c42254c330852e84a70c3c129810123860b1c23a8962861f073c08081d70d46094c33081d92a4641ec09f84a3058e18844b0932f12ad0b1e165810b0ec9094e1298101039e3c4c92989af03b2548c23287c913c204fc41683fb09464962129c10104a6548c09f4253858a45ec41687e319b60f9c413852d036e040492984a303ae073c89091cf03b2470c03580d704a6113c1e580cd1d8e56cc7df88bd192a09e64db81532afd077e2d4818f232e0b1484e41d7839e5a040e395e08203040416681d70842073a0ebc10b258104060eb938d039e07640ef91211e2641ec080894f1292252c49f850d126e3fdc9f94101839e076483d855903be448413c810113162644310886c84f327844f489af1146) (ReplayFast.packedGroup 6 0x2b2c87a8057028a13ec7a984d309aa135c2808ec90c8a18144db888d0bb10536151814c81df058436982f505de015e0ec82ed0e42105483d938d15a64ebc56f88950bf217f4379923502ce09340ba81710496093c6ea8c731b86334c6e88dcd101e0ce47e081ff04ce11bc07784dd00ae2cc220ac2ed24f64cb42b285fd0823235c0cd43fd83fa004214fc29f052226821edd0310b060f665248045124d0f5e19b855486a30d44ab48a5687ab30145dc8bd307e22f9a1cdce0907350f460968752877701149bb439ba22a246a1c9c4750d2d0c1e13d83068717324c3e78c6a860f01dc3c142259ac6356420e8d14843b2ee402289aa842308446fd8d210362381a108c2111aa63bca108c1ad035635820d4ce010356356a043c2b1010e06a414b81c71e66368a102c6291d4a33e42858c0a8353473c0438073028200240a184d70d8e439c10e8205052e089444181fb1d6e06a4108421d8006021c2359663000e5a1c00491c6841f06a470f82031b0d06a668981a9040634b2100ceb71cbe080c1004205852e021c11284ab1daa081478f846b1eb636e41018ebc840b08741028db91e663af2100cd131b1d021e0438296835f10b425e4087840206bc043822500e60ac43a381c703f63d7430b86dd097209b43ba8d67043a1d7a100c1af010e3e5c27087470e6106be0398087035e0bcc1659124835f08946924087844a021c6928087044a01cc979875f27be08141018d670eea09b47df82b100f601fc3628c750e5d021e179820f044a0ac436c86c5035e3d7c6398c75041a127c04395b305a206520d7c20d08ae08040d783071a5d080672f82011cdd08962cc838b0dae071c6bb819300e608941078192871701cc6da963124c1089694482248703003c0958a7486ef129c233881686e709f412d90ef2835084e1098d7a86e3000c2af851721da139c30786e086132d8c180c977001e28ac095897685ff122c95542f7808a0bdc5a542fd808a489217bc00f2a790a1614280452a790a16142891e85cb4ba41fe81408587040416141f183e22d2a161c1f1169625d400a819304c507c60228974830725ec9098a2f001e2d9a045c18f22624bc4a5d93e71c4e3384a5c8dfd1c5501360c48f2303050056034828b1671002e237959f0007000c1b9800b0202000a008c29d00d1002e008800b0972000c1b888ad0516415c03440038116000c022885b001e16ca001c08b009a005400182ff107a20cc41d8a1105ee21042d9883f057a12943ed900328360e6c429408b84560052026c00b002a076411582ff00060c0413881f10702002c0ec839280170b0c045804d00160052161c2c3008a022c17f8003060209c40f88381002a43ec41942c381160bfc001830104e207c41c0804d2715022e045804d002a0b0c27184df09b2164c17b855105ca22d446688b7118e14942be872b1e310b9602284d905860bdc04584e30b2601344268851108215f439582e485ef0044161853300050b9600a82c309be13642a88cdf1e31022e1618d730021013600882c31ae6040427184d90b364c64485884b11ca0a8c2c1808f0562354200ac2c31212213c00795a6802301341bb82e5002a20dc008800305fe07c200ac2f7009a00541ea80110017002c440401580220f541848003002a43ec42f80ab1101005600880150d21005e15f9156802b004400185bb009a0bdc161808b0b3e0f54022837707a2139426c865105fa0eec4298f0f11120afc3a2401186ee0f542338045061200442cf8015108221341c585e8802b00442cf837707aa119c18482f7122223ac96d83f90fc21fec84085eb21e221e4291935511b900461ea82f7009a190c1eb800b8006002c00b8015002202ac115942287af190c5aa82c3009a0bdc39584d90612138c2c983d509ca194400184df0156100c2a8960f0456142c311886287ab0c241bb82c305ee23f448a88e908be0f5448792db0fba3ffca0588ae87ab0ddc1618003110202ac852430986ee0134172830900050f4617b84a3094e23fa1ddc2f70586002c00b8015002221444278623284d0dde2d9804d809a0dce080884a869b19ec755404d85ee01dc48582a305862424026813f09ca1364328800b002e0d3403980ed1136052485780dd1fe2360c240881b035e1ada1a6c34d05ee01dc48582a30586242402684e509b219442718ef70e32240c2ca8ef0869b0bdc03b890b05460b0c484813f08c6013426c800b00d21fac5c680d706e6473c0a242f785860d3402282f7121201dc46542f7869a011417b9593069a0bdc1bb434d85ee20cc41a82c30456213a17bc2f72ca20e0217bc00b002e0054008834d284e212c25182f707370b0c427846700060c0417f8a110156246481383e5109a232441f859f12550bde1a682f70ed620f20ddc1bb1d090bdeadf82f7069b0d34adf837780ee35fa1a6c0450586232c2d9800f2b250cd673f82e91cdd0c2617f8a110ed50b9641e800f27110b0e00184c7278d0af623292d8857306b46f041bba29a35020a6c07700d1017e0bf8c4480a73a1471981a71d59014611980df01d201cc0288e7905fa46ec00d805f136d014603980531cfe399c11f8e830466037c0a68d690376014406082bd275a05f49fe40519ad239ec5ce8051071233a49cd806d00d641dc73e8093158d06ee03980531cfe399c11f8e830466))) (q (ReplayFast.packedGroup 6 0xc90a4231800608c2179c0030af108ee001823a85df000c38242ed80063522167c0031bd50b3600187a88597000c97042c780062cfa161c0030b410a6e0018c388513000c3c7427b80061eb213cc003053509de00191f084cf000c65542538006120a128c003136d08b60018da08453000c6cc42198006194a102c0032065077e001913283b3000c33741c780064ad20d9c0031c75065e00191d88307000c64f41638006584a0a9c00326ad053600192308263000c2614119800614ea08ac0030a71042e001933c81c7000c3f440d9800643b2062c003202502e60019076816f000c7f140b58006038a045c00320c901de001902c80d3000c79540578006139a00cc00300310136613838113810056026805103b2031400a810100ae01cc9c64057830625d41518068802b040400a80b500ae0bbc15a805103b203140358f57182a01348e780d712ea01dc02a813e802b02d402881d9018a01ac7ab8c1501b200545d48b27189e3a3c6294015816a013402881d9018a036400a8055027e015c17782b5239e035c04581192aae2eaa045c2a3016a013402881d9018a036400a8055027e12bc02b82ef056a01ac7ab8c15239e035c5928c51174e03fc10c94790f0e308c3a495772a7101de4ed89dd2aae277a02bc0b500a20764062804d00e6548c080830712e90146028804d052e02d4035822880a31084001804d0586415c09f80b5052e0bd4389960b05de01ac7ab91cf01ae015c03b8051164a0b345098b2915e22c8c231907b01fa51dc145957f161a209c0aa824b0a4a1d0c3b494d125ca43b430d84c31625014602682c320ae015c03b829705ea1c4cb058051189a31247478ba480a30134161905700ae01dc05a91cf01be2b2c14b82f50e26582c035808b00a22e9c4fc8c5080a3000c05a806b239e3d5c026829705de0b0c17a8713159602dc065905700ae01dc06f960b0b7e41ec8e1902b2afe00644db8155049601ec03f840f0ed20f9487685511c2e3b2c0c586cb00a2093c1458581171d02de00180df00d609e48b5408b8006033406183d323b2022a02bc0b5009a0a5c17a87132c160bbc15a806b00ae0b8405b810113b2276c4ef898903be063c04c964b019604c49d783e70eaa338493a8737000102de080895e811702e42598e80809b02d40fe804d2a460ee41c89561016a0134a91813f020207f41dc83dd06a61d02026c0b5016e0bd40fe8f1303b201ac8e7804d00ae41ec21081552a4631f404581950dd5022e23581fd020204fc4ff863f011502de0fe8f1303b202d403591cf009a015c0e38ae9016e11bc239813f18fa448408082c702aa092c0ca810b27ea1b9c8988e4b011652ec2358204811731245d3808b1649042e0c58f2d29ce343a05bd1c3016b042c2108057016e042c0808ad7128e0534553811520f62b2405a82892242094456e92ed24e902d600180b70e3a02d416183fd0d4a4fbc6b68fd2822b015c080810b128e053483d8057016e2b5c5538ac904ce0fc456784c7022a2b743898ab9045a520a08ac057016e04520a6c10b20ae0b0c0a6912102020ff20a6c0570202251a085c10b0562053208ac077022a2b5a0a6c0b700ae04049c6894715ae2b74553811593f22ae2085c0b711ce1c5c1c840b783b2031402b81b302160ad405b827a8217042c0d9805703b204540cb814d120e0a220a6c13f22ae05344a381531271042e02b8115032e06cc09f84ad02c6042c3f682b5051209dc3309155104e3ffc7ed82a3051a24ea0cbc94f00ee2b7208ac00302c60c4c02b8163081603240d9811504a649ec7d582ed04f601cc0cb427b8c3e251a129c00301061fa20d9c1d900ae2b6c4a6800f26bd058e0d981d900ae59bc09f816305de595c085877104f60c9c0a6825326c1058e0d981d9027e59bc02b82b505620bd4a01871905120b2c03b8adb02c62b72165c94d083e251a0d9c1d9082611bc87a81b2822b11bc3698acb01d20454327814484cf2b2456683f715ad06ce02b81b302020f744a3424f9d420d3473741a99b2a42da0b3ccc1035206b40d88d1c827335e4a1a40ef9cfa37640d68ea080af058407782f505de04e43698acb028a135428084fb00ae093c1338f9702ce0b2c71581a71cf90b2e16581a71c1e05ac3c042cb9c4205ac70541679cde059c750426788223b22127c16d01822abc0ee816b1c1e38540d88d2283bb3a8473e81b11a71064e0018fb082cf05ac70a4057827205843698acb028a13ec26980ef05de015c0ee81931ed236fc7a380cb1e6a0b3c166810107ce059c14589db12be27644ef892d156246c20b3cba7147a2bc45d28bab073246c209cc0ef05de015c0b0813915be4cb403e819b09aa136c127855302ce07443bc424f82c211d45d181ff02ce41ec2aa41ff83a2057a09cc0ef00ae058409c8b87032607fc0b38fc104533cd4a5a41ff970e3ef446a8f34832703bc9c6413981de0bbc16580ef05ea1b24b05805702720b0c12180ef05de015c0b0907b0ab2092c0b3413980060bd436481fd0442085c892928924f635dc189822881df0ac40c9813905e60bb40b0847b1bc1015eab081d902c20ac40ff80ef271a0bd41778acb21ea015c25e814509f63d4c2698501296e3b24642809702be01ec03f8c811d96127c07a8453270d07fe001840b2ac207640b08f43056203bc9c682f505de) (q (ReplayFast.packedGroup 6 0x2742eb83cf855a0c9e1938ec8870f000c37e8124862719c426140b1800610040558375254e0c4c37b86fd02461234058431381563f6213dc04516ee0a3c5f5417982f227744cd898905063a120bcc04504f6120a08cc37508024a9c00184bb0d4a2314058c10702f1000e0588045002a000c1e785d1023209ee5bb828f1d0902c60c980510162167c5139651118102c60c98051002a09ec058899b06260fec1f989932076265a189c0150162266c4d1811911121c0c4cf40b18232064c0288003002a02c4189437185762622189c2af0afe0a6477a8ef3055b14047cf427b83260144001827b13be5ab42008375204e26cc1fd8e9e84f704640c980510006005405882ad13360c4c2ea899707e609ec78b84650812264a189c99b00a210040558f4f06ea0e1c8138e4b13260fec1578f9f1ca509ee253869f07e609ec26642ad8232064c001801501620c4c34f80fb10421bbc413906b055a257c8878988855b1a7c41086ef105a1f8c1568051094e414c74282831d750c4e758925f0ba909ee3ed900310421bba08cc0030162005424182af09863a12058c0150552000c058827b19ce02d601581ba8163064c02880b10232011413d800300e60c4c28081bb1d0a02d41d5827f185e2612189c07300a504660588003023201cc7948e848233000c05881190273005415441198f263a12058c0b1002a000c4cd85d116ee29dc4cd40b1802a003c4d18313016212ec00a8003032644c409c8119012a0aa46734119801e2e8408c9661133d02c600a800f134602c4189c6a312fd02c600a800f117e267c13d84bb0006064c269813d023210040558f4f06ea2844953844d08b202d40588312816b28442268375204e1004953807301260dc412880b51ed9046623389a300a228a44cb918107e620ac41687c30fc6336c266899908ee0464846899286e312ec20080ab1e9e0dd450892a721d60dc42268313862605e2269c4bb1ec224f42698ba1274a43aa269c9a300a228a44cb918107e620ac3fd908084f70054154827b09a6127486c44d3800612ec26586e3194a4bea13dc4bb0006229c03992f0800700540018009005e064c394847504f512ae25589c507e226aa255c3fb07e6269a001c1930e4e000c204872908e212ac32084d31ec201bc88044d3881212ac32084d921864c42255d1311cb60502001c19300061ca425584d91efa0aa425d84d289b312ec039864109a71b9487482ff1af212ce05e811e8957064c39488bf24c1000e0c98f6d0e521c9c2658003226111ee25d8f61028a1b1c17f9460876b024c08391da8327102c0c980c903ee047c9d28f611b4d07de20580c9012607da188c4fb0c0907de90788a88327064c0fb83b30816556c0fb81930766140420593990199064e205819306223d841df8327275a2952188c0a3076a11ea0c9c1f7096e102c0c983af1ec20c447b6419388f6102c05180ab01520efc0c9848127564eb426984d510e9120e022800f17d511ee0fb848d081644c41df8f811f0e135427d84e50c0907de0fb847b00124c440828419015602a420584cb1ec2051413984d309f6181430584e30f7511ee20580a304a202746f8801883ef0274051840b096607dc00c8033032507de259840b03ee181427d84ab0b390ed604e848283ef136425980ab01520274051840b09be0ed4039813d02764a0c00c8ec90176139c2ec8057011601dca9d81f708f61862273c535299d0ed620584df09660ed424d84e5815602a420591310a820efc7c084d30242138e37e85d889b312cc05580a90816152cb5b86050e2a136426f85d909a644c47c083be876b102c89883b489bf027405185690ace05e226cc0ab0152027405184cb00e604ec94180191d92106408280bb1e96533c2ec44c388ae25fc14689a08967102c25592b31be24982255c09d0146120e09d80190903037c8e7447b847e3bb494f446d8e4a06ea0bcc4cb253a00641288033076d02d605a8179253d115e14c827f131d0dce1ec81e1060304ac096899484af04ac524413197d6003c3d3405180a204c44ce8257026226741e784328263115c022843306e60c0423d84808007200c323846d0826306c001926b02611206022898b08ae0dcc18089e12836209c7ff848113c63c348304481808a115c21983730602262c4f087292836209c296846720ae2744251812d125e120430d842301ae0dba240c07310323254072830688f722fc58c4373808a0aec4c5430188660c04022847b13c2115c1b9898a88f710cc022812d0e0624ba22bcbf3008a2792210ccdd020210840958100884304b44ce41018842040422b845d80a2294222bc00f0867014466e41018842267408089d88843011421089e5125e2b5402289d908662e0418044338d4a07f4218d19b05b659449518125015629740fd8fdc885b1a7c14a951c88431ba402282e1125e1c0c394441fabf6006220ac2050d2d10466418c8d033e31ca1fec0ef075637221eecf6b14050f4e66881a519c10ef60d38e2487030e0475043b98772365a0e7d277039e365a1dcce87036234fa0e7c1cf1a7d0e661278399034e3a0c80a8e66873338c4710867b1c550e462358505273203c21c0c1a71c550d4e2268459101d04e67b092e91f0e04e21a6c3bd010d0c9e04a87ba85a30b44574400380061f42189c0030af50c1e0018eb885eb) (ReplayFast.packedGroup 6 0x317a0a0c579004a01c40a045b798e231940898cb68af315e47a445b389f63e022d0c07106c51676204857a8b27320c62d81a5191915ee228844906be4e6c1ae4579805e2d5a2bbc9e9001e31422b7c5690bc23a040d58ddc8ad339ec0d58dd681a3156c35580d104420b82069c0810216034c084456781d24f620bac1750b9d067e2f08e2f033e3a020f7c5551ef207bc2cb86bf1f51067e0cf8ddc8ab7092410b82e08aab1b3c1d985988093114420c80488347068c2aa81a7035a371a2aace51033e38022a9c6bf03dd154628090b68a77202c6af45398aca14042cd45339f4647b47da451d970e539a218c0b512d50aee15d8b5c86133a1432f8d4085fb17ec99642cb816a0b2a17dc00f16950b8605a801505970bdc4b542bb80a64acc0dd427196ba3e040dd41f9988a126438a85bb080a09c43008e0d059502d60228975016a0bf20dcc45f0946336c17d87dd0a4614b4a8941238fea1ffc3de87e3109211dc82941218e1e47348608cbd0b8202da05ac0b50612147402282e1024225f40bc82bb2ca204944a880ab0b521754745412182fe10c405ac1b9008a0b84090897d09861c4438a81470169048602289750a661ba4022812312e21474170965100161c0c0bc89510f1225cc3dd8121254625e439286a32baa128c00281f912de09441f3858f1a0114ce3748045024625c428e85332ca225443c48efe8a671474b38859f008a048c4b8851d037214cc76d81b9008a0b840bc88f10d46400421d896e8a67011415d89688247147405581231e5e041c360451d808a147483d896c8a3b011416d897d05c205e435182d712a20ad44ba851d12e214be2d7934b105620b43e187e3211a11dc99f451d808a25f428e87db20061f0446980508a3b482c02282bd12de02ac2008375023e483c9538aed0031018e03187ba88ab01149c1435388aa0d4a157c6a5055d146e00a8b3488af011422b429f853a0a7a286c51d03690dbe5c0836e8857184c02b42cf82c210aa165c2cf0595142e20c8638862b230402842e3aaae3b6417183148a132ed402289a68a0731dc66944f3990632340d38c9889cf3d8498883be869b0114151829d16a10c465de8045135d0a4e0fe829285a326c40228bbe85533b24a5d927a8093012400c424598e632340d68c988433248c529875316da287a107c04526de3b044b3420384063a6a100ccf10402334a101c1ad1bad08060d68ce881a7034c12241d18a020c420cac00f1279021e03c80430031002615886d90d9a1b5c00480872cc6001c039913127da5a1c0dc846b1eb60aa410082191ebe0d32004c2b1010e598c003807327da06e423586d71eb600241004087841e0ac41689663000e15b468585732d0e06e423586cd0432065455d808702fa3f341018050810f0b44b319687004a021a0cac2d12cc600940039687032a0744043c08703110b46b3180070012598c00380732952066a004c0090335083e2b982d100e64fb40dc846b1eb6083a213c99f084b2fa426f8ed080131b64b3180070ada0024039856f254a362476582a915c20422043c6d90d9a598c00385732d0e18c410c81150ade31b404382a8876f01144ac42d1acc6001c03993ed076e3adc2b68c89190e0b4415886d91999086610c854b0bae180a1dbc6d705610b46039913127da123424d889105a21b5c21384250f220edc2fe8da303710b4615496630012001c273819502120b4415844e780e64fb475b428b88ce19ec33992da816b0b6cae996530f761cac59080b48437086c0bc828b04fe25aa272c66d08ea30aa136c26d1cc5138e94180c889bf2fa4007899e89b32d6406344d7801e377a136c4b904d903de3ac8dab01ed080e26b8e6f1cbe080c6ce44d789ae13641018d9f0bba366a26cce6d0bba39c226bce610bba3972269c47510250d462f8919b0e490bbe2f785f905dd09561a88254898705fc7e34173a3ea05cc6e744ab87523f9a1e7c1e90496079a1ded15f0ea50ed6007812b07b10be62ed83f907e6068417c432787aa0114255432588e21a5a17cc32507e62f0a155cf1d08ea3d740fd956f0726135c17c429781c200620f8c06b044506e603981b9052e07c20e7c4ad1fb506e614b81b9022e0aaa0dcc1b9001e073c039829712d506ce2de81b2855f530421842ab80e60a120e7c2e1055106e600a8073241a287a0bcc969008a2cba05ac5f110ca3b22058c003016a1bf40c981791f360aa41e78003016a05e40dc8f9b055202c437b84bb26b6473a0dcc1791f3601cc00180b50dfa02c409d87ba823339dc1de8e888163000c05a86fd02f202c41938f610006003c0c98501055a1b249d281450976046438792d7005e073c4a289c31332274c4c38df512ba0fcc12f852704fe516205ac1790006064c15585010abe0ab425d86a50232174c1548f9b0a32146c37081b908d63d6c94f80b5038e4e6205ac0b510e60062155c1790006064c1da84c300e60abc155926d0976046436e8a5d0a0a1ec432b44c3876a000c26c8fd8876b000c38082a92142130a0dcc09d076902c600196a1016105e6b50800281630aa40018193016229740bc84d30dfa335c1c384df25061364034851b037239da26fcf9b1ad239dc0df8e2289b34a0c19344d39d0a0e1e7948577133509ee13d89dd2a7e266a0bcc38702f1130e1898e84870f000c0c986fd070e))))) (q (q (q (ReplayFast.packedGroup 6 0x10a402e80690756169438780510d7e1904124802904e600644468327049901a62c48591040a0ec41d586bf0c821abc25d83250a6e09240348029082e3c9c0a9405d885216442d28207035e1b2435f815704c60eac1d880950126091c165836100ba0062165c139040e16942148591035e1b2435f8263048e0eac165824d0bd70944446832707aa37e40228f24848f1abc20c824703dd0b2e1d5850b059618f45134559883204140f7450b82720932165c32708410a965dc800f1325055e09c8429035e1afc36485a5040e1abc93d84110bb209cc7d4824704a20a942ac94e7038e055a152c6c9012a1afc1d882a4848f1abc0678246854b1abc0a980df048f142c123426984d20a9210bc3751bfd081e09c8217040e0b2c0284207827206bc93d813915be04e404a85db05c2164436486bf07624ee4208820703dd176609c927b07562b7a2d2c1390597163c56f4263827249ea10bc13904c604e4352927b15be10440d786c9059604e404a83b109923ea4103c2070bd6085a103c1390a16033c10342558f1209522cdcab5008a24ea27ec1390496084a17dc431016a0bea220c47b13b626ac295844089ef04e45b444f39d2e0cec67944dd9d3e3a5c19c8ea689af036403b872488b704e467f416582720592215c1390bb110a609c8ade876713dc21543a3808a135c2194335827239fa119c1390669006e8e7931520f608cc00d43338272063c71194951cfd09062de8f9a833f04e499685f910f5011e09c846b008e49ec2b2819f22de21ec2fe813924f6235c11c42119eaa03220cfc13908d6011c93d836327421b0c36a92fa81db04e41204047827211ac27e8029008e067c36186d5042244442cb80ed0aca4ee42a34273827201f403d93b908223ea2108c19f0b121b242358f97035f04e45ae419f8272011c014846b09fa3e542cc916f1f3e58049dc8411049a0ec41d9856104e63c9c067801916ba04e420893b9002a0844343868d0d162254404923502ea062c0cf8ac081db04e420b84110aca015a023c139008e11ac3ae4047808e04e4364846b1f2a4ee420881af01da47fc074917e808f04e43648f9508d64ee420881af01da011c38a94aa808f137436484fd035e166c1d980291f523c9c067801500320ccc343868d008e1692199c3330d9213f48bf87250852022c22d41af8d9215842c381af1cc503b600a81390d923e5423584fd0b360e8c20883b32772015c308849f1e4e03b41a895b281db00a402b80c50c2218cc27980ec836b04e425c872f1d961a740da93b88c33163c015809700f60054959869d274a162c024854d24fe01bc2069321113a3eb419580d88c2f4a0c065461582721c945ae421182721cac5ae40418272010472282108c2704e4a18455b8546120a20ec1390ab5088609c82210839183e09c932c861304e476441e589920794299417382720c22048c1730121180e8f08601a3720af22f5c86701d90a16219800f133905760078045050a04ac0ae8a528bd3303402b4159814a05640f345e79cf61af474045e389fa4d9a2f0cde9008a4bda2ecc7110dbd124e883849322ed174e7cb932c8ba339bc0b78dda8b9f06c466845cd9c52069c73d45c380f2028c00c45bf8e3e39ea2dbce29034a34da2d3c23320e116962fc85f129c608b22d0ce770b4e34ca271c4e30c0916760ce85d70ee5160e377964929d22df22bdcac3056e335a048ccf7012233522bcc00f13310ac60589563000508a66548b031b662dda0fdc22b202d053622a891c8277225c16d919f231a1eec15882292546018c09280ab0c2a07ec09d835d02990a5e12880c881cf039c14b456b801e199a2b4c00f11b1154621984d71339110656189df13b626ac351844089e7033c24f44258cfe0fe41ec425784ae265212ec54f2391057612e815c87770114212419588f624f40ca83ba89db1c245248a47149a359452744eb979601144de434d869a0a7c218400980124fb4764416382c6483a274cead1d62177c74f447b957e01144a34047808e4f12168cbd907e20b42101c2031cf509062b48d368427084c12082e088a700ac23d441d84860b820cac195157d0e2e27684eb09d23c22109c2131b4906060c08698807339e46748e7d0072383a1b1cc5b191a06ac639435d8ad6157c56f41d7840a0e4a0a0d42503ad023e16485a480933d44024407380e20622024c049011e0504039835d0aa20d8c62d435d88920d7422885a086c732340d88c9886bb023c01784fb046b494c0a24049811e00bc0a0807308a2112411a84f300fa15ec05e80c100920d8c0be93ac846b1144224823506c603041ae4235811e154478d8140811f3d240a0808f046a1414229812f273104fe2fd9326811f023c09f814100e613cca8393a4827f16746e0408f828201cc2ce84510892023c1b1835f0716328c20e813f0bf64c9c2c9441d8af2104c63581138226160a09fc413090e04fc24a86e518c610744ea804517c5160e4cc827f130d15e60398c8c811f023c01285012a0e0512047c14100e61674047441d882610743598b9310f9107620e838f197e1acc657441d98be1acc632408f892a121c372808f0af22e4c637841d036231922bcc41310fa27544cc8583053232d2047c495090e1b9420985b7083a04fc047887c883b2e4c63781b118b21074630408f882601140478be30546) (q (ReplayFast.packedGroup 6 0x114a0d882d0fc64b6c4d284bb00060f7403440b5802a02d4330821d08ce01144d689811362405ca0d88290fa60bac218814104b626a434084b90c36517421a9665201247dc07386e11fa10bae0228981283620b43f1821d20ae26a466d83e706ce255c13f818f056f2cf430840b5802a1ba410e80b5202d09de02289b2843b005410e4195808a260400a8045032a26b413b87db078626cc16d87e10ff61f9c3cb815f073626c444b8311068e167c840805d04fe0adc89c8956856f0adc36882ea84ef01144d5815f008a336c13b43c3808a400c47b89808737045c171801506ef1c0c188436f802a1ff2171c015202e01144d5839b016b01144d98377016a43d41b789a901ae0b8a13bc27713510e6e022839b13520b6c005439b808a260402289ab08ce0654786881f0fc6524c99c89a51126057a0cac0150a11017600a839b0e0600540ca804508f6252c1e1882d0fc611044a488d300ba250c4a684a7267e105a220c015078620ac3fd847b032a0114241844f0882253c2d490f1082d017600a8195008a11ec220894f0906113c46989430c4e25040c98b3d00b90f0e00a8195008a11044a786610906113c15f84d107861bc44a482271285120e00a96510735111633486fd0b82171c38b4441802a3cf41cd4417a0f624fa1eac7e500bd065600a8194876717e42fd8180871b18fc31b833b0d190dc619e86b4869b0054581800f12a90b4e01080250c1d0a9600a848313410a7600a82a4850b0054142424b8a161ae419f8502808f13f4125804684f3183c7cb8428841b19ac1069261000e3dac15d420d857605cc6e085411f0d060634b8417067614da02fc4750e2a19a426482e100be384c2da85b1200e475434a854b0bde09e434a83b3088a060410692e70c1d060686d818101e1095e307829d0611060e00a81b1059617fc0ab860f081a3dc434682d303c2095c02289a5067a18dc096818307b1095e00a82d303c20d3412b42d38c1e0e0c169434d8c1e064c14f82d3871a08849648230853f00544ca800f03c10a76066939b09c5091e00a829f05220a7438d851e845704b44ed41ff802a0d320fbc2171eee3d3a0b6c0152a060fe41fd8bfe82bf00541ea8327008a26b44e383ef0865050e00a814302be05b4561419b802a0dc44cd415f8286057c206836682db00544cd815f01520dc4374816d0cf211040cd81f703c1066e00a86e902da266c0af80a906e219e422089ab283620ac3e1819b138a47842cf914082bf1ba40b6815e83371ba40a180ab02da057c88d849b05a505b600a899b04b6097c05a88ab128d050e374814282bf00544cd89df19ae0afc4c4941b105e1e5c79482ea8287005433c8729002a184c4cd4039802a08aa002c0150bc6141439781452732050c0dd83090d921cac345819b002a00141848b8702be05b42b98f6107060c4c2cd83330071066e00a81bb0e4e0c247cc86ad0f2234aa01cc015062600e20a1c5e30a0a1cbc0a280070e5a178c3978f61028612ec3648d8a828700542f185050e5e0514003800502864e647b0872b0e4e48e434586351ea600542b681b715de066c1898a6b09b61b9c0ff82471581178e36e82630c1e1b242f1472f88d6473a396cf6b02e50e1e00a8386884f005421343b5876a265238bc0c52add154600a85508d3300545f84221871e06c43464047808e0882349c717057119ae27b82b8843f135410f42b985960ae475645e78d261a6433580c483af06947174115822a075a09cc1390bcd1c8e09c8cfa8b7f04e42df45d38272174a2e6c1390b99164e09c85928e4304e463340d182720342109c13904251c7e09c8b1e8a0704e4281436382720d8a122c139048915be09c856e807304e401c471d82723e4238cc1390f090d7609c835c85fb04e417e4201827208020d1c13903451c5e09c8c18855304e41544271827209c215dc13905751c4e09c935a87bb04e41ee4411827210421fec13907f90e6609c83988e1704e462e4705827223e22d0c1390b41080e09c8202877304e41dc41198272046237ac13911c511b609c846c81df04e407741678272059a172c13905c9014e09c8052847304e411c41bd827206f2375c139100d070609c81c08dcf04e46df46e58272347a371c1390ecd1b8609c90e8837704e40dd46df82722aba36ec13910f51b6609c8f9c8daf04e46b746d3827254ea368c139285d1b3609c942c8d8f04e49d046c582724ee2360c13919391af609c8dc88d7304e491a46b7827232c235ac1391a9d1ace09c86e08d5f04e46a5469782723b82348c1391c7d1a3609c8e788d0f04e476e468382721b9233dc1390dc519de09c8d748ce704e4773467182723a02337c1391de9199e09c8c8c8cbf04e473b4657827232ca32ac1391915194e09c8cb88ca304e465d464f82723b8a324c1391cf9191609c8e0e8c8704e46e8463f827239ea31ec1391a9918e609c8d308c6f04e46744631827238f2314c1391c81188609c8e428c3f04e472446118272388a2e7c13919c5169609c8e668b1304e46b4453782723baa20bc1391a050c9609c8ef6859704e4742427399e2069c670424d8b9e33c2123c139066a160401c42319d3604e473d81b11a6d081e2bf833483bb38840d38e6e82af04e40ee4153802a01a609c820700ba190421485890462081c02e86410d5604e493d8139040e) (ReplayFast.packedGroup 6 0x46406e848f092a426c31d822d25a214cc0dd42578816095a0ecc70103b1095e06e8256823303747b08119074a183a08ccf6101ba046409bc6c70c1e0d8c1cf411982323d8406e8263091e125424586ff0191046606e82e71ec208e406ec3af076203743ad81191ec204da08cc3b102321354146c50704f104661d783b10eb6037408c81378ada10a208cc01507620ebc3ad80dd074e44c40c9828d1b0204dc305860509ae1bdc2dc856d05be095408c428d802a123c24a828d026e182c30284d70a32145cb6e41378ada04da146c54b0c0a3d2c20a8647018a478c28c88de8477152c20a421988d603c209bc0150a6a135c029410d873202ca06ec3b101ba0914080c4131ec9037600a83b107420ebc24f869d22621b0202ac015053e040403440359b0a4d2a006c015049619fc49180352a7a003402e805500d20374a918a4c81bb03748af4055806a0034929805c806b41ec00a867f049601a401a810d00ba473c02a80d7077900d600a932b049619fc03483f5124600d41d18c170519043600a8923021a415c09b8130821b005403480b30a56092c33f83f512461d4c3a58543149600d48af83a3021a043c202863d0c9e59a4343415d9eae3faa01ac0150ea6336c3ef90e508be01a43a5915f01ae473c02e8529238a0d2a006c015124619fc125953d04760a3401a8421001a109415980691e6a3fcc2948465057a012c06b87df22be4394526834b06063d1201ac015124608ec0b084a90e361c44059815d151a198430e8a4d097200d492b852b051100d600a83eb07ea292c0348af500da00d42fa94430fe5003600a892304760a3400a842102c2248c33f80b302ba1ca4293800d043104de00a80b30cfe092c03484ed026e1f7c3e990f52a7a1894a8a428d85120054098867f04960fd42328438851341ec0344287802a4daa140c01511b22b0a13bc0151346003c5f6424b802a0ed45e3423b802a0b8416582871586005417082cb050e15a2113c06d00d104c600a813083870a6419a41c18496068e1b080688323005439581bb02e648e436e40b7802a26140228b72816b02dc359407180e201a2059c0150166070405a8427008a258c0d1812d126202ac08f8877024a0da42468497093a01a403182b5047615dc0c882bd0fb6400c8cb9649044e37e2059c4270166070a115c3ef248d070e05a8427008a070c49883c11c6a072e83d80628387109c022893120f6068c05a8427008a258c034806307de11942bb82bf0386423423e84772009070e3de87c30fb620ac99f84792695070600a89c9008a2f5a094c015025102d600a80b5133e068cb2880450ef5068e00a8df283230054275413d86ea036e8f98068816b00541dd40b3808a08aa03bc7050bfa1c8a031c00b03220b6c58e80db032a018c79e80b300ed018e0318191001606540bf84c3233617d43244063802a01a40c8800b163a036c0ca82db0a4614ac02e807702fe051c261919b06a217dc031871f0e460ac47b84077802a0b6c1408675227244dc8cf81f3016a2c740d18eed027a1bac1cc807706a1068e16d8675058d065600a831281b7005406d84de816707d4144400b802a064400580b30cf21cacae9400b80165a841a6400b83220a94142857f036e0654199800a832b0644152828d0015059eb0a8018820329e418285788017040400580450322263a08bc52502461fda080c01512fe003c561400b802a2b0c00a8069001e129c005897f131602cc82986790fc21fec3e2400b802a003c4bf82db008a0a64b50810100d20db44c283ef016601a423493390fba14b43ed87bd008a0a64b50810112a6045c00589830816064c09dd495275e059a005c04510aa002c4c341178646070420589830fb2449c0e581c30c61040625380690b3e16ec4c283ef06464cfc3ed87dd0f7a3ffc893908d130611f420581930d763e6c2b981a28167036c1ea801503f6036c059804500d2057c09d84331316271c23293390d421f6c3bf87bd2d422c140ca8117117e040462141958b3e423423f910e82775a8406d81fb02be02cc02280690276256c1918015008a254c1418cd7094e1a8423293390fba3ffc35d857304ee0654058871e832b005402289530506335c25386a108ca4ce43ee8fff0d764ac430d87df21ca09dc33885dd06820c0c914895d2b3a22fc218413baca6036c0598069032a129c2cf8a5f027601720cac01501661ac413d857b008a07ec4e285ab032a19c213bc015008a254c66b8959050621a210ed66100b907ee0559036832b197c37e82ca81b75a840598015008a06541b480db056d065600a828306d102ce0ca80b307aa146a0cac04513ce06465c082ae828316ac1f7887114be1fd423b87bd109102d617980070b3901a6034814107aa00540ca80b5008a0c440c889b105c600540348141032a1b6c80b4191802a02d4022814100d2065480b90dd12ae1c440c889808283050470d80b480d301a413b80b4828305042ed8015016a011403489b3043a04b428d90168283005405a8069008a26cc0a08311032a225c80b4195aad602d20a0c01503f602d42ed8141015606520a0c0b500d2011481b89b280d3087400a8141202e005405a806906ed050609680b5802a087414e8b9480d3005410e812d0cf21ba40229017016a176c8048729130201a44d8828306dd01a600a84670dd2))) (q (ReplayFast.packedGroup 6 0x21406180ab02170c041da410981a60cd41848109019a10341aa810706664a0c061410981a6183c7b88f6d096e00cc89880052135034e1f18263019a04249d9810900d2034c1bf410981860f8c38c80cd081a098c28084090b2e164c2cc841f1ef211cc07140d3819a0f8c2c987190bf6034c20b840906b6166420f8f790186038e13180f1174600bc08540d3819a17ec1f182630a02164c38c8109083e030c07182cb0d921afc344868f0e1e55240a48597081e3de405580d282931404255800301a7196406940e3819a030c04c81090bf60f8c13185010b261c647b194e705e2165c2888513042a0b2c0ec86bf0e1a12ac08e808100d2033e131810701e202cc07180cf005e00e411183ad0ea6051c0a684a30b5608aa084c0cd0bf60f8c2c987190b32133c80e8b870a3a0ea420085611ef20b2c0f286890d1e29ac3cc80c30102047408440d381a6052220fc6cf0595105e27a85fb0812165a1f1cb5901850ede25d856d0d050cce199867086ff18dc1f1864883130624068417b8c1e4e8c131416f8c7e177c3384165876e05ea0afc5a50c6e05bc321414d874205341de812d02a9034606893ad1ec2057c060806d076601a20afc05d01a24eb437340d180ba105c10f815f085201f404b840b06fe059410f815f00ba105c214807d012e102c1bf80b900da0344345943f04f10dfe214845b1f1218120b2c16506fe032a20bc21f02be0b4c01586e502ca10a42ff837f11d90f1e89a842882d705ac322421f820e087c0af833500ba1b9c06085be843f087c79a9351043f057c036821f273609e20afc15f078e4e9420b805c878f057c1e343e3867a1a320b8d135012e15542cc86c508221afc793415f80ba107c0b893a5018201b403486f3076613d479b88010a261454b4283e302bd107e9d2805d01761b9420bc1651e6a4e521e3d3a50dca01720b8c5f9274a190c324805d02e216921d9c63f0c920ce43464077876601da199c5dd0c910ca61b0872300d1094620680688483483c20f41db85c60fcc12b41c3865201a20c7c57f0385036e1f383f701b505660ed8262828f0adc022892882030ccc83d8107001e04ac00686d30262105c034840b0952003c33a84bf020a0a3c08082411ebe3c04a6b82b707de4cfc33b86b70ce61f6c1e387b48203102c0198421031e04042de81472a3e0b640ac8fdd03e6094443044218d2218a419d83390b9e18849cd85f90851105e9288105077a0a3c693818f0c3d0cce83d80630072053a129c0390019041e129810703960142129c4170aa1041e489845c816319d416d833304a602c48d7849d020e3f1c2ce8153055d105e096843285bf273402282de802b00542ad43a3802a0e8a20ac0150bd5095600a8254880f005430a42fb802a0bea0dac01503690ffe00a85e087bb00542124229802a08a212ec01504b90f6e00a8582829b00540a64373802a0dca180c01506010b4600a82d087b3005421843c3802a22c210dc01504350ef600a84548777005456143b5802a0f621d6c0150cfd02c600a80b0864f005419342f9802a0be20bcc01502f109ee00a827a874b00541ed42f7802a0bda0f0c01503c1021600a80848743005466b439f802a2a321cdc0150ab90e6600a8a2886ef00545ec436f802a40c21b6c0150f550da600a8a6c86cf00544104351802a1d2a1a3c0150e110d0600a8c08866700541a3432b802a2282189c01527910c4600a869c85e7005445d42ef802a22e2176c01517850bae00a8bc685c700544cb42df802a2f6a163c01515fd0ade00a8a4a856700545e942b1802a2f72157c0150e550a7600a8bea851b00544bf4257802a266a11dc015132908b600a89a0842700545a54205802a1c920f2c0150e4d076600a8728830f005416f4185802a2b9a0bdc01515f9055600a8954829f00544914137802a293a08cc0151499041600a8a328203005450440dd802a295a045c015143d01ce00a8bec80df10bc0c3805c80af15940cc8f552d29010e3308623095a1a7c9fd9194806701bc24684970922127401983b100864bec13140438066161c27f83a522623d84021854b1b02179c102823b0be2191c0628f6d06563e9c0bd852080870054019858f0762010c037849d0922125c24692fb08d900ce00a804300de127402b8d010c1e101c898850700660c74326932b0e4a05ca02bc05700de10a4039823d167901ce03d95b3214e084a02bcf61226201ac00d404380de124424b848d00863d8402b84290a661274a8f405780863d8403783b10b0e3cc4131404380de127424d8497091a010c2c385b103ca15c2021c0430b1a0a32021c06f1e62010c0dd83b100a5010e0378f3100860ec4214913100ae36b437e81f480af01bc7988043076210a489883a7091a18145fd85351eda015c31d909a8087022c037849d0612098c1d282ef0be200cc386806b031201cc06480430102042c0a791c107fd01ce0318105020e3e943ce406f802a046412b83a509fe161c2c780730bf20374080806f09ae1c9437c813702f63dca09bc155031101be8988d810476191c0628f6d00de3e9a06ec11904ae01cc06e82630bf20612039c25700e604dc080c0152262040434e839e826f01cc06e813680e7095c27b825709fe0e9408c80dd045a3db400a854d0b1e161c176860903b211b47328072845b44c412b83ad074a) (q (ReplayFast.packedGroup 6 0x1b549d290c304a602ca042c1af226a00a44374055810a12e425d860f237634d402a810704620074250817d0316266411d82570276336c03487dd08061ecc86482e28317021425d84b9003a183c8dd8d3500aa041c0be8335070e0606007813082fb1604125405582a202cc25c80850462103400e84bb00aa00e41a8408589761b3c36a8d5d03761b7409f932702a214ec059401d810a00743678612803b01140be820300fa030400e83d882fb12ec6e081430182000417481dc8287173474d4085810a050c388817d0daa05ca0a1c4a1097201140428151016607f40a184cd0fb6400c69b81510166011425c84bb081a01a40c0813b13ae506c4c34181808a2704a0d89828277457c6b280d70c3604ea0a1c08502a202cc0228143007224b20bec711085635742f982cc8287054405981430396277a042c17d097602140c086cf1a81060619a82e91a8905f608384b9030205f41e84181820e011425c84bb0942123408f90d9013202ac0c08959136a16ac11582888303041c02285810302257447789c28303041c2c08cdb0fba1ecc1ca828882fb336c3f087fb0fba1ecc25d84a1025a0dcc2c08395072e17b4034836b0a462bd40a34169808a15ac158413b897212ec09d86cf0c1e46ec1dc413b8dba46ec1124131808a05a208dc74d20061bbc376859f088e110c08d8c1f0f41045e1bc88588083010402281308083277408b896502761a6402089bf07f21294116812d06de263c0e583c310ba1c0c0594117845a04b4b28836e808304ec116812d06de0104b5084570075010609d822d025a0dbc08b837703f6289c055840103ca000c0fb8040822f04ec4b2869902fa01a408b8141043a02ca0bec13b0d320fcc4b2806d21be0c2c20480d70372275209dc22d025a0dbc469837702fa102c0c9823d02760fbc144413b8276142a0bec22d025a0dbc4698377137e41ec03183c30c4e59444b2416b8b4a05ac32441758356375200ec2910039054638d81510c8208320b8c287073d057e2398068829705c40d7404782960d7413180bb03ce07a402384288297138426d84d505ea10a404894f1029605d47dd8585080d052e1ae826302be090c3558249079e00a40a5415fa9e2017410d815e82eb024402e868b171502460c5805d012205d48fa8cee81df585423a8ba3003102e6083803907b901f6214860f00fa03bc10080c102fa0604302806d00d602e413c9615287d05f630780ef040210a40608107035a05f418741d38a4a02ca0d6c60f01de0804214807d0182080c05d891703a606b415c868b0d5602e20d6c60f085203bc10080c1122e369c307842901de080448b8245035a0a7425d949e83a7041c9a18359075e0c9ca99821704ce3c82077c04b000203bc0ca41ad855e0ae20b4c12b001903be214860f275e012ca78805d042a099413c84db09aa00042e881ad1b9e05d40b480ef1b7a155c0e990ba842b01f42b68641042a3efc124426584ca0a760ec82b884cb09e427084db09aa183c21482f5275d098622880492811097619b83ff07d2034a0d3c33f067234140d38ce483fb119c23189ce83df00e405941bd820202ca0dac33306690626748833d1d3105864ad8045058d03660cb83e0817b0c54022836c807707941654005892a123c24e855280030014000803b005a0ec427f831f012e44d403d807f01b202f41e540d98b32444406c81b4817b0014000803b081a1bca01dc005000200ec16580bd00561404959831102c215540688f11090207bc24e807b0a8e00641d5907b1e6a236c19480cb082a0bc48288f55037a05320b0c5590b86032c1d58c850481052601491ce817b00040028f95000200ec16580bd0d7e00142aa84110d8a054c73180f082130be40f083ed01a70acc02289c4817b001401d82cb01a20004b0082af1fca042203bc02b0796025a01dc001000a01dc034840d04c218ac069927f06524e4c3354001866a001400e803b0002041c0b785bf0a1e02f404a809302c213e46f383af1e4205242d98181885205f61ae85d282930cd42df816f0a1e15fc1338647111a0524168863e82c300740008108817b0004034801d017a3dc41c640018076007419a8005059603440b0810702de16fc2a7831304ba1bec19b863f0cce18dc1a780010d1a1cd43cd84f08293036410a403b803a001401d80330292060433580d300d1052600e803b00660014068927f021100ee00e80050076052430386050a9a03420a4c1490852007430b41498076007400280d322da3d82069c32924fe4eb205ec069000a0804101838d067e59a4077401d803a102c206803b800a00ec069804f8cd63704029403b805a3dc41e3401d800a0b2c0689253000a0b2c034801d00760e9c1bf403b85960074034810700763dc41bf401d800a374c00e84291e6a3d8c7cb403b88520cd400283331f9e0624165403780fa1edc04b401d800a16cc0fe80d102fa034c0848637017a058434685890c8a169400e8037009e1ccc39c87570efa00ec338826505e104261c6806881a701a406985ff0719034e1bf8068800b034c19a8637021241ec03480cd02e60014a9a81830bfe0dc4357400581a605cc0848335020e15fc0a48d79000a08540f282a50faa0a72152c0d3066a15fc83d806306de04b411682a502560dba10ac4bb0d0505260698335020e1604066907b081e) (ReplayFast.packedGroup 6 0x209c2968fff0846043c0e740438b5e1ac4059820508c6188c3308b11008620a42b987d3236e544200ac04504ee0052033c0670081020e1ea81ee80f701141d1812b028e04040fc80b2802b01cc095839e800712d43588045002a4a0435d829f0ae6000c03e405585460002029c007008100762df8334803702f402840138b6e18fa006c5f90cd500261b0806900120d84034800d19d60cfc0c4400d86720cf4676400b8d1a05d469a40099d3233bc19d8e92800f002c0038009002610a4015809722d601ec00d80c100020774174811f001a3cd40f7401b8016001c00984290056002404b807b0e8e04ec00d810702a202cc01c90b500d20c1c1b983f50759006e02a92050211004e003800b0012245c6e0800100fa086a004c0070016024c004807d0026006c10c83b68037002c00d840b020e10240348007001201f40098001012a024c00e805301de02cc0ec85250d4a0e04341872f2759006e0098007001201f4005801d08a6006c07882ff08d61a0a009c007001201f400580c100d6114a004c00b0126001c00e80090ada004c33d8049038e086c06840098016001c00e8429001244c434182ff00ff086c03ac0c10001004e0058095003a10640038093076e3df4360853302c615b4009804984360002009c0070016007433d801305c2091c017c06b01a1004e00e8007001619ec035821b043d001e005801301263dac0098591000e036c0a940138016001c0108097226a2d9400e86c508223c9c35f81ae800f002c7ca800b1e8e1bcc00380130b1e025c015866b0bf217f40e040138026054c00580950756032c95993a5005e037c7ab80872afd00be8e793a48027041c0038f470016025c888802b00aa142c04881491e0d001e00580070126004c0a5800b0126004c1e5807b00f201fc00e92b30a020c44992807504c23de2009c3cb0016024c7a386f300d200742c581510bfa02cc1388e970072159c0098753060a0dca009c00b00f601e408f400b80160c24041801d009200bc341856d000e004c11181f1273601b402e815700d20216294852b0103041c033c1510165012600e91ed0d0600be23591cf0721002e041801d0a0200bc04280490b1e10241ce8401001601a405c80e50d7e019c7aa80db0185019e2808593093e036c06180992752020493080ef019d0126042802f0106140400e807500ce10340248597264e1aa42b18719093e038c79c800101860e1c08e9653001e0d9c2d040e38a020d0c11a4067810a00bc0418501003a01a47b880b901ca1afc2fe8597264e158c2c9849f01b60004061870b07a60cf4033847501c50396a4a81ba810b020c28080db0199019e28093270b2e3d8c390402f8106140405c802f010a06ec36480db00ce0b94072814480cf019c15491ce80cf019c2408222805f112420c802f01b701ac9cc402f81e600bc11140b9803a112c2478311062e1c4c07940858aca020c280801d25f63dac7c586a70d7e1b0c00380130446077c9cd813e81070d8c363860f04c6007497d86bf0de901de78c8d09067a3c2a005c00b0005013e0d082ec806f09fc000401d8976007404280770912013c18483e709c6032401b8106809f021425d801d010612e48dd80770172089c25d8085009e1b2c0418dc1003a01dc19b8055020e054408640b987ce00041b0806901b637040d3838080ef021425c84bb010646ec00e939b017201a403b80db8002036c19d824c81b734d40d88e9480ef4e6c1f380768173020c9cd84b9097646ec00e83e70912036c93f8fe5020e02cc08490270171036e041939b000213ec04284b9097646ec00e93ad028a05cc01786cb0772044c43e8d35071234ea042c0830daa1b3c25d801d010a06ec99381510166036c9cd8c6881b706ec1f384d8810b020c28086cf097212ec8dd801d091200ac8b580850c3201a41f384f327361372042c3e7020e46cc1f08108810712ec2458487090a020c30782b900fa1b2c136841c81071b3c27b405580d205b41fb81e0806f042494180ab01b60dca00ec01d011a015430784b90976007402a8037011a128424686b102e6020c365939b017e46ec0428221023e0dca042d1bb011a055c1c583351d56326c64b8e95022604442d38e5f04161834119824f0496266412b862f070a336c34d87db0f1609a2041c085003a023402a81730d960c2425c84bb237600040d88eab020e044c2d3802f1cbe030c105811101060f6436f82330496095c14580ef0165044e0d8808d0772044c6ce4085803a023402a81730d9612ec01b8151016602340b985ff0306093a02ac01d011a12ec36786d5010a015436e8501273606ec9cc932723ae04fe63480b2810b1b3c00e808d097212ec8dd86dc80ab0074367808d0dba00743678037011a12ec74b8055027e06ea02ac01d0d9e00dc04684bb037633cc7539327067a094201bc085003a0234118401d8976015400e80370276015400e8037010b1b3c74f4037891a12ca00ec055003a021401b8e9f018212ec0a18dc10cd5050e25d84b923d23a5c15d835100720574059403780aa021400e86cf00d212ec01b84290496003401c80b302a25984083805d275a0722042c4bb00aa007404286cf00da00dc2148473001a00e40598f572d3e06a4079413b840637040a1408580aa021425c84bb005a1c72042c055097600740428dc100a6)))) (q (q (ReplayFast.packedGroup 6 0xc92074c04504260104150843f066a52740bf80030cd20b646958ecf09ea3eca057c011008a415c028827b01d20bac9958107008203fc001804501660abc32981eb056619f405740e9a0ae004400182d52c7602cc157829b015f00e41d64011815e0eb4008905703ca1db40f740af8586000a018c04502320ac42378003006203a499580b300720eb409080f2806301140018213026202cc01c83ad00a200c416e8b5f015d04c6001815103660a4c0204119808a003c098846f02560462098c00f02561d4c0038051001e04c425b800300820a3c000806b0a1a05b404f80930192098c307840b03aa03f20b6c23901eb03443354003800601141a680f482d3001c151804082c7140407e415d8742000c12b415385460a6412b414b852a0b820a4c0ab0195051621483b104c5050e2028106827f0c3c30281068277183c17e84f507ad04dea7b81068117022c0834067ac4248cc03340b186ea0442013c027016104be06882ca80a3014405b412384a2068a08dc251020d03ae12d8661094a587407580d7022902de06c800080a3016403080b7017e090402883bb025a048a05bc123023605e4035822700b201841dd805d04b204b40288241015659ec05b4127910a211c30d90850165046e08d8123851a000c0c282810243016403080a90481046e1dd88b300b201846488241013a006208bc321222e070a08ac15f044e03ca089c227019504460e183de821b04ec1184109800e0642002c48b0009041613980008203001c1d240fd800e4d9a07ac003077903be00382ac81cb001c7cf40e3800e407206dc0070b2903660038194819f001c2cc40c5800e2e1a05ec007099d02e619b831c81630cdc18c406986ca01a204dc35f00d1025e186806881231024034406580ca01a2047c54d00d1022e2a48068810714fc034406386b201a202fc32d00d10146882810480870bbc0228842806b0bcc022884480470a640004015865e172a001c045006a00540828007008201440228035002a008c045813708de000c059862523f204c440d91c306161f4c02e951500d1000e0288035002a008c0018147098e06dc3368043006a0054003804100a2104c0018147098e06dc12a81872be213940f683410c360a9a028c007008a00d400a802301161d4c09b845f008217241404023808a005401a81370952000c0a384c7036e43d43a9845f004619d4082813100f641ec2008375000e176c034804107f6414c14785370fba195c19582af0a5a014402f80f900c2036202fc1f32a9620e409784c0804700d400a90f50ea60e7c011844d08ea02cc0228015006a04dc0018147026210048a5859f000e010434f957b2305008e00a8045006a04dc0018147026203e407a8ba30802008c06f8197052d00d604190f501060114095803500e6018c26381b70cea00e4059804380be010a041c04502560ac401a80730cea018c0db8039016611d41ea81211fe63cd4b308ba320f610cc06b804b004601740348529225a0bac20080832c2a03bc0cb8f4d237a114402840839fe611d408b95ec80a311d44088675098e170422280c503ea13942a281148087346c2098ff31e6a598407082ab06a500d6022812b03de00d4021932b0562118414440438dd204ac008c045002100d6374812b008a00d4008c011042500d60f784750cda0b2437480450256018c26380fd002a06dc99582b1095e01440a88041011e1f1c041861b27a2134c2ff854b0a6214f42fa8043006a3eda047c69f098a101408d408383de0114095932b056212bc5e2842280a304ac0f786e900a2001c02081e5104a4f44413861b1ffe44ec1dd406d8bb60aba031c0030256034a021c187185500d624c837b0bd1005600380148063003c2ba82fa802b01140208015050a00c4059803510fe09da01dcfff1fad00d615795d2806319b400a8003001e034c13d80ab0926018c01d40158082000c00780d3036e011436d82770d3e0eec114962b001e000c06986db04f606dc114804504ee209c1ed859f036e02ac71b8fa30dc5000e00a800f0262005400780450006041c09583f3095216ac0038041006a01a499f81230fba21c4296805d2386473cb30846f01ae00c41a39268806b01b4239830b1e6a03cc01880b301ae451a00ac05307761ac400a80b3008a000c08385ab078206dc14781e3006a0bac0218039026d010e0588062802b011400181070b560f040db80150776001c020827b03c600d4175806305b646bcb1287ba806b17540f2866e802b011409b8003020e11d48e1907b00ba049c0344003808a000c00a81cb010604da00ac0030bb601141ea81bc8007005400184a9008601a499f87db20061ef41f78323078216bcaae908d224e026c23e8097006a102c0484003808601a419181b7008a01cc001813701fa00e4059847523863fcc0a8866d1e6a0174011804105261a7c170808f1a2e03bc17583e701260a8c2738667033e0b3c22d4003808a01cc003804105261a7c1708003102a20341dd40438086014a048c1bf038a3a747148c7b1c21010e0228043010f09dc0b84043808605a4043829321ea0b82043c69f0b5e04ac21d830b012d010e00a80430a92021c22f829300da3d2426982e1047e0242043c54908e21a7c2d788130c36021c377922b058a02e400783ba817301140824097808a0a7c1da4087896a) (q (ReplayFast.packedGroup 6 0x1ac157801f025201ba00dc0750001004602080010816079400d8401002205a4758401b800a0004205810701220e9c1d580c10afe01da005c0010816100400585d500360794758400b800a000420581070802002c2ec80d9292a0462005c0050002102c08384010122002c02e8529006219241748e6c806302bc04f81410089002e000840b020e100404883e7003e02cc292800a803f19a4002806b04320e4a00ec72102c6055a008c61301c1003e11f860e800b148c000840b020e100404883e7000a002e00380410afe17b43fa87ff0f7a1f8c99d83a101a6054c19185ab079211dc2f2400582de0004023860f00fa01fa000c0050002004400f8107003a002c274813102a9002e00f8001003a00440b4400580220efc00580cd292a2d941314003807a027495180188003007c00180110002002c05b800f000a0efc3078063231e141c25b80b8800b041c01882630a0203bc9cd800514d6074c39040318aca058c071803102cd007e0008011001600cc00f83bf286e059c5b28008803f1a4c0dd8173003e3d54063401f80d64e6c0b640038022002c001800f821205a46d781ba8007041c008800100161bf4001801f0461000e038800700820fec0018153004604e4007939b00ae098a038c09507f60fc40694063961e0c2200ec00703c90006008800b000200cc1df801d0422098a00ec001002200cc1df85870b1a002c00e81bb286e025c091807109cd00767aa813b1675000600380410022002c0838001003a018c09c813d053204ac69e8ea3034a15bc0b18e2e80c7002c0088001003a031478280ef0abe02c413180a10331007600883bf0c1e0c2409f8f61250604ea000c107000e01042bf8001077e0c24118833500c6031c9418299000500060838007008213d405e80fd027a098c9cd8001004604ac0eb8d3c8023004400e8093011e020c9d5800d01e9024e00e8011000e010400581070afe024c74d80bd027a0252049c01d0016041c06d8007008215fc00880930006175c05e80dd1c59036e003804100460a64038812e812b001c020863f1d3a0a64095401d803a036431f401d8022007404a80cb2736003403580f4812b02ec05b401d800e010408383fb003a02ec0a98000803b041c1f883fb000e01042bf80110016007414c8335017a036a00ec10707f60572008c00b01ca041c00380410afe00740498095026605641d783b1028a00447508e9b1ec2141c292833f017202cc082805b04cd056600e80d9076504ce09985d7027d0396019800900d60394004401d803a00cc091807101cb05b406c80d0803b00741d882270011007608380d90039036e7a780d28017036c0058033077e0b9c05b8b650471036e00580db01ca182c06c815901a1039607293a502b301ac05b40e5801600cc06d84f700120364017400b81b2002a00fc0ed02c6004a005c10701b6007409c80e501de13fc31f81710d7a05640058639003e16220b8c001005e0b2a0b6c60b262619aa04dc15f044e026a06dc16d02de011a001c09f07f604f4001404789ea003406d80fd008d05b60b6816f00fa01ac024416fa73602da0b6c16d275a03d603e821b01e905b61df8f610c1d05a60b980ef0db9059e076800b06721af20aac0fd0375025e03280970345053ea218018827701c4063413189fe13e409f412b808a16ac057412996c2098a08cc5db0c1e10a40da80c106ae01ba087c345087a0d2a07fc0390075000e00181da81e7000c0cd40e980060e6a070c0030731007e001801e81bb000c1b440af80060b8a052c0031385027e00182568113000c4eb407b8006259a039c0031331015600189de808b000c0aa403b8006053a018c4ff01b5005604492c306110046020821b040d003e0b783348007000c0038041044e0152001c01108c2001c0208003008a003c04c809f015a029400a80b300620acc01382e10e0e1f2c09887c708fa041c3de8776806300540598003001e0294056809f0152001c0208011095e011409582b7267e1f74296870705ee009eb0a8acb00310056001800f015a02a404c800700820044257804500720eb415b933f0fb61f743de852d1ffe20c49a4400f80065074022800f004e092c1d680390166005408381310816032406582f7012a024c02c8166802b003c1d6803901660114013824b000e010400185db00620acc1ba8401002a45f47a783df052607942e284590e2e0bda018c0070082015419183f10bb6003c1d6803901660114013824b00221184003804100960164035806100ba14a41a487a30f4a49242968fff00e61c1c33482f72c2a006404980c900620e4c30d913b00a100c69cd860f018a04ea007c045000e010400884af001e04ac01880dd00f6041c829803b0fb901ee095800f008a009c12580031a86102c15b80c901960fbc0358169015d00c60038041001e0114013824b002200c4083807b07aa102c1f780b30192032c8a3806b021e02be06885368063001c0208011095e414c3ee8fff015e48ba013c383030200c401340af8d420142013c3ad007202cc23a8011060a0e0c003841b01f209ec013868c806350740014011808a04641588031000e0044057817f000603a4079880301fe1f5c070913905b2134cb3f823681ff000c3198d2a81e700440578129000503a6022821300820a8421f833501d202cc15792cd0c4a) (ReplayFast.packedGroup 6 0x3404f84650082006c07881ff01ae4cac8af80728013001c3748009001a0104007809f001a010402886a31fe64f447d7861b2be2007c15a8073003a43d40ff400d800a0032007c023001e027a011c0510962004c0598b3321261f72007c6b1001e184a002c007000a0102001c12b00050006001800100ed008600080570005007e0ad8002803b0734001401ba17a000a00cd2670005005e8298002802b15f4001401387f2000a008c5290005003e0368002801b000412540098022000a002c0010006015c0c740038002006c00480230006003402380330166010407490fb094e0ed4233804b044e01ac15e83f500ba1f7c12f852b21ca412c92b4003801a0004028800900e2008c264801b008e00cc020828300061be437e802f000a05ec05f803d013a04740128063002a006420c849f097a089c06a80e708de0c6c21b400580460144004803300360104141802f019200c400f82d30482016c01f80048007008c00180bb0249000e0118009001e00940018124801f183c1318565110e5a840ce400d8c26006a004c017003a0eb40f78f350002002400b801d03c2003c05f80bb001a0534056825d00250036000801700aa00741d6806b00ba00e4059806f00821a7c007803d0012006c16081e117a2034c05080270db20b82004c11b00420194066802b005a012400680088043000408d800f22d601d200ec001002e078402a800f0132006c05580a901a60e841b582bf0b5e019c41587c3079a1f641f380db00e9003e00b8055002e003c010801c804701f400d402180a200dc00d401d8002006c00e80d301e607841d0800700821a7c5e8811b01b6032200ec1430122032401086850481003e007801b030e1b32007c01700360eb401c80b300de0104007806b0045003e000801b002e07841d682c1007202cc01480d301160c8c12e801d0b3e11d402e80431e6a030402282590c260b8400f80311fe6003c40940458036005c1d68039016601bc02082990b49010e0648e9f01a20ba41e240298002050c09b80c901960df439f401da0c6019a00bc001002e0dcc0008029002e0074027804d0116049402882b50d4659442978164806f048401b40298002005c00e804f009a006c04c8029013a02a40518165057e16bc033882b105a1f0c3f1804301ce04541f7865a80870004ad8933f051100d611380f88053000400b810a803b000400b801d01560dca00ec143002e032406580210002010c1b94017803600740a180170192032c045806b07ea3a7c06882e91cd5005e014801b20ba006c014801d015a083c05380a10286053401a82bd0fb6400c00b40358002029c05081c3044e057c04d80cd00d200b40a78208802f006c3f38797002e02cc0378f35004e010403582e100ba0a548b240178036005c029401d8052007400d812d028d00a6b288035005202ac0488021008701641204029806a007400d816105be0afc021808b00f2028c08a80d70052039c00c80a501be0b8421680eb01020102021c01d05be006c0b082bf006a12941fa82bd0fb61dfc80180670b3e010c028885d016601bc020804505060634371404387ea129405d80511e6a2174059403589960074252801b00c202ac0518161006a010c16f82bf00a21a8c03d83f508ca0af4956885d0fb61f7432e86630cca02cc3bf90031ffe01bc03380410b5a0a0ca7f912f0ae613bc18487ef031a487c3b7827504de136c0818857026a346c31680a480f7046c03ac2270199018600e80c902860b7c064814302c20f9c252805110ba023c059404580a20a0c08f80fb045d00761f584a5008a026400e811b044e03340468061099a10f4233914901661efc03a87b32359018600e83eb094a1f6c3ee87bd0f6645247a083210606026a022c3eb06d60f04252801b0116119415e83230fb61f743ef87bd20061ecc3e990e5079201140428f41072e0c0c182857300c20304049807f023e049402880fb012a010403786d7016600c4a0d808920ae0b5c041807a812b1a841418655294d024e096801a80ff0004080406188ca030c307804b00d6018402c90c500ba0904291852b025a02cc3a9812700fd021604582bd0fbe43943e987dd1ffe0c8c23283eb094a006c04680c3009601ac0308059218a55e40bb805d04820c0c1c78085025a01041cf8753260e049c0a5404588ca032404680448117046c0894045857a1f7c87287dd0f661f6c3de83f5094a0dac00e91e1072e02642cf85730196168c09f401d8c021f6200dc09301660254028801b010e5944022809f0002092c252885d01160fd4055811f09360f9c088401b80020254ae996a12ca601c40ae801d0036022c0864095812603fc05940938002092c04f808f00a102460a18148811f01bc02080b72bca089a045c001011d01f6003802300810036006807c80eb022c03a408f84960fac057408385c20dfc0ff827d006602bc2d7808680ff11d407b84d280270004003801301da14e4118406780ce041a03bc5db04d501d6091810680e31b6c083406f82a2041a006c00d020d018e0e8810680af176c06740478e2a041a019c711020d00c62ff8106803f17f4083401d8bee041a00dc5f1020d00462ed81e480171324a06400582d60172000c007000202442058107001601742948005016e0ff4060801c80170364008800b000a0004205801b0596))) (q (ReplayFast.packedGroup 3 0x194405a81fe8037000c00b83e50936047c0084019801e014a00bc0ab0021000e00880030156003404f84a50022000c0e180170fbe43943ee852d08ca0cc4009811f0482123400681c328ba01cc08b92850096192a001c00d00a20064190809f002602bc001836b22850066006809f0026129400480870f7e1ef47ff87db19b62ccc03980b30ff2010499581ff0031000e00680af0642027c0098009010e049408f82dd091a000c89386030f7a017c3ed824119b65174039401180a200ec0f7800d013e004c2528009010e0a2400b84650fbe439400e804b00d60174008810f060a01cc3fc932b008207fc00d401d800e) (q (ReplayFast.packedGroup 1 0x3400480870082003c00a809f002611d40058cc3000200d2008c00d00320024043801b0b8e170400b8003002219a423a96dd0016121c60386fd088a) (ReplayFast.packedGroup 0 0xa001c00180110042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38249 : (runProg 6 (evenMask 217) (s38249,get4 s38249 0) p38249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h64 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s38249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1309,Z5206,Z1309,Z1309⟩,⟨(R u72 Z2079 72),Z5792,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2887,Z7475,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z231 65),Z4388,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1522,Z5297,Z1522,Z1522⟩,⟨(R u45 Z2311 45),(R (R Z6356 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),(R (R Z7657 u24 24) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4692,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5545,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),Z6854,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3252,Z7818,Z3252,Z3252⟩⟩,⟨⟨Z1031,(R (R Z5139 u78 78) u93 93),Z1031,Z1031⟩,⟨Z1939,(R Z5718 u93 93),Z1939,Z1939⟩,⟨(R u22 Z2750 22),Z7193,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1325,Z5238,Z1325,Z1325⟩,⟨Z2177,(R Z5828 u112 112),Z2177,Z2177⟩,⟨Z2956,(R (R (R Z7568 u24 24) u88 88) u92 92),Z2956,Z2956⟩⟩,⟨⟨(R u72 Z330 72),Z4464,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1538,(R Z5329 u93 93),Z1538,Z1538⟩,⟨Z2329,(R (R Z6484 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u45 Z3115 45),(R (R Z7678 u24 24) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z773 u75 75) u80 80),(R (R Z5062 u78 78) u93 93),(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨Z1784,Z5576,Z1784,Z1784⟩,⟨Z2626,(R Z6945 u64 64),Z2626,Z2626⟩,⟨Z3308,(R Z7852 u64 64),Z3308,Z3308⟩⟩,⟨⟨(R u22 Z1101 22),(R Z5155 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1976,(R Z5741 u93 93),Z1976,Z1976⟩,⟨Z2790,(R (R Z7236 u24 24) u88 88),Z2790,Z2790⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4160 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1354 u92 92),(R Z5265 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2216 43),Z5858,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2985,Z7599,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z392 72),(R Z4569 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1582,Z5378,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6657,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3188,(R Z7736 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z5080 u78 78),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1858,(R Z5607 u93 93),Z1858,Z1858⟩,⟨Z2667,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2667,Z2667⟩,Z3451⟩,⟨⟨Z1163,(R Z5171 u78 78),Z1163,Z1163⟩,⟨Z1996,Z5760,Z1996,Z1996⟩,⟨Z2827,Z7406,Z2827,Z2827⟩,Z3683⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4228,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R (R Z1434 u12 12) u27 27),Z5281,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u43 Z2244 43),Z6074,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),(R (R Z7640 u24 24) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z489 76),Z4624,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1625,(R Z5510 u93 93),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3207,(R Z7781 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z989,(R Z5111 u78 78),Z989,Z989⟩,⟨Z1886,Z5639,Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R Z7033 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3528⟩,⟨⟨Z1193,(R Z5187 u78 78),Z1193,Z1193⟩,⟨Z2046,Z5776,Z2046,Z2046⟩,⟨Z2846,(R (R (R Z7433 u24 24) u64 64) u88 88),Z2846,Z2846⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1313,Z5225,Z1313,Z1313⟩,⟨(R u72 Z2088 72),Z5806,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2891 u88 88),(R Z7488 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4404 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1526,Z5301,Z1526,Z1526⟩,⟨(R u109 Z2315 109),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3083,(R (R Z7663 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4700 u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1754,Z5549,Z1754,Z1754⟩,⟨Z2574,(R Z6880 u64 64),Z2574,Z2574⟩,⟨Z3261,Z7828,Z3261,Z3261⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5143 u78 78) u93 93) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1955,(R Z5723 u93 93),Z1955,Z1955⟩,⟨Z2768,Z7216,Z2768,Z2768⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1332,(R Z5242 u112 112),Z1332,Z1332⟩,⟨Z2197,Z5836,Z2197,Z2197⟩,⟨Z2962,(R (R Z7572 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u72 Z334 72),(R Z4528 u93 93),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5336,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2333 45),(R Z6536 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3139 109),(R (R Z7682 u24 24) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z780 16),(R Z5066 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u107 Z1815 107),(R Z5580 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,Z6965,Z2647,Z2647⟩,(R Z3315 u112 112)⟩,⟨⟨(R u22 Z1105 22),(R Z5159 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1983,(R (R Z5745 u93 93) u112 112),Z1983,Z1983⟩,⟨Z2796,Z7246,Z2796,Z2796⟩,Z3656⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4168 u78 78),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1359 u92 92),Z5269,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2226 107),(R Z5863 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2989,(R Z7604 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4577,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1592,(R Z5385 u112 112),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6694,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3195,(R Z7748 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z5084 u78 78),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1862,Z5611,Z1862,Z1862⟩,⟨Z2671,Z7001,Z2671,Z2671⟩,Z3456⟩,⟨⟨Z1167,(R Z5175 u78 78),Z1167,Z1167⟩,⟨Z2017,Z5764,Z2017,Z2017⟩,⟨Z2831,Z7419,Z2831,Z2831⟩,Z3708⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4244,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1472,Z5285,Z1472,Z1472⟩,⟨(R u43 Z2250 43),Z6156,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z501 76),Z4640,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u16 Z1637 16),(R Z5533 u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2523 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,Z7785,Z3211,Z3211⟩⟩,⟨⟨Z997,(R (R Z5116 u78 78) u93 93),Z997,Z997⟩,⟨Z1890,(R Z5646 u112 112),Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3540⟩,⟨⟨(R Z1198 u88 88),(R Z5191 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2050,(R Z5780 u112 112),Z2050,Z2050⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7444 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1317,Z5229,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5810 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4420,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u22 Z1530 22),(R Z5305 u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u109 Z2321 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3099,(R (R Z7667 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z685 16),Z4716,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1772,Z5560,Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z6899,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3292,Z7834,Z3292,Z3292⟩⟩,⟨⟨Z1056,(R (R Z5147 u78 78) u93 93),Z1056,Z1056⟩,⟨Z1964,(R Z5732 u93 93),Z1964,Z1964⟩,⟨Z2777,Z7225,Z2777,Z2777⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3954 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1340,Z5246,Z1340,Z1340⟩,⟨Z2202,(R Z5844 u112 112),Z2202,Z2202⟩,⟨Z2973,(R (R Z7576 u24 24) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z341,(R Z4548 u93 93),Z341,Z341⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5348,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2337 45),Z6577,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z5070 u78 78),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u107 Z1828 107),(R Z5599 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2659,(R (R Z6973 u24 24) u88 88),Z2659,Z2659⟩,Z3337⟩,⟨⟨(R u22 Z1115 22),(R Z5163 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1988,(R Z5752 u93 93),Z1988,Z1988⟩,⟨Z2815,Z7263,Z2815,Z2815⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4184 u78 78),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R u91 (R Z1407 u75 75) 91) u92 92),Z5273,(R (R u91 (R Z1407 u75 75) 91) u92 92),(R (R u91 (R Z1407 u75 75) 91) u92 92)⟩,⟨(R u107 Z2232 107),(R Z5867 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2993,Z7619,Z2993,Z2993⟩⟩,⟨⟨(R u65 Z440 65),Z4592,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,Z5399,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3199,(R Z7761 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z967 91),(R Z5102 u78 78),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1867,Z5615,Z1867,Z1867⟩,⟨Z2675,Z7005,Z2675,Z2675⟩,Z3464⟩,⟨⟨Z1185,(R Z5179 u78 78),Z1185,Z1185⟩,⟨Z2028,Z5768,Z2028,Z2028⟩,⟨Z2835,(R (R Z7425 u24 24) u88 88),Z2835,Z2835⟩,Z3715⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4284,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1488,Z5289,Z1488,Z1488⟩,⟨(R u107 Z2276 107),Z6226,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R Z4656 u112 112),(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5537 u93 93) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2528 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3236 u64 64),Z7792,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1004,(R Z5120 u78 78),Z1004,Z1004⟩,⟨(R u45 Z1905 45),(R Z5709 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2731,(R Z7132 u92 92),Z2731,Z2731⟩,Z3566⟩,⟨⟨(R Z1278 u27 27),(R Z5197 u93 93),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2055,Z5784,Z2055,Z2055⟩,⟨Z2868,Z7453,Z2868,Z2868⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3875,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1321,Z5233,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5824,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7526 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z300,Z4448,Z300,Z300⟩,⟨(R u22 Z1534 22),Z5309,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2325 109),(R (R Z6478 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3103 u92 92),(R (R Z7673 u24 24) u88 88),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z732 16),Z4732,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1779,(R Z5567 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2613 113),(R (R Z6934 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3299,(R Z7845 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(R Z5151 u78 78),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1968,(R Z5737 u93 93),Z1968,Z1968⟩,⟨(R Z2784 u86 86),(R (R Z7230 u24 24) u88 88),(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4140 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1350,(R Z5261 u93 93),Z1350,Z1350⟩,⟨Z2206,(R Z5854 u112 112),Z2206,Z2206⟩,⟨Z2979,(R Z7588 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z352,Z4561,Z352,Z352⟩,⟨Z1575,(R (R Z5368 u93 93) u112 112),Z1575,Z1575⟩,⟨(R u109 Z2361 109),(R Z6597 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),Z7703,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u22 Z894 22),(R Z5075 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1849,(R (R Z5603 u93 93) u112 112),Z1849,Z1849⟩,⟨Z2663,(R (R Z6977 u24 24) u88 88),Z2663,Z2663⟩,Z3355⟩,⟨⟨Z1159,(R (R Z5167 u78 78) u112 112),Z1159,Z1159⟩,⟨Z1992,(R Z5756 u112 112),Z1992,Z1992⟩,⟨Z2820,(R Z7289 u64 64),Z2820,Z2820⟩,Z3677⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4212 u93 93),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1424,Z5277,Z1424,Z1424⟩,⟨(R u107 Z2238 107),Z6034,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2997,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2997,Z2997⟩⟩,⟨⟨Z466,Z4608,Z466,Z466⟩,⟨(R u91 Z1616 91),(R Z5409 u112 112),(R u91 Z1616 91),(R u91 Z1616 91)⟩,⟨(R u113 Z2509 113),Z6788,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3203,Z7770,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z979 91),(R Z5107 u78 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1879,Z5626,Z1879,Z1879⟩,⟨Z2679,(R Z7021 u64 64),Z2679,Z2679⟩,Z3500⟩,⟨⟨Z1189,(R (R Z5183 u78 78) u112 112),Z1189,Z1189⟩,⟨Z2038,Z5772,Z2038,Z2038⟩,⟨Z2839,(R (R Z7429 u24 24) u88 88),Z2839,Z2839⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4308,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1492,(R Z5293 u112 112),Z1492,Z1492⟩,⟨(R u45 Z2300 45),(R Z6310 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,(R (R Z7653 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R Z4676 u112 112),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5541 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3241,Z7803,Z3241,Z3241⟩⟩,⟨⟨(R Z1015 u24 24),(R Z5124 u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z1925 109),(R Z5713 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2745,(R Z7171 u64 64),Z2745,Z2745⟩,Z3582⟩,⟨⟨(R u91 Z1296 91),Z5202,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2063,Z5788,Z2063,Z2063⟩,⟨Z2877,Z7459,Z2877,Z2877⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1310,Z5207,Z1310,Z1310⟩,⟨(R u72 Z2082 72),Z5793,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2888 u88 88),Z7481,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4392,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1523,(R Z5298 u112 112),Z1523,Z1523⟩,⟨(R u45 Z2312 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),(R (R Z7658 u24 24) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4696 u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1731,(R Z5546 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3255,Z7819,Z3255,Z3255⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5140 u78 78) u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1943,(R Z5719 u93 93),Z1943,Z1943⟩,⟨(R u22 Z2754 22),Z7200,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1326,Z5239,Z1326,Z1326⟩,⟨Z2178,(R Z5829 u112 112),Z2178,Z2178⟩,⟨Z2958,(R (R Z7569 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u72 Z331 72),Z4468,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u22 Z1539 22),Z5330,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2330 45),(R (R Z6486 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3121 45),(R (R Z7679 u24 24) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5063 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1789 43),(R Z5577 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R (R Z6947 u24 24) u88 88),Z2628,Z2628⟩,(R Z3311 u112 112)⟩,⟨⟨(R u22 Z1102 22),(R Z5156 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1979,(R Z5742 u93 93),Z1979,Z1979⟩,⟨Z2793,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2793,Z2793⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4161 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1355 u92 92),(R Z5266 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2217 43),Z5859,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2986,Z7600,Z2986,Z2986⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4571 u112 112),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1586,Z5379,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6658,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3189,(R Z7739 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R Z5081 u78 78),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1859,Z5608,Z1859,Z1859⟩,⟨Z2668,(R Z6996 u92 92),Z2668,Z2668⟩,Z3452⟩,⟨⟨Z1164,(R Z5172 u78 78),Z1164,Z1164⟩,⟨Z1999,Z5761,Z1999,Z1999⟩,⟨Z2828,(R (R Z7411 u24 24) u88 88),Z2828,Z2828⟩,Z3684⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4232,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1436 u12 12) u27 27),Z5282,(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R u43 Z2245 43),Z6086,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3011 43),(R (R Z7641 u24 24) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z495,Z4628,Z495,Z495⟩,⟨Z1626,Z5511,Z1626,Z1626⟩,⟨(R u113 Z2516 113),Z6809,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3208,Z7782,Z3208,Z3208⟩⟩,⟨⟨Z991,(R Z5112 u78 78),Z991,Z991⟩,⟨Z1887,(R Z5643 u112 112),Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7036 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3531⟩,⟨⟨Z1194,(R Z5188 u78 78),Z1194,Z1194⟩,⟨Z2047,Z5777,Z2047,Z2047⟩,⟨Z2852,(R Z7434 u92 92),Z2852,Z2852⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1314,Z5226,Z1314,Z1314⟩,⟨(R u72 Z2091 72),(R Z5807 u112 112),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2892 u88 88),(R (R Z7489 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z244,Z4408,Z244,Z244⟩,⟨(R u22 Z1527 22),Z5302,(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u109 Z2316 109),(R (R Z6457 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3089,(R (R Z7664 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z676,(R Z4704 u112 112),Z676,Z676⟩,⟨Z1768,Z5550,Z1768,Z1768⟩,⟨(R u49 Z2579 49),(R Z6882 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3262,(R Z7829 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5144 u78 78) u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1956,(R Z5724 u93 93),Z1956,Z1956⟩,⟨Z2771,(R Z7217 u92 92),Z2771,Z2771⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1333,Z5243,Z1333,Z1333⟩,⟨Z2199,(R Z5838 u112 112),Z2199,Z2199⟩,⟨Z2963,(R (R Z7573 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u72 Z335 72),(R Z4532 u93 93),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1567 u86 86) u93 93),Z5339,(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R u45 Z2334 45),(R Z6552 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),(R (R Z7683 u24 24) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z781 16),(R Z5067 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u107 Z1818 107),Z5582,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6967,Z2648,Z2648⟩,(R Z3316 u112 112)⟩,⟨⟨(R u22 Z1112 22),(R (R Z5160 u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1985,(R (R Z5746 u93 93) u112 112),Z1985,Z1985⟩,⟨Z2797,(R Z7248 u92 92),Z2797,Z2797⟩,Z3658⟩⟩,⟨⟨⟨Z141,(R (R Z4172 u78 78) u112 112),Z141,Z141⟩,⟨(R u91 Z1397 91),Z5270,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2227 107),(R Z5864 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2990,Z7609,Z2990,Z2990⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4580,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u91 Z1603 91),Z5391,(R u91 Z1603 91),(R u91 Z1603 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3196,(R (R Z7753 u64 64) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z936,(R Z5085 u78 78),Z936,Z936⟩,⟨Z1863,(R Z5612 u112 112),Z1863,Z1863⟩,⟨Z2672,Z7002,Z2672,Z2672⟩,Z3458⟩,⟨⟨Z1168,(R Z5176 u78 78),Z1168,Z1168⟩,⟨Z2018,Z5765,Z2018,Z2018⟩,⟨Z2832,(R Z7422 u64 64),Z2832,Z2832⟩,Z3710⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4248,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1473,Z5286,Z1473,Z1473⟩,⟨(R u107 Z2270 107),(R (R Z6186 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z505,Z4644,Z505,Z505⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5534 u93 93),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R Z7786 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z998,(R Z5117 u78 78),Z998,Z998⟩,⟨(R u45 Z1892 45),Z5647,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3542⟩,⟨⟨(R Z1199 u88 88),(R Z5192 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2051,(R Z5781 u112 112),Z2051,Z2051⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7448 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1318,(R Z5230 u112 112),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5811,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4428 u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1531,(R Z5306 u112 112),Z1531,Z1531⟩,⟨(R u109 Z2322 109),(R (R Z6466 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3100 u92 92),(R (R Z7668 u24 24) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z688,Z4720,Z688,Z688⟩,⟨Z1774,(R Z5561 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R (R Z6905 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3294,(R Z7836 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z1084,(R Z5148 u78 78),Z1084,Z1084⟩,⟨Z1965,(R (R Z5733 u93 93) u112 112),Z1965,Z1965⟩,⟨Z2781,(R (R Z7227 u24 24) u88 88),Z2781,Z2781⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z5258 u93 93),Z1341,Z1341⟩,⟨Z2203,(R Z5845 u112 112),Z2203,Z2203⟩,⟨Z2975,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2975,Z2975⟩⟩,⟨⟨Z343,(R Z4552 u93 93),Z343,Z343⟩,⟨(R (R Z1571 u78 78) u86 86),Z5349,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 Z2338 45),Z6578,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3176,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5600 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2660,(R (R Z6974 u24 24) u88 88),Z2660,Z2660⟩,Z3351⟩,⟨⟨(R (R u22 Z1119 22) u24 24),(R Z5164 u78 78),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1989,Z5753,Z1989,Z1989⟩,⟨Z2817,Z7279,Z2817,Z2817⟩,Z3672⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4188 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u91 (R Z1409 u75 75) 91) u92 92),Z5274,(R (R u91 (R Z1409 u75 75) 91) u92 92),(R (R u91 (R Z1409 u75 75) 91) u92 92)⟩,⟨(R u107 Z2233 107),(R Z5868 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2994,(R Z7622 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),Z4596,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1607,Z5402,Z1607,Z1607⟩,⟨(R u113 Z2506 113),(R (R Z6781 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3200,(R (R Z7762 u64 64) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z5104 u78 78) u93 93),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1873,Z5616,Z1873,Z1873⟩,⟨Z2676,(R Z7008 u64 64),Z2676,Z2676⟩,Z3465⟩,⟨⟨Z1186,(R Z5180 u78 78),Z1186,Z1186⟩,⟨Z2032,(R Z5769 u112 112),Z2032,Z2032⟩,⟨Z2836,(R (R Z7426 u24 24) u88 88),Z2836,Z2836⟩,Z3733⟩⟩,⟨⟨⟨Z194,Z4288,Z194,Z194⟩,⟨Z1489,Z5290,Z1489,Z1489⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6302 u24 24) u88 88),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z4664,(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5538 u93 93),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2530 49),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3237,(R Z7793 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z1005,(R Z5121 u78 78),Z1005,Z1005⟩,⟨Z1913,(R Z5710 u93 93),Z1913,Z1913⟩,⟨Z2734,(R (R Z7136 u64 64) u92 92),Z2734,Z2734⟩,Z3569⟩,⟨⟨(R u91 Z1283 91),Z5198,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2057,Z5785,Z2057,Z2057⟩,⟨Z2869,Z7455,Z2869,Z2869⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨Z2155,Z5825,Z2155,Z2155⟩,⟨Z2946,Z7533,Z2946,Z2946⟩⟩,⟨⟨Z320,(R Z4452 u112 112),Z320,Z320⟩,⟨Z1535,Z5310,Z1535,Z1535⟩,⟨(R u109 Z2326 109),(R (R Z6479 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3104 u92 92),(R (R Z7674 u24 24) u88 88),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z750,(R Z5057 u78 78),Z750,Z750⟩,⟨Z1780,Z5570,Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z6937,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3301,(R Z7847 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z5152 u78 78) u112 112),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1969,(R (R Z5738 u93 93) u112 112),Z1969,Z1969⟩,⟨(R Z2785 u86 86),(R (R Z7233 u24 24) u88 88),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4148 u78 78) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1351,(R Z5262 u93 93),Z1351,Z1351⟩,⟨(R u43 Z2210 43),(R Z5855 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2982,(R Z7595 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u72 Z380 72),Z4563,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1576,(R Z5372 u93 93),Z1576,Z1576⟩,⟨(R u109 Z2363 109),(R Z6598 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),Z7725,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z923,(R (R Z5077 u78 78) u93 93),Z923,Z923⟩,⟨Z1850,(R Z5604 u93 93),Z1850,Z1850⟩,⟨Z2664,(R (R Z6978 u24 24) u88 88),Z2664,Z2664⟩,Z3357⟩,⟨⟨Z1160,(R Z5168 u78 78),Z1160,Z1160⟩,⟨Z1993,Z5757,Z1993,Z1993⟩,⟨Z2821,(R Z7292 u64 64),Z2821,Z2821⟩,Z3679⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4216,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1426,Z5278,Z1426,Z1426⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6054 u24 24) u88 88),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z2998,(R (R Z7635 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨Z477,Z4612,Z477,Z477⟩,⟨(R u91 Z1617 91),(R Z5410 u112 112),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2511 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3204,(R Z7775 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z980 91),(R Z5108 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1880,(R Z5627 u112 112),Z1880,Z1880⟩,⟨Z2680,Z7023,Z2680,Z2680⟩,Z3510⟩,⟨⟨Z1190,(R (R Z5184 u78 78) u112 112),Z1190,Z1190⟩,⟨Z2041,Z5773,Z2041,Z2041⟩,⟨Z2840,(R (R Z7430 u24 24) u88 88),Z2840,Z2840⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4312,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1519,Z5294,Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z6316,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3067,(R (R Z7654 u24 24) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5542,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),Z6849,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3242,Z7805,Z3242,Z3242⟩⟩,⟨⟨Z1018,(R Z5125 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R Z5714 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2746,(R (R Z7190 u24 24) u88 88),Z2746,Z2746⟩,Z3583⟩,⟨⟨(R (R Z1305 u81 81) u93 93),(R Z5203 u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2066,Z5789,Z2066,Z2066⟩,⟨Z2878,(R Z7460 u64 64),Z2878,Z2878⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1311,Z5222,Z1311,Z1311⟩,⟨(R u72 Z2085 72),Z5798,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2889 u88 88),(R Z7482 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4396,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1524 22),Z5299,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2313 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4697 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,Z5547,Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z6865,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3258,(R Z7822 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5141 u78 78) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1950,(R (R Z5720 u93 93) u112 112),Z1950,Z1950⟩,⟨Z2762,(R Z7201 u64 64),Z2762,Z2762⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,Z5240,Z1327,Z1327⟩,⟨Z2180,(R Z5830 u112 112),Z2180,Z2180⟩,⟨Z2959,(R (R Z7570 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z332 72),(R Z4516 u93 93),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1542,Z5333,Z1542,Z1542⟩,⟨(R u45 Z2331 45),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3134 109),(R (R Z7680 u24 24) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z775 u75 75) u80 80),(R Z5064 u78 78),(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨(R u43 Z1792 43),(R Z5578 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2645,(R (R Z6959 u24 24) u88 88),Z2645,Z2645⟩,(R Z3313 u112 112)⟩,⟨⟨(R u22 Z1103 22),(R Z5157 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1981,(R (R Z5743 u93 93) u112 112),Z1981,Z1981⟩,⟨Z2794,(R Z7238 u92 92),Z2794,Z2794⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4163 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1356 u92 92),(R Z5267 u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2222 43),Z5861,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2987,Z7601,Z2987,Z2987⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4572 u112 112),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1587,Z5381,Z1587,Z1587⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6680,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3191,(R (R Z7740 u64 64) u92 92),Z3191,Z3191⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z5082 u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1860,Z5609,Z1860,Z1860⟩,⟨Z2669,(R Z6997 u92 92),Z2669,Z2669⟩,Z3454⟩,⟨⟨Z1165,(R (R Z5173 u78 78) u112 112),Z1165,Z1165⟩,⟨Z2006,Z5762,Z2006,Z2006⟩,⟨Z2829,Z7414,Z2829,Z2829⟩,Z3686⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4236 u112 112),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5283,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u43 Z2247 43),Z6094,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4632 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u16 Z1628 16),(R Z5516 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2518 113),Z6811,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3209,Z7783,Z3209,Z3209⟩⟩,⟨⟨Z992,(R Z5113 u78 78),Z992,Z992⟩,⟨Z1888,(R Z5644 u112 112),Z1888,Z1888⟩,⟨(R u113 Z2714 113),Z7104,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3533⟩,⟨⟨(R Z1196 u88 88),(R Z5189 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2048,Z5778,Z2048,Z2048⟩,⟨(R Z2861 u64 64),Z7435,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1315,Z5227,Z1315,Z1315⟩,⟨(R u72 Z2094 72),(R Z5808 u112 112),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u49 Z2902 49),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z247,Z4412,Z247,Z247⟩,⟨(R u22 Z1528 22),(R Z5303 u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2317 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3090,(R (R Z7665 u24 24) u88 88),Z3090,Z3090⟩⟩,⟨⟨(R u16 Z682 16),(R Z4708 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1770,(R Z5554 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z6883 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3263,(R Z7831 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z1042,(R (R Z5145 u78 78) u93 93),Z1042,Z1042⟩,⟨Z1959,(R Z5726 u93 93),Z1959,Z1959⟩,⟨Z2772,Z7219,Z2772,Z2772⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1338,Z5244,Z1338,Z1338⟩,⟨Z2200,Z5839,Z2200,Z2200⟩,⟨Z2965,(R (R Z7574 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z336 72),(R (R Z4536 u93 93) u112 112),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5343,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2335 45),(R (R Z6568 u64 64) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5068 u78 78) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u107 Z1819 107),Z5586,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2653,(R (R Z6971 u24 24) u88 88),Z2653,Z2653⟩,Z3325⟩,⟨⟨(R u22 Z1113 22),(R Z5161 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1986,(R Z5748 u93 93),Z1986,Z1986⟩,⟨Z2802,(R Z7255 u92 92),Z2802,Z2802⟩,Z3665⟩⟩,⟨⟨⟨Z151,(R Z4176 u78 78),Z151,Z151⟩,⟨(R u91 Z1399 91),Z5271,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u107 Z2228 107),(R Z5865 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2991,(R Z7611 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4584,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u91 Z1604 91),(R Z5392 u112 112),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R Z2456 u64 64),(R Z6708 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3197,(R Z7754 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R Z957 u27 27),(R Z5086 u78 78),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1864,Z5613,Z1864,Z1864⟩,⟨Z2673,Z7003,Z2673,Z2673⟩,Z3460⟩,⟨⟨(R Z1170 u24 24),(R Z5177 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2020,Z5766,Z2020,Z2020⟩,⟨Z2833,(R (R Z7423 u24 24) u88 88),Z2833,Z2833⟩,Z3712⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z4252,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1477,(R Z5287 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2271 107),Z6198,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4648,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1655,(R Z5535 u93 93),Z1655,Z1655⟩,⟨(R u49 Z2525 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),Z7788,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z999,(R Z5118 u78 78),Z999,Z999⟩,⟨(R u45 Z1898 45),Z5648,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2725 113),(R (R Z7114 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3553⟩,⟨⟨Z1254,Z5194,Z1254,Z1254⟩,⟨Z2052,(R Z5782 u112 112),Z2052,Z2052⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7451 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1319,Z5231,Z1319,Z1319⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5819,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4432,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1532,Z5307,Z1532,Z1532⟩,⟨(R u109 Z2323 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3101 u92 92),(R (R Z7669 u24 24) u88 88),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z696,Z4724,Z696,Z696⟩,⟨Z1775,Z5563,Z1775,Z1775⟩,⟨(R u113 Z2605 113),(R Z6916 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3295,(R Z7839 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z5149 u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1966,(R Z5734 u93 93),Z1966,Z1966⟩,⟨(R Z2782 u86 86),(R (R (R Z7228 u24 24) u88 88) u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3617⟩⟩,⟨⟨⟨Z87,(R Z4128 u78 78),Z87,Z87⟩,⟨Z1342,(R Z5259 u93 93),Z1342,Z1342⟩,⟨Z2204,(R Z5846 u112 112),Z2204,Z2204⟩,⟨Z2976,(R Z7578 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z344,Z4556,Z344,Z344⟩,⟨Z1572,(R Z5363 u93 93),Z1572,Z1572⟩,⟨(R u45 Z2339 45),Z6586,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),(R Z7688 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z5601 u93 93),Z1833,Z1833⟩,⟨Z2661,(R (R Z6975 u24 24) u88 88),Z2661,Z2661⟩,Z3352⟩,⟨⟨(R (R u22 Z1121 22) u24 24),(R Z5165 u78 78),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1990,Z5754,Z1990,Z1990⟩,⟨Z2818,Z7285,Z2818,Z2818⟩,Z3674⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4200,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R (R u91 (R Z1410 u75 75) 91) u92 92),Z5275,(R (R u91 (R Z1410 u75 75) 91) u92 92),(R (R u91 (R Z1410 u75 75) 91) u92 92)⟩,⟨(R u107 Z2235 107),Z5869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2995,Z7625,Z2995,Z2995⟩⟩,⟨⟨(R Z455 u75 75),Z4600,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1608,(R Z5403 u112 112),Z1608,Z1608⟩,⟨(R u113 Z2507 113),(R Z6783 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3201,(R (R Z7765 u64 64) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z971 91),(R Z5105 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1875,(R Z5620 u112 112),Z1875,Z1875⟩,⟨Z2677,Z7017,Z2677,Z2677⟩,Z3471⟩,⟨⟨Z1187,(R Z5181 u78 78),Z1187,Z1187⟩,⟨Z2034,Z5770,Z2034,Z2034⟩,⟨Z2837,(R (R Z7427 u24 24) u88 88),Z2837,Z2837⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4296 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1490,Z5291,Z1490,Z1490⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6304 u24 24) u88 88),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z4668,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5539 u93 93),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2549 113),(R Z6839 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3238,(R Z7795 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z1009,(R (R Z5122 u78 78) u112 112),Z1009,Z1009⟩,⟨(R u109 Z1918 109),(R Z5711 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2736,Z7139,Z2736,Z2736⟩,Z3570⟩,⟨⟨(R u91 Z1284 91),Z5199,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2060,Z5786,Z2060,Z2060⟩,⟨Z2871,Z7456,Z2871,Z2871⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,(R Z5236 u93 93),Z1323,Z1323⟩,⟨Z2175,Z5826,Z2175,Z2175⟩,⟨Z2949,Z7534,Z2949,Z2949⟩⟩,⟨⟨(R u72 Z328 72),Z4456,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u22 Z1536 22),Z5311,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2327 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R (R Z7675 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z764,(R Z5059 u78 78),Z764,Z764⟩,⟨Z1781,(R Z5572 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z6940,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3303,(R Z7848 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R Z5153 u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1972,(R Z5739 u93 93),Z1972,Z1972⟩,⟨(R Z2786 u86 86),(R (R Z7234 u24 24) u88 88),(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1352,(R (R Z5263 u93 93) u112 112),Z1352,Z1352⟩,⟨(R u43 Z2212 43),(R Z5856 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2983,Z7597,Z2983,Z2983⟩⟩,⟨⟨(R u72 Z383 72),Z4564,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1580,Z5373,Z1580,Z1580⟩,⟨(R (R Z2381 u78 78) u112 112),Z6638,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3184 u64 64),(R Z7729 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z924,(R Z5078 u78 78),Z924,Z924⟩,⟨Z1853,(R Z5605 u93 93),Z1853,Z1853⟩,⟨Z2665,(R (R Z6979 u24 24) u88 88),Z2665,Z2665⟩,Z3359⟩,⟨⟨Z1161,(R Z5169 u78 78),Z1161,Z1161⟩,⟨Z1994,Z5758,Z1994,Z1994⟩,⟨Z2822,(R (R Z7399 u24 24) u88 88),Z2822,Z2822⟩,Z3680⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4220,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1428,Z5279,Z1428,Z1428⟩,⟨Z2242,(R (R Z6056 u24 24) u88 88),Z2242,Z2242⟩,⟨Z2999,(R (R Z7638 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4616,Z478,Z478⟩,⟨Z1618,(R Z5411 u112 112),Z1618,Z1618⟩,⟨(R u113 Z2512 113),Z6797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3205,Z7776,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z982 91),(R Z5109 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1884,(R Z5633 u112 112),Z1884,Z1884⟩,⟨(R u49 Z2693 49),(R Z7026 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3512⟩,⟨⟨Z1191,(R (R Z5185 u78 78) u112 112),Z1191,Z1191⟩,⟨Z2043,(R Z5774 u112 112),Z2043,Z2043⟩,⟨Z2841,(R (R Z7431 u24 24) u88 88),Z2841,Z2841⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4380 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1520,Z5295,Z1520,Z1520⟩,⟨(R u45 Z2309 45),Z6342,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),(R (R Z7655 u24 24) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4684,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5543,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3246,Z7810,Z3246,Z3246⟩⟩,⟨⟨Z1019,(R Z5126 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R Z5715 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,Z7191,Z2748,Z2748⟩,Z3585⟩,⟨⟨Z1307,Z5204,Z1307,Z1307⟩,⟨Z2076,Z5790,Z2076,Z2076⟩,⟨Z2880,Z7472,Z2880,Z2880⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1312,(R Z5224 u93 93),Z1312,Z1312⟩,⟨Z2087,(R Z5802 u112 112),Z2087,Z2087⟩,⟨(R Z2890 u88 88),(R Z7485 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4400,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1525,Z5300,Z1525,Z1525⟩,⟨(R u109 Z2314 109),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3079,(R (R Z7662 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u109 Z659 109),(R Z4699 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1745,Z5548,Z1745,Z1745⟩,⟨(R u113 Z2558 113),Z6869,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3260,(R Z7826 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5142 u78 78) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1953,(R Z5721 u93 93),Z1953,Z1953⟩,⟨Z2763,(R (R Z7215 u24 24) u88 88),Z2763,Z2763⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,Z5241,Z1330,Z1330⟩,⟨Z2195,(R Z5831 u112 112),Z2195,Z2195⟩,⟨Z2960,(R (R Z7571 u24 24) u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u72 Z333 72),(R Z4520 u93 93),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1558,(R Z5335 u112 112),Z1558,Z1558⟩,⟨(R u45 Z2332 45),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z776 u75 75),(R Z5065 u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u43 Z1801 43),(R Z5579 u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2646,Z6962,Z2646,Z2646⟩,(R Z3314 u112 112)⟩,⟨⟨(R u22 Z1104 22),(R Z5158 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1982,(R (R Z5744 u93 93) u112 112),Z1982,Z1982⟩,⟨Z2795,Z7239,Z2795,Z2795⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4164 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1358,Z5268,Z1358,Z1358⟩,⟨(R u43 Z2224 43),Z5862,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2988,Z7603,Z2988,Z2988⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4576,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1588,Z5382,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3193,(R Z7743 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5083 u78 78) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1861,Z5610,Z1861,Z1861⟩,⟨Z2670,(R (R Z7000 u64 64) u92 92),Z2670,Z2670⟩,Z3455⟩,⟨⟨Z1166,(R Z5174 u78 78),Z1166,Z1166⟩,⟨Z2012,(R Z5763 u112 112),Z2012,Z2012⟩,⟨Z2830,Z7417,Z2830,Z2830⟩,Z3707⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4240,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1471,Z5284,Z1471,Z1471⟩,⟨(R u43 Z2248 43),(R (R Z6124 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z500 76),Z4636,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u16 Z1631 16),(R Z5532 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R (R Z6819 u24 24) u88 88) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3210,Z7784,Z3210,Z3210⟩⟩,⟨⟨Z993,(R Z5114 u78 78),Z993,Z993⟩,⟨Z1889,(R Z5645 u112 112),Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R (R (R Z7108 u24 24) u88 88) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3536⟩,⟨⟨(R Z1197 u88 88),(R Z5190 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2049,(R Z5779 u112 112),Z2049,Z2049⟩,⟨(R (R Z2862 u24 24) u64 64),Z7442,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1316,Z5228,Z1316,Z1316⟩,⟨(R Z2096 u112 112),(R Z5809 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u113 Z2921 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4416,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1529,(R Z5304 u112 112),Z1529,Z1529⟩,⟨(R u109 Z2320 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3095,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u16 Z683 16),Z4712,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1771,Z5556,Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3291,(R Z7832 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z5146 u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1962,(R (R Z5727 u93 93) u112 112),Z1962,Z1962⟩,⟨Z2774,Z7223,Z2774,Z2774⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1339,Z5245,Z1339,Z1339⟩,⟨Z2201,Z5842,Z2201,Z2201⟩,⟨Z2968,(R (R Z7575 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨Z340,(R Z4544 u93 93),Z340,Z340⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5347 u112 112),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2336 45),Z6574,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3153 u93 93),(R (R Z7685 u24 24) u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u16 Z793 16),(R Z5069 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u107 Z1827 107),(R Z5598 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2654,(R (R (R Z6972 u24 24) u88 88) u92 92),Z2654,Z2654⟩,Z3328⟩,⟨⟨(R u22 Z1114 22),(R Z5162 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1987,(R Z5750 u93 93),Z1987,Z1987⟩,⟨Z2807,(R (R Z7256 u64 64) u92 92),Z2807,Z2807⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4180 u78 78),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u91 Z1404 91),(R Z5272 u112 112),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2229 107),(R Z5866 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2992,Z7618,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),Z4588,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1605 91),(R Z5398 u112 112),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u49 Z2490 49),(R Z6712 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3198,(R Z7755 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z959,(R Z5087 u78 78),Z959,Z959⟩,⟨Z1866,Z5614,Z1866,Z1866⟩,⟨Z2674,Z7004,Z2674,Z2674⟩,Z3462⟩,⟨⟨(R Z1172 u24 24),(R (R Z5178 u78 78) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2021,Z5767,Z2021,Z2021⟩,⟨Z2834,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2834,Z2834⟩,Z3713⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4280,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1487,Z5288,Z1487,Z1487⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6218,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z606 76),Z4652,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5536 u93 93),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R Z7790 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1003,(R Z5119 u78 78),Z1003,Z1003⟩,⟨(R u45 Z1904 45),(R Z5708 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2726 113),(R Z7131 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3561⟩,⟨⟨Z1260,Z5195,Z1260,Z1260⟩,⟨Z2054,Z5783,Z2054,Z2054⟩,⟨Z2867,(R (R Z7452 u64 64) u92 92),Z2867,Z2867⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1320,Z5232,Z1320,Z1320⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5823 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7522 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4444,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1533 22),Z5308,(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u109 Z2324 109),(R (R Z6477 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z7672 u24 24) u64 64) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z724,Z4728,Z724,Z724⟩,⟨Z1778,Z5566,Z1778,Z1778⟩,⟨(R u113 Z2612 113),Z6933,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3297,(R Z7841 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z5150 u78 78),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1967,(R Z5736 u93 93),Z1967,Z1967⟩,⟨(R Z2783 u86 86),(R (R Z7229 u24 24) u88 88),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4136 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,(R Z5260 u93 93),Z1343,Z1343⟩,⟨Z2205,(R Z5853 u112 112),Z2205,Z2205⟩,⟨Z2978,Z7586,Z2978,Z2978⟩⟩,⟨⟨Z346,Z4560,Z346,Z346⟩,⟨Z1574,(R Z5364 u93 93),Z1574,Z1574⟩,⟨(R u109 Z2360 109),Z6594,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3180 u64 64),(R Z7695 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z883,(R Z5074 u78 78),Z883,Z883⟩,⟨Z1837,(R Z5602 u93 93),Z1837,Z1837⟩,⟨Z2662,(R (R Z6976 u24 24) u88 88),Z2662,Z2662⟩,Z3353⟩,⟨⟨Z1148,(R Z5166 u78 78),Z1148,Z1148⟩,⟨Z1991,Z5755,Z1991,Z1991⟩,⟨Z2819,(R Z7286 u64 64),Z2819,Z2819⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4204,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u92 92),Z5276,(R (R u91 (R Z1411 u75 75) 91) u92 92),(R (R u91 (R Z1411 u75 75) 91) u92 92)⟩,⟨(R u107 Z2236 107),(R (R Z5984 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2996,(R Z7629 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z459,(R Z4604 u112 112),Z459,Z459⟩,⟨(R u91 Z1615 91),(R Z5408 u112 112),(R u91 Z1615 91),(R u91 Z1615 91)⟩,⟨(R u113 Z2508 113),Z6784,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3202,(R (R Z7768 u64 64) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z972,(R Z5106 u78 78),Z972,Z972⟩,⟨Z1877,Z5621,Z1877,Z1877⟩,⟨Z2678,Z7018,Z2678,Z2678⟩,Z3498⟩,⟨⟨Z1188,(R Z5182 u78 78),Z1188,Z1188⟩,⟨Z2035,Z5771,Z2035,Z2035⟩,⟨Z2838,(R (R Z7428 u24 24) u88 88),Z2838,Z2838⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4304,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1491,Z5292,Z1491,Z1491⟩,⟨(R u45 Z2299 45),Z6306,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7652 u24 24) u88 88),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z4672,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨Z1678,(R Z5540 u93 93),Z1678,Z1678⟩,⟨(R u113 Z2550 113),(R Z6843 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3239,(R Z7796 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R Z1014 u24 24),(R Z5123 u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u109 Z1924 109),(R (R Z5712 u93 93) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2737,Z7165,Z2737,Z2737⟩,Z3581⟩,⟨⟨Z1290,Z5200,Z1290,Z1290⟩,⟨Z2061,Z5787,Z2061,Z2061⟩,⟨Z2874,Z7457,Z2874,Z2874⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1324,Z5237,Z1324,Z1324⟩,⟨Z2176,Z5827,Z2176,Z2176⟩,⟨Z2952,(R (R Z7567 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z329 72),Z4460,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u22 Z1537 22),Z5312,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2328 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z772 u75 75) u80 80),(R Z5060 u78 78),(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨Z1782,Z5573,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z6942,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3305,(R Z7851 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u22 Z1100 22),(R Z5154 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1975,(R Z5740 u93 93),Z1975,Z1975⟩,⟨Z2787,(R (R Z7235 u24 24) u88 88),Z2787,Z2787⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4156 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R Z5264 u93 93),Z1353,Z1353⟩,⟨(R u43 Z2213 43),Z5857,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2984,Z7598,Z2984,Z2984⟩⟩,⟨⟨(R u72 Z386 72),Z4568,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1581,(R Z5377 u112 112),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6646,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3186,(R Z7733 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z925,(R Z5079 u78 78),Z925,Z925⟩,⟨Z1856,(R Z5606 u93 93),Z1856,Z1856⟩,⟨Z2666,(R (R Z6980 u24 24) u88 88),Z2666,Z2666⟩,Z3375⟩,⟨⟨Z1162,(R Z5170 u78 78),Z1162,Z1162⟩,⟨Z1995,Z5759,Z1995,Z1995⟩,⟨Z2823,Z7402,Z2823,Z2823⟩,Z3682⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4224,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1431,(R Z5280 u112 112),Z1431,Z1431⟩,⟨(R u43 Z2243 43),Z6066,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3002 43),(R (R Z7639 u24 24) u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u76 Z488 76),Z4620,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1622 u93 93),Z5414,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3206,Z7777,Z3206,Z3206⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z5110 u78 78) u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1885,(R Z5638 u112 112),Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R Z7030 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3527⟩,⟨⟨Z1192,(R (R Z5186 u78 78) u112 112),Z1192,Z1192⟩,⟨Z2044,Z5775,Z2044,Z2044⟩,⟨Z2843,(R (R Z7432 u24 24) u88 88),Z2843,Z2843⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4384,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1521 22),Z5296,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2310 45),(R Z6348 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),(R (R Z7656 u24 24) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4688,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5544,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z6851,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3250,(R Z7816 u64 64),Z3250,Z3250⟩⟩,⟨⟨Z1025,(R (R Z5138 u78 78) u93 93),Z1025,Z1025⟩,⟨(R u109 Z1936 109),(R Z5716 u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u22 Z2749 22),(R Z7192 u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3589⟩,⟨⟨Z1308,Z5205,Z1308,Z1308⟩,⟨Z2078,(R Z5791 u112 112),Z2078,Z2078⟩,⟨Z2883,Z7474,Z2883,Z2883⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38249 ok38249)
