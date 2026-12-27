import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178765) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 113259361976336) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1062950678135930916) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368171745412) (lf 3490121) (lf 92368171745412) (lf 92368171745412)) (node (lf 4228259855) (lf 116561118134336) (lf 4228259855) (lf 4228259855)) (node (lf 44535523155985) (lf 114358336749576) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590605) (lf 104465013653546) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 3506553) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 8265069181109560524844) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 1044913185855242254) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1062977067757174888) (lf 2007157) (lf 2007157))) (node (node (lf 12819112091) (lf 16913031292) (lf 12819112091) (lf 12819112091)) (node (lf 138551351550132) (lf 14161182740) (lf 138551351550132) (lf 138551351550132)) (node (lf 12986944728738600517712) (lf 855775199403425830) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1121531563521802424))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 98967321215016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 828743704423596040) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 134151425392676) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3490133) (lf 11476885643) (lf 11476885643)) (node (lf 3288702993) (lf 123158993305676) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192721) (lf 738667307924226060) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735143) (lf 127555697705008) (lf 8523735143) (lf 8523735143))) (node (node (lf 720655664502898824) (lf 3506559) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9002857884217955877012) (lf 9150512907644345892928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794713) (lf 801728704534691860) (lf 794713) (lf 794713)) (node (lf 134706483601589) (lf 15973449838) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123158188531856) (lf 878301994975412276) (lf 123158188531856) (lf 123158188531856)) (node (lf 17114341567) (lf 1098994318561935396) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 129753110380592) (lf 1925349) (lf 1925349)) (lf 68727732084845))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 747672308155727880) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 855787294433984550) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (node (lf 62125695639569) (lf 131956428636256) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898670224) (lf 1044936278015803404) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946281) (lf 13959299120) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 13087604776) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 9150593983432754987092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 1098959680723877908) (lf 1007691) (lf 1007691)) (node (lf 9298276040562678857908) (lf 127557308317776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125905692598437) (lf 112163272884296) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305118368) (lf 14161428530) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 1071964474192019524) (lf 7315726437) (lf 7315726437)) (lf 1139548161054572732))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 136351522422836) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 1071931485487235080) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 828760199379959850) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956875) (lf 3375473) (lf 9731956875) (lf 9731956875)) (node (lf 1089971177395601554) (lf 918826688061177896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117540287063797563540) (lf 81373390077966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 8707718984583891894322) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237127) (lf 13691805772) (lf 1237127) (lf 1237127)) (node (lf 864792845495992488) (lf 950340894765252622) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 107762072190996) (lf 6510321749) (lf 6510321749)) (lf 16577781943)) (node (node (lf 127005875314855) (lf 1080987068958376032) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284410613892) (lf 1728700) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676901) (lf 8707628904894762926116) (lf 15906676901) (lf 15906676901)) (lf 1148555360443678910)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 136349106503696) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527523827993837576) (lf 6051171642093026263048) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454243913) (lf 882808892064038948) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 2886000655) (lf 138551351017536) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192783) (lf 846754804666581004) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 127554758180906) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389090457605750792) (lf 3375485) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702859493557) (lf 9372062976718496792620) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728663) (lf 97866064740366) (lf 1728663) (lf 1728663)) (node (lf 68727597867061) (lf 15973417070) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12819062935) (lf 819747502097350696) (lf 12819062935) (lf 12819062935)) (node (lf 4362592311) (lf 116011631378500) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 101166479573034) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2056315))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 7181017131) (lf 112161460944936) (lf 7181017131) (lf 7181017131)) (node (lf 59928551661581) (lf 765699906710355976) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461608) (lf 846770199574429734) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217674763) (lf 3424599) (lf 42334217674763) (lf 42334217674763)) (node (lf 7583703081) (lf 139651667968076) (lf 7583703081) (lf 7583703081)) (node (lf 114912858316945) (lf 90169349013516) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735783) (lf 104466221613104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936836693155233928) (lf 878294295977984016) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424633258023) (lf 9150539929242110165056) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272277) (lf 6272631656766815633428) (lf 15101272277) (lf 15101272277)) (node (lf 136905641205973) (lf 8781587032269226901566) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 175926223028272) (lf 950363986120392742) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 101167016443954) (lf 1925351) (lf 1925351)) (lf 1711436586065690716))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 131952938975276) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 8560036922513145774088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 8781587019075087368230) (lf 16846250155) (lf 16846250155))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 136355548954736) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 936852085981970444) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 15972810800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283269) (lf 13087703092) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 950349690455752712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 97866467393556) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 129757942218856) (lf 8523800691) (lf 8523800691))) (node (node (lf 125906229502117) (lf 136352529055816) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 127557510299752) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 15839002732) (lf 7852630117) (lf 7852630117)) (lf 2089087))) (node (node (node (lf 2751537159) (lf 3522881) (lf 2751537159) (lf 2751537159)) (node (lf 1062952877763674276) (lf 12214403126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405666967695) (lf 882806691161735176) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091627) (lf 882806693443436586) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 8855392010868080934952) (lf 64324987412501) (lf 64324987412501)) (node (lf 778329) (lf 1071944681774759950) (lf 778329) (lf 778329)) (node (lf 132507124990184) (lf 129754990051436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153933104447496) (lf 14228676692) (lf 153933104447496) (lf 153933104447496)) (node (lf 1116998273120764072) (lf 116011094360078) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369941) (lf 127553281785876) (lf 8389369941) (lf 8389369941)) (lf 1693419988264583272)) (node (node (lf 8486322021408760414342) (lf 1135039060579942512) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 14161526846) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 103365099257892) (lf 7449944167) (lf 7449944167)) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 7600833256674315042832) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 828740405888663560) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 1098981674178215972) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033287691) (lf 3457359) (lf 5033287691) (lf 5033287691)) (node (lf 7449436175) (lf 14227767368) (lf 7449436175) (lf 7449436175)) (node (lf 62127843418185) (lf 7231790286609372577804) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 101167015542832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059469) (lf 3473789) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996881045) (lf 9371900851529957670964) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004269683425430) (lf 936852086116188174) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 68727329169461) (lf 1044939579771912254) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 104464343318678) (lf 1008898686447255592) (lf 104464343318678) (lf 104464343318678)) (node (lf 69823350956087) (lf 116010826104868) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709823844512) (lf 1044928582776586282) (lf 123709823844512) (lf 123709823844512)) (lf 1007723))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 128654404575394) (lf 131952670539816) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306155323595) (lf 6125057697579801018376) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 103365233475622) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605737) (lf 136353267253326) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353741) (lf 846770197829599244) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 129754989428784) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 9298239982621621616704) (lf 105015777091763) (lf 105015777091763)) (node (lf 778333) (lf 91269397528596) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 134153170223166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 175926223028272) (lf 14161330214) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 130854233047150) (lf 1990891) (lf 1990891)) (lf 139105067245757))) (node (node (node (lf 4764803079) (lf 3408183) (lf 4764803079) (lf 4764803079)) (node (lf 11068532859376786292748) (lf 100067638165556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854107422429315212) (lf 7674611221371986198536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 134151559610406) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92487031301390908245950482) (lf 139654620758136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 107761535320076) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1062950679075455026) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087049461892) (lf 13087719478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 950363984107126792) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 1071957876316946452) (lf 1728715) (lf 1728715)) (node (lf 16712130803) (lf 134156257230956) (lf 16712130803) (lf 16712130803))) (node (node (lf 8412490009117514285188) (lf 1117004870861127756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1728696) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 828753601907441700) (lf 7852564517) (lf 7852564517)) (lf 14093884494345342271550))) (node (node (node (lf 4899086345) (lf 3227973) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763625100) (lf 123157516910646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 936862535504150670) (lf 855787292420718600) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127639725) (lf 855787294702420010) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 3309941) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 9150395803058917769260) (lf 103916265447603) (lf 103916265447603)) (node (lf 974931) (lf 90169483231246) (lf 974931) (lf 974931)) (node (lf 132506990739664) (lf 1062953978012991550) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 153937533648904) (lf 15033983072) (lf 153937533648904) (lf 153937533648904)) (node (lf 1414197357364789290) (lf 14161133582) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 16980386013) (lf 90170691289124) (lf 16980386013) (lf 16980386013)) (lf 1693419988130267224)) (node (node (lf 22542605918217) (lf 1144052856904466556) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 14161576004) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 11006246948) (lf 16040927463) (lf 16040927463)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 9298023783451228373008) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 7674485120582419595272) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 114360215797796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3375445) (lf 11476770955) (lf 11476770955)) (node (lf 11142328842870677880846) (lf 16912449608) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 62127843418129) (lf 87970325856268) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574799) (lf 11945787440) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417976457) (lf 3383707) (lf 88520417976457) (lf 88520417976457)) (node (lf 6936804533563976614036) (lf 1116998268757803072) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901717) (lf 129751902421006) (lf 8120901717) (lf 8120901717)) (node (lf 136905641320661) (lf 13154877508) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12953329809) (lf 1080958479508570156) (lf 12953329809) (lf 12953329809)) (node (lf 1040447) (lf 950373881590972452) (lf 1040447) (lf 1040447)) (node (lf 876645) (lf 11409817642) (lf 876645) (lf 876645)) (lf 17114816755))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 846766899026231304) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261412394) (lf 828760199111524390) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887797121270329483268) (lf 3408225) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446957) (lf 131955623329876) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670284) (lf 103363488645132) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144046262788374734) (lf 12751192112) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 954876376337989704) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 93468420816916) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 127556503011396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88255274414891845003001860) (lf 107215269199936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691389089) (lf 101167015813170) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990819) (lf 1540256) (lf 1990819) (lf 1990819)) (lf 139104664395965))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059277) (lf 113261777895476) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556239) (lf 103363220209672) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930605) (lf 855777391849898026) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 3244397) (lf 5301739535) (lf 5301739535)) (node (lf 819754100241744018) (lf 8264961092519480180776) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 102762974708232082422267924) (lf 130851279847436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510795824) (lf 1071960077353467954) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 450583) (lf 13087801408) (lf 450583) (lf 450583)) (node (lf 106115288703145) (lf 1071972718918615048) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 1098981673104474132) (lf 1663131) (lf 1663131)) (lf 17114783987)) (node (node (lf 3691323431) (lf 1080980471888609364) (lf 3691323431) (lf 3691323431)) (node (lf 97926681115943859833552900) (lf 129756533588076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 765702099828031524) (lf 15638241477) (lf 15638241477)) (lf 140204511772910))) (node (node (node (lf 92918464454789) (lf 3375433) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449485355) (lf 139650191573046) (lf 7449485355) (lf 7449485355)) (node (lf 1712209) (lf 8781505937789120135176) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 1062952877561839658) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 3408249) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996995749) (lf 1008900880974020652) (lf 103915996995749) (lf 103915996995749)) (node (lf 974871) (lf 93468018163726) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 13154844740) (lf 16443662515) (lf 16443662515))) (node (node (lf 221195) (lf 16107724912) (lf 221195) (lf 221195)) (node (lf 139101174472885) (lf 950367283447365652) (lf 139101174472885) (lf 139101174472885)) (node (lf 794719) (lf 1098968479770247204) (lf 794719) (lf 794719)) (lf 136905641107641)) (node (node (lf 57727112241161) (lf 100065222246416) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 15570985064) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 8707664933691781955620) (lf 16577847527) (lf 16577847527)) (lf 3211529))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940888539839889416) (lf 116557896908816) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729796874249) (lf 846753704886501384) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1098979475154960420) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92368641532038) (lf 3539273) (lf 92368641532038) (lf 92368641532038)) (node (lf 7449600049) (lf 123158187999296) (lf 7449600049) (lf 7449600049)) (node (lf 53331750412361) (lf 127552476479496) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 107763548586026) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398541) (lf 3539321) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 9150512896649229615148) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777815) (lf 9529851918) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 15570763880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805764239) (lf 17046986878) (lf 10805764239) (lf 10805764239)) (node (lf 138551351550124) (lf 116009618112550) (lf 138551351550124) (lf 138551351550124)) (node (lf 12986944728738600517712) (lf 1071947981517602854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9187586568371679461560))) (node (node (node (lf 872488965) (lf 3522841) (lf 872488965) (lf 872488965)) (node (lf 1044936279962452104) (lf 100066832859176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 7674512142180183867400) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803241) (lf 765703199339659302) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 3539285) (lf 13624500363) (lf 13624500363)) (node (lf 7583703085) (lf 131955086458956) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 828752500785184780) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 129754720993328) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674566190327676371080) (lf 3539327) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9002857885867424645268) (lf 9298086860234290741312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901705) (lf 882793497827508244) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028069) (lf 16376103028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 14161313828) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 130852622024752) (lf 1990885) (lf 1990885)) (lf 14020088513050675347548))) (node (node (node (lf 13221601413) (lf 3162419) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 113261241024556) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 828753600028393480) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 12617826342) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446929) (lf 136354475212896) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898653840) (lf 1062950676525318156) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856946257) (lf 1071984262045827120) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704687637) (lf 11544059948) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 950336496316022792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 9932505108) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 129756331606096) (lf 2023543) (lf 2023543))) (node (node (lf 99517145063557) (lf 116561319460936) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304800) (lf 14161510584) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852597349) (lf 13154648132) (lf 7852597349) (lf 7852597349)) (lf 1139548160517701820))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 138550545711156) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 9127198728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630434348) (lf 7010564482205951082538) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 113809185431691) (lf 3408241) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 927833887450136616) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 747685508603494414) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 104465550524466) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1499287) (lf 13825761358) (lf 1499287) (lf 1499287)) (node (lf 9150449853405433594024) (lf 950349690858405902) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 6510321741) (lf 9002947938064399990804) (lf 6510321741) (lf 6510321741)) (lf 2039929)) (node (node (lf 819747502366670982) (lf 1117015865977405536) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1026932878448541828) (lf 1540191) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 93469494558756) (lf 16443547845) (lf 16443547845)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 138548129792016) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 6272532570977943535624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 936852087592583204) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 7449436199) (lf 139650862661696) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412305) (lf 78074720927756) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 129753781469226) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389090457605734408) (lf 3391869) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 936849887092932622) (lf 2023623) (lf 2023623)) (node (lf 66528306045013) (lf 16376070260) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12819062927) (lf 878301994170105896) (lf 12819062927) (lf 12819062927)) (node (lf 532543) (lf 130856044986478) (lf 532543) (lf 532543)) (node (lf 123709622460577) (lf 103365502828586) (lf 123709622460577) (lf 123709622460577)) (lf 8523849851))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 352267) (lf 113260972589096) (lf 352267) (lf 352267)) (node (lf 100344827939109294114947140) (lf 103364831543304) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425576) (lf 93469628776486) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42334217707533) (lf 3473751) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362477585) (lf 116562057658446) (lf 4362477585) (lf 4362477585)) (node (lf 132506252353743) (lf 91268860657676) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 107764756545584) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 936836693155217544) (lf 774708755769425936) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437512784544503578646) (lf 9298113881832055013440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 828752501322055700) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205941) (lf 114361960628286) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351843) (lf 1116991674574110772) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 950367284655325222) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 103366039699506) (lf 1990887) (lf 1990887)) (lf 14020088513050675347548))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 136350985551916) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 765686706665242632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 114360350015526) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7717953587) (lf 138554572243056) (lf 7717953587) (lf 7717953587)) (node (lf 1990867) (lf 1062952875548573708) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 16375513136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 98966046916740) (lf 12214255651) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 116007603929096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 103366442254356) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 130857453863016) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229436549) (lf 138551552344136) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 129756533555308) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 15973220462) (lf 7315693637) (lf 7315693637)) (lf 14093884496544902529118))) (node (node (node (lf 1140924421) (lf 3547567) (lf 1140924421) (lf 1140924421)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532717199) (lf 936849886690279432) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873101) (lf 1062950678538584106) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706443) (lf 3506545) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 8855446054063609479208) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 10738581518) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 134153036562548) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261056275651919880) (lf 15033172003) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228276267) (lf 950363984509779982) (lf 4228276267) (lf 4228276267)) (node (lf 8389369933) (lf 129752305074196) (lf 8389369933) (lf 8389369933)) (lf 1693419988264583256)) (node (node (lf 1035927981061849222) (lf 1144046259834699888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 950373883738456132) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 855774093315014692) (lf 7047274535) (lf 7047274535)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 8855211853688846254096) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181295691) (lf 846754804398145544) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205487820840) (lf 12617809956) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033517067) (lf 3490127) (lf 5033517067) (lf 5033517067)) (node (lf 7449403407) (lf 15033172040) (lf 7449403407) (lf 7449403407)) (node (lf 44535388905489) (lf 81373255860236) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 855781789896425520) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520417992841) (lf 3506557) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702859460773) (lf 9371810780636921724982) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 12617629710) (lf 1777753) (lf 1777753)) (node (lf 112434528969722038816768052) (lf 1062953978281427006) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 104464343318670) (lf 1008913530189774888) (lf 104464343318670) (lf 104464343318670)) (node (lf 8523358271) (lf 116011094540324) (lf 8523358271) (lf 8523358271)) (node (lf 123709823778976) (lf 1062942981286101034) (lf 123709823778976) (lf 123709823778976)) (lf 17114833147))) (node (node (node (lf 4630683653) (lf 3424553) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 136350717116456) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082829) (lf 6272631650169745866760) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 855775192826642470) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 138552290541646) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 8707628891700623392780) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017742) (lf 1540144) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 107212047974416) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 9372026958916594040896) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 765693303735009300) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 8560226106682844512324) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 21475369008) (lf 14161362986) (lf 21475369008) (lf 21475369008)) (node (lf 1925315) (lf 1507488) (lf 1925315) (lf 1925315)) (lf 139105067180221))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059301) (lf 105565196386356) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 8781415865796572561416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722712109) (lf 801734195516145706) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 100617462112403) (lf 139654889193596) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 114358605185036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 1098979476094484530) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087049461892) (lf 12885426211) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719529) (lf 950367282642059272) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 1098979474081218580) (lf 2056403) (lf 2056403)) (lf 17114800375)) (node (node (lf 8412526037914533249156) (lf 1144026468625399884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 116011228954686) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 846768000416923684) (lf 6778560549) (lf 6778560549)) (lf 115457101795695841518534718))) (node (node (node (lf 4899282953) (lf 3260741) (lf 4899282953) (lf 4899282953)) (node (lf 3288686631) (lf 131953610063926) (lf 3288686631) (lf 3288686631)) (node (lf 1071971074416656526) (lf 936852085713534984) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 130307900154029) (lf 882808892466692138) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 3342709) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 9371756731943835041836) (lf 101716973740197) (lf 101716973740197)) (node (lf 778263) (lf 91268994875406) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 1071961177267748926) (lf 7852679219) (lf 7852679219))) (node (node (lf 153937533632520) (lf 16107044899) (lf 153937533632520) (lf 153937533632520)) (node (lf 1414197357364789274) (lf 950349691261059092) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 14832804045) (lf 101166076919844) (lf 14832804045) (lf 14832804045)) (lf 136905775554793)) (node (node (lf 57727112241189) (lf 92368640737296) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035941177349128326) (lf 1071984268823871592) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 828760198977306660) (lf 16577798375) (lf 16577798375)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3408153) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 9371810759746200797200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772278987) (lf 9002650693891923230728) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915945) (lf 127554355527716) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567661961230) (lf 17046683720) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 62128917192777) (lf 1062937482385784844) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 12617973808) (lf 8523751535) (lf 8523751535))) (node (node (lf 114908697043081) (lf 3408255) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759972) (lf 1135012667535720512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729173) (lf 747685509006147604) (lf 729173) (lf 729173)) (node (lf 136905641320629) (lf 13960183888) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15100813457) (lf 1116999921515298860) (lf 15100813457) (lf 15100813457)) (node (lf 8523341879) (lf 1044951123033391140) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 12349341744) (lf 876647) (lf 876647)) (lf 17114816747))) (node (node (node (lf 11074084997) (lf 3457327) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8560027915313891016712) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 7010564480006927826982) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 3440993) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 136353669906516) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322190992) (lf 9395634188) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1144046262788341966) (lf 936856480001851440) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1008922871206674504) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 101165002260500) (lf 680011) (lf 680011)) (node (lf 9298276040563618382004) (lf 129755526299716) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557171361) (lf 116011094655026) (lf 106115557171361) (lf 106115557171361)) (node (lf 1597603) (lf 1071961175657136190) (lf 1597603) (lf 1597603)) (lf 139104127525053))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 116560312827956) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 855758700152225800) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 1044928579018031146) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5301723147) (lf 3309933) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177462849698) (lf 9371765736944066543656) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 134704738771093) (lf 134149814779916) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488242360368) (lf 1098981675117740082) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3691175943) (lf 1335368) (lf 3691175943) (lf 3691175943)) (node (lf 136902151184565) (lf 1098994316682887176) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056347) (lf 12617678868) (lf 2056347) (lf 2056347)) (lf 16577880247)) (node (node (lf 3691307015) (lf 1117009268907638868) (lf 3691307015) (lf 3691307015)) (node (lf 125908377247941) (lf 130856045215854) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 6567806592340562624548) (lf 15638241445) (lf 15638241445)) (lf 140204511772862))) (node (node (node (lf 756683911430455428) (lf 3408201) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228259879) (lf 12885491776) (lf 4228259879) (lf 4228259879)) (node (lf 44535523156041) (lf 104462731952136) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 1071960076816597034) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898505) (lf 3424633) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996995733) (lf 7600977387255553949740) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038938879508502) (lf 101164599607310) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 1044949475108126800) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 16644333688) (lf 1269907) (lf 1269907)) (node (lf 139101174472877) (lf 1044951121959649300) (lf 139101174472877) (lf 139101174472877)) (node (lf 778319) (lf 11007164452) (lf 778319) (lf 778319)) (lf 136904835801273)) (node (node (lf 26940786647049) (lf 105562780467216) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 1099008065611399276) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 97867541135396) (lf 16040911047) (lf 16040911047)) (lf 3227913))))) (node (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929608) (lf 123154966773776) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485877828) (lf 76974940848136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 12349374500) (lf 1908841) (lf 1908841))) (node (node (lf 92368641532036) (lf 3375437) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449485327) (lf 131954281152576) (lf 7449485327) (lf 7449485327)) (node (lf 62127843434569) (lf 129751499767816) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307497500845) (lf 8781587021274110623786) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916265447589) (lf 8265096202707324796972) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728711) (lf 828760197500911630) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 1099008063799459948) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12819112087) (lf 17047249022) (lf 12819112087) (lf 12819112087)) (node (lf 138551150149804) (lf 14161281072) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457348696) (lf 11141382182) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1121531562716496056))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8559955857719852957704) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 6567806593440074252326) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477609) (lf 136353133035596) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573325) (lf 846766899294666764) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 134152767569968) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936828446616682632) (lf 10939924496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 9371873836529263165504) (lf 1499191) (lf 1499191)) (node (lf 729161) (lf 1098966279941685268) (lf 729161) (lf 729161)) (node (lf 139104933028053) (lf 7674728344649111994430) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 319523) (lf 878307492533633076) (lf 319523) (lf 319523)) (node (lf 139650863194294) (lf 116010826121254) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876163) (lf 134151156957232) (lf 1876163) (lf 1876163)) (lf 1711436586065756268))) (node (node (node (lf 11074183301) (lf 3309875) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 116559775957036) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 7010510420318724866056) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 104464745218086) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3162467) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645356941328) (lf 138553498501216) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 696403) (lf 12349177868) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 15570108464) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981059645083369476) (lf 13087637548) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 950337595827666952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 828760197903564820) (lf 1007643) (lf 1007643)) (node (lf 8523817079) (lf 130855843250256) (lf 8523817079) (lf 8523817079))) (node (node (lf 125906229469349) (lf 123158389325896) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624272032) (lf 116011228921918) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047258181) (lf 13959954512) (lf 7047258181) (lf 7047258181)) (lf 9335178535360133824700))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 139650057355316) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967755) (lf 97865662087176) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824868412175078228012) (lf 8707664936990316838954) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9731956871) (lf 3441009) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 1008898681950765096) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 765699907113009166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 129754318340146) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780468) (lf 950350790370050062) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389402717) (lf 114359142055956) (lf 8389402717) (lf 8389402717)) (lf 66528440393833)) (node (node (lf 1035927981128999074) (lf 1135030264486920288) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1026937276495052932) (lf 1071972722542493758) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 801730896981262372) (lf 16443547813) (lf 16443547813)) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 139647641436176) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 639585917098639368) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 1044938478649671716) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812062219) (lf 3408207) (lf 1812062219) (lf 1812062219)) (node (lf 4228210703) (lf 13690830920) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434513) (lf 666609713886167052) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855504637150434525356) (lf 130853293113386) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 9150449850652492824628) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 1071957875914293262) (lf 1630359) (lf 1630359)) (node (lf 66528305913909) (lf 882809993186279486) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12819030159) (lf 107213658587176) (lf 12819030159) (lf 12819030159)) (node (lf 8523358271) (lf 950350791846445092) (lf 8523358271) (lf 8523358271)) (node (lf 123709823844560) (lf 855777398426681386) (lf 123709823844560) (lf 123709823844560)) (lf 1024123))) (node (node (node (lf 2483134469) (lf 3326245) (lf 2483134469) (lf 2483134469)) (node (lf 876587) (lf 116559507521576) (lf 876587) (lf 876587)) (node (lf 100344237589254090412032012) (lf 882793497022201864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621465768) (lf 801731996492890150) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 42334217674757) (lf 3490135) (lf 42334217674757) (lf 42334217674757)) (node (lf 7583834161) (lf 123159127523406) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573265) (lf 765688905688498188) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735759) (lf 114361826410544) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 878300893047848976) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 8855446067257749012544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 846766899831537684) (lf 16711950553) (lf 16711950553)) (node (lf 136905641074869) (lf 127556100358206) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368227) (lf 1116999922052169780) (lf 1368227) (lf 1368227)) (node (lf 21475369022) (lf 1062965521677123622) (lf 21475369022) (lf 21475369022)) (node (lf 1892547) (lf 855781796473192498) (lf 1892547) (lf 1892547)) (lf 1711436585663037532))) (node (node (node (lf 1006706695) (lf 3506485) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 138550008840236) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 846770197561163784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 127554489745446) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401546) (lf 3211625) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691405331) (lf 139654083887216) (lf 3691405331) (lf 3691405331)) (node (lf 1728659) (lf 12617613324) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 103366442500146) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116558232961156) (lf 12215148598) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719541) (lf 116010825875464) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 936849887495585812) (lf 2056413) (lf 2056413)) (node (lf 8523800631) (lf 134155988795496) (lf 8523800631) (lf 8523800631))) (node (node (lf 6641602578041397330052) (lf 139651063988296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 130856045183086) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 16375873652) (lf 7315693605) (lf 7315693605)) (lf 14093884496544902398014))) (node (node (node (lf 4899020805) (lf 3178821) (lf 4899020805) (lf 4899020805)) (node (lf 1062952877763674252) (lf 113261912113206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532684431) (lf 1044936277747367944) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 1098979475557613610) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892706439) (lf 3178869) (lf 13892706439) (lf 13892706439)) (node (lf 1387172460461703204) (lf 9372026945722454507560) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 974937) (lf 6272631653468280750094) (lf 974937) (lf 974937)) (node (lf 132507124990160) (lf 1540280) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 153937533648916) (lf 15033720928) (lf 153937533648916) (lf 153937533648916)) (node (lf 8254808107) (lf 950367283044712462) (lf 8254808107) (lf 8254808107)) (node (lf 15101305045) (lf 134150351650836) (lf 15101305045) (lf 15101305045)) (lf 13872496543863466164312)) (node (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 1062965523690389572) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 882795691481890852) (lf 7449927719) (lf 7449927719)) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 9150359758868735950864) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893214411) (lf 7010402333927667777544) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 104464611000356) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 7449600015) (lf 16107044936) (lf 7449600015) (lf 7449600015)) (node (lf 62128917192781) (lf 738678309214519308) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1044932977064558640) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 3539325) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460757) (lf 9371900852629469298742) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 104463134605326) (lf 6510288981) (lf 6510288981)) (node (lf 112434676543674628493180980) (lf 1098982775300456510) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 104464343285902) (lf 810742501865848876) (lf 104464343285902) (lf 104464343285902)) (node (lf 516151) (lf 950363985986175012) (lf 516151) (lf 516151)) (node (lf 123709555343520) (lf 1071950180540858410) (lf 123709555343520) (lf 123709555343520)) (lf 16980599027))) (node (node (node (lf 4630814725) (lf 3522857) (lf 4630814725) (lf 4630814725)) (node (lf 1053936882281627786) (lf 138549740404776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 738665108900970504) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255283307) (lf 1044926379994775590) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887797121270329483274) (lf 3318163) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 62125695672361) (lf 139651802185806) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 93467883945996) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788374758) (lf 936853181466918960) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 9298276011418640646208) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 828755799856988180) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 9002947964452679057476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88253503491431971867082756) (lf 954870335600754742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691421881) (lf 14161510448) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925283) (lf 104466222415934) (lf 1925283) (lf 1925283)) (lf 139104664527069))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 12080185396) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 93467615510536) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 101166478655530) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973579) (lf 3391851) (lf 1140973579) (lf 1140973579)) (node (lf 133602945179827) (lf 8264952085320225423400) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762089264516544363790356) (lf 127552744914956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 12349489202) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 116560313360516) (lf 12886237248) (lf 116560313360516) (lf 116560313360516)) (node (lf 136902151184567) (lf 1044951121154342920) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728667) (lf 12349243412) (lf 1728667) (lf 1728667)) (lf 16712130791)) (node (node (lf 8412526040113556504708) (lf 1008919579315667022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 116011631607876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733)) (lf 140204578824383))) (node (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259883) (lf 136351656640566) (lf 4228259883) (lf 4228259883)) (node (lf 1071971074416623758) (lf 12617580552) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104396091621) (lf 936852087995236394) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 3252619) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 918828887084433452) (lf 101716973740181) (lf 101716973740181)) (node (lf 974919) (lf 828755799454334990) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 12752191550) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (node (lf 1414197357364723738) (lf 116010825973780) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 16980353237) (lf 103365100175396) (lf 16980353237) (lf 16980353237)) (lf 136905775554745)) (node (node (lf 26940786663433) (lf 94567664025616) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 1099005866588143720) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 846774597486788644) (lf 15638257863) (lf 15638257863)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 1080943082922901520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893197963) (lf 78074452492296) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 129753378816036) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 113263388508236) (lf 3288703017) (lf 3288703017)) (node (lf 53331750363153) (lf 10738565132) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211023) (lf 104465953177648) (lf 7584211023) (lf 7584211023))) (node (node (lf 114909770817677) (lf 3441023) (lf 114909770817677) (lf 114909770817677)) (node (lf 9002857885867424759956) (lf 1144019866924679232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 765699907515662356) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 15570796648) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15101075617) (lf 1144008874291871788) (lf 15101075617) (lf 15101075617)) (node (lf 12953575607) (lf 1062965521542905892) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 12617777200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1144052860663513322))) (node (node (node (lf 13221568645) (lf 3522863) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 90169080578056) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 1044936279760633894) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787531) (lf 3473761) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416572945) (lf 138552693194836) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080978823360118928) (lf 97865930522636) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1144045712696983758) (lf 1062957271447273520) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 1144021517400522768) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1080980466318344264) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007699) (lf 882786895388868628) (lf 1007699) (lf 1007699)) (node (lf 9150688575524852891828) (lf 134153572876356) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517413531813) (lf 1080971125838446656) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305118368) (lf 1044951123972915250) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 12751994942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1139548161054703836))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 123157382692916) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 1044909887320358920) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 1071950177184907306) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5301723143) (lf 3342701) (lf 5301723143) (lf 5301723143)) (node (lf 8929043885775664726162) (lf 8265006128515753967656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 6567707501054132387854) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 12617924658) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237139) (lf 1597512) (lf 1237139) (lf 1237139)) (node (lf 136901614280873) (lf 14161084424) (lf 136901614280873) (lf 136901614280873)) (node (lf 1126020867216195738) (lf 104463537258516) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 17114783975)) (node (node (lf 88859811120682653817520134) (lf 1135023667417153620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 134154580099188) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 828755800930730020) (lf 16443613413) (lf 16443613413)) (lf 140204511707326))) (node (node (node (lf 79174032212100) (lf 3424585) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288653839) (lf 112163071557696) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412365) (lf 7674728314962298044424) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 1098981674580869162) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398543) (lf 3449251) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859460787) (lf 7822338316140471222316) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777875) (lf 103363622862862) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 1062963873617641552) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 16644595832) (lf 1269899) (lf 1269899)) (node (lf 139100905971885) (lf 1062965520469164052) (lf 139100905971885) (lf 139100905971885)) (node (lf 1040479) (lf 765703206855852070) (lf 1040479) (lf 1040479)) (lf 1121531563521933528)) (node (node (lf 57727649128485) (lf 9664266256) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 15839420524) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 103366442385444) (lf 16040911015) (lf 16040911015)) (lf 3293449))))) (node (node (node (node (node (lf 1138821) (lf 3293453) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 131951059927056) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 5460875831733246869512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642343) (lf 855787294299766820) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 4228210727) (lf 136352327729216) (lf 4228210727) (lf 4228210727)) (node (lf 44535523123217) (lf 134149546344456) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127393965) (lf 114360618450986) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103916265447573) (lf 9150666019036560490540) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023635) (lf 846774596010393614) (lf 2023635) (lf 2023635)) (node (lf 68727597867093) (lf 15839199340) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12819112079) (lf 878300894658461736) (lf 12819112079) (lf 12819112079)) (node (lf 1564735) (lf 14161477792) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 93469226172458) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1121530463204868280))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 368683) (lf 11274879016) (lf 368683) (lf 368683)) (node (lf 59928820162573) (lf 81372987424776) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063144) (lf 828755801064947750) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 138552156323916) (lf 3288670225) (lf 3288670225)) (node (lf 132505178595533) (lf 8707601870102859120652) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 1507376) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936836693155233932) (lf 13087408144) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 34638307680295) (lf 8855392024062220468288) (lf 34638307680295) (lf 34638307680295)) (node (lf 991321) (lf 10738630676) (lf 991321) (lf 991321)) (node (lf 139104933028021) (lf 107764890763326) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 352291) (lf 954870335466537012) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 116011094556710) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1310768) (lf 1876131) (lf 1876131)) (lf 1711436586065756252))) (node (node (node (lf 13221666949) (lf 3326259) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 7674593206973476683784) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 107763280150566) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 3195235) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 855787292689154060) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 15838576688) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 950340894362599432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 846774596413046804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147447) (lf 134154378182736) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517413499013) (lf 131954482479176) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115490054304) (lf 116011631575108) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047258149) (lf 15570567272) (lf 7047258149) (lf 7047258149)) (lf 1139544861982818492))) (node (node (node (lf 1140924423) (lf 3506497) (lf 1140924423) (lf 1140924423)) (node (lf 846771849111306380) (lf 105565330604086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405666967751) (lf 103366442156040) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824881924623227781164) (lf 855785095679164458) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 113809185431687) (lf 3457393) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412517) (lf 1144006672785145896) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 87970460073998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 134152364916786) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675913) (lf 14228414548) (lf 1543675913) (lf 1543675913)) (node (lf 1116994424628740264) (lf 116010825924622) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6241820749) (lf 9003056024455457079316) (lf 6241820749) (lf 6241820749)) (lf 13872496543863466164312)) (node (node (lf 1035920284480454790) (lf 1117024662070427760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 1098994320306765886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 101166076002340) (lf 15369543845) (lf 15369543845)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 774698305577123856) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 6567680476157833232392) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1062952877159186468) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3440975) (lf 2885804043) (lf 2885804043)) (node (lf 7449600043) (lf 13825065032) (lf 7449600043) (lf 7449600043)) (node (lf 53331750395977) (lf 6567707499954620760076) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 134151828045866) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88520417992845) (lf 3441021) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702591025301) (lf 9298023803242437673012) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023575) (lf 12349194254) (lf 2023575) (lf 2023575)) (node (lf 68727329300565) (lf 936853188714823742) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87971266216078) (lf 954870334661230632) (lf 87971266216078) (lf 87971266216078)) (node (lf 4362592311) (lf 950357388916310052) (lf 4362592311) (lf 4362592311)) (node (lf 1013430876934635680) (lf 882798996190953514) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 1040507))) (node (node (node (lf 4630618117) (lf 3162407) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 123156577386536) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939109294114947084) (lf 10738532360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621449384) (lf 101166210220070) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9887652990688889487364) (lf 3539287) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703057) (lf 131955220676686) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595473) (lf 828755799320117260) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 127555966140464) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 9150666030031676768320) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007636) (lf 90169885884436) (lf 136354476007636) (lf 136354476007636)) (node (lf 139104664461525) (lf 130854635290686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1400995) (lf 1135014320561684532) (lf 1400995) (lf 1400995)) (node (lf 175926223028272) (lf 1098994318696153126) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 11946688562) (lf 1892515) (lf 1892515)) (lf 139105067245805))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 11068532859376786292772) (lf 139649520484396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132620) (lf 7010528434717234380808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3228009) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7717969971) (lf 138555109113976) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 104463000387596) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 855785096216035378) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116560313360530) (lf 12214362166) (lf 116560313360530) (lf 116560313360530)) (node (lf 101717107974313) (lf 116011094310920) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 1062950677062189076) (lf 1810587) (lf 1810587)) (node (lf 7986798647) (lf 130857722298476) (lf 7986798647) (lf 7986798647))) (node (node (lf 8412526040113757855906) (lf 1080976073842098252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 134154580066420) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 747687701318516772) (lf 7852564549) (lf 7852564549)) (lf 14093884496544365527102))) (node (node (node (lf 2751602697) (lf 3195205) (lf 2751602697) (lf 2751602697)) (node (lf 8707709974640019669132) (lf 116560447045686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656582) (lf 12349145096) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104127639757) (lf 12349423658) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927820697673220230) (lf 3277173) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1387172460461703188) (lf 8264952087519248678956) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 729111) (lf 738668407435853838) (lf 729111) (lf 729111)) (node (lf 132507124957392) (lf 1044939579503476798) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1261056275651919880) (lf 15033172035) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1414164371210584090) (lf 1071972719321268238) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101305037) (lf 765702107344224292) (lf 15101305037) (lf 15101305037)) (lf 1693419988264484952)) (node (node (lf 26940786663461) (lf 1144050657881211000) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 1071972722945146948) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 1044925280483147812) (lf 6912794663) (lf 6912794663)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 9150449830861283524624) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 7231763262812585050120) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 107763145932836) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403029131) (lf 3293521) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567661961254) (lf 16643981384) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 53331750395921) (lf 765699906978791436) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856929871) (lf 1062947375842476080) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114909770817679) (lf 3359103) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322458773) (lf 1080969471201968192) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 114358739402766) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028083) (lf 12752224318) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 104463940632718) (lf 927836092177694764) (lf 104463940632718) (lf 104463940632718)) (node (lf 8523341879) (lf 950367284521107492) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 1098971778305130538) (lf 843877) (lf 843877)) (lf 16980599019))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 128654337392778) (lf 139649252048936) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886871693) (lf 828752500516749320) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 11140464678) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605713) (lf 123159530176596) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 101164465389580) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913796814) (lf 1071961172301299760) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 9372062987713613070400) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 8707628896098669903892) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 114362363281476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274378863047984037892) (lf 1008913531129298998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421857) (lf 1728560) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990851) (lf 129754989854828) (lf 1990851) (lf 1990851)) (lf 139104664527037))) (node (node (node (lf 11208302727) (lf 3522871) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 101164196954120) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 103365501911082) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973575) (lf 3178861) (lf 1140973575) (lf 1140973575)) (node (lf 133602810945683) (lf 819747495990444072) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 129751768203276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225344864161882050265136) (lf 855787295239290930) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 1062965519663857672) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056395) (lf 855787293226024980) (lf 2056395) (lf 2056395)) (lf 16712130743)) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 127557510332520) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 91270471270436) (lf 16443580645) (lf 16443580645)) (lf 140204310388927))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288686607) (lf 138550679928886) (lf 3288686607) (lf 3288686607)) (node (lf 1071970524325265550) (lf 7674701293364533772296) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057823949) (lf 1044938479052324906) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898509) (lf 3375481) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 927836086473392172) (lf 134702591025331) (lf 134702591025331)) (node (lf 581655) (lf 846770197963816974) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 1044942878038360132) (lf 16846332147) (lf 16846332147))) (node (node (lf 221203) (lf 16107044931) (lf 221203) (lf 221203)) (node (lf 106115557138605) (lf 116011094409236) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353229) (lf 1062939682751217700) (lf 16980353229) (lf 16980353229)) (lf 136905641238713)) (node (node (lf 57727649128487) (lf 98965710602256) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 15570108499) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 7010564478907416199204) (lf 15638257831) (lf 15638257831)) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3473689) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 94569274638376) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8634004080183119200394) (lf 720657313366704136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388457) (lf 130852890460196) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 116561923440716) (lf 4362477613) (lf 4362477613)) (node (lf 62127843385361) (lf 6272631652368769122316) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735147) (lf 114361557975088) (lf 8523735147) (lf 8523735147))) (node (node (lf 114909770817673) (lf 3473791) (lf 114909770817673) (lf 114909770817673)) (node (lf 9002839869819446395028) (lf 8855355995265201438784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967257) (lf 87970862727188) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576181) (lf 15839232108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 123708011454609) (lf 819754099167117364) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117047) (lf 1071972720797663268) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 127554087092272) (lf 1892581) (lf 1892581)) (lf 2072701))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 11543314476) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 6272640657369000624136) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 12349390886) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446953) (lf 139652204838996) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609906966672) (lf 103366442188812) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 13153894448) (lf 1974385) (lf 1974385))) (node (node (lf 5704425491) (lf 11275624488) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841255) (lf 8855392031758801862734) (lf 105015642841255) (lf 105015642841255)) (node (lf 679963) (lf 1062930883168043028) (lf 679963) (lf 679963)) (node (lf 9298262528114529304756) (lf 8781695128555888640080) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95119098552453) (lf 1135014321366990912) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 1062965522482430002) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 1062957274937262148) (lf 1876069) (lf 1876069)) (lf 1139548161054703804))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 131953475846196) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 1062924286098276360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 11408900138) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9961593089371192508422) (lf 3285391) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089970077883973778) (lf 8855301938875533361192) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 828743704826249230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 7231979458684443410482) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 13691543628) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184553) (lf 116011094343692) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 9002893894868871446548) (lf 1810525) (lf 1810525)) (lf 17114783927)) (node (node (lf 100616656707719) (lf 1144030866671910996) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276964839618) (lf 1540179) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676933) (lf 846770199440212004) (lf 15906676933) (lf 15906676933)) (lf 140204243271870))) (node (node (node (lf 756683911430455428) (lf 3457353) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449485351) (lf 113262583201856) (lf 7449485351) (lf 7449485351)) (node (lf 62127843434573) (lf 107761266884616) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 12617859114) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175837705) (lf 3473785) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 8265060173910305767468) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 855761998687109134) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 13960151120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805797007) (lf 16912769148) (lf 10805797007) (lf 10805797007)) (node (lf 105565801316524) (lf 1071972719723921428) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843297) (lf 91270202916902) (lf 1843297) (lf 1843297)) (lf 1121531563521933496)) (node (node (lf 57727112224777) (lf 112159850332176) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 15973638254) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1044936279626416164) (lf 16577781927) (lf 16577781927)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p39211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c3e0485391fa214a857c8bb215b23f440e50ab8eaa1d442de50a98f1e41461c8905120b5405e80b8916a14f0e840c8855b0fb5429623486b6a1471e6c3cc85bca14300fc0a5909f802e033a84ec4cb0f321bfa84dc579091e160a40bc4c7102d4266263857309c5425e26384e2a12b12a420a844a8b0f15942bc885f116e24241d785870d9e1ea2849c40f08a1424615683b2a11f131c26f508d918222fa845c37f1d65422631d86df1fe9421e09a82d8a10b0dfc6dc408598c6020e04180050109420e2b887c0a1030aac1d7502b8c3a40aa83fc85f075d3e162f885d51f0941f61648edca0f70ab475950798e361cac2de50778ea61c5c391879320e141d645c890d121641ce3c687a6a0e31f64837c6a50d5216f2836c39d20d7058c0c8506982fa03840c750358a36131481a485790d6215a833cf5d20cb0eb4831c8bf1182219a81ec5612079418645b905f9232245a82ec5770cf61f0a82dc57d0e9a0e443e6503d828640f282cc5210b09415e29590558ada1642829c7cd20a3245c48c885f0759413e34d87cea09b0e54771504b8e9a40ea824c2ad075d411e7bd87a6a08b243448550439142230448987a6a083103444dc89b10f7243443d503f8f4e3dec7ae489d91fa227281ec4c50a2a135c7c08f5ca07715f43c590130f9a40e64859037921a246a81ac4d702da40ce44d890d103540c62969020a05f17c43ec502d8f4e16147bdcf7b121540ae3a986170b7a1e6c35287d8a053131c3948f830b79409e38087a6a04b1c5c39185bca0471d5c3c050218ae2164280fc50f0f0140760328108a0371dac80cc8bf1182240280bc91910bd40563a987daa0271e2c3d350118ea6403e396900d8a561e02805c17d032106de01a81b6a013026462946018c0217fc2884fe78c8e1ad2479c75f0fb50d8e0d68363067a14443008fe686c706b40f283630eaa23ca803c5b10b6a04e416f50058b6a16a402b81e6a00700fc067500192023ffe46088209ffb02640634ffb908620927fcc5e309ba1d027fbc5d50c4d3fd62ea868c846b06bc04c825904693fce320809904ba08d241fc83f104d3f3e2fb8fce9fe31edc2ee869081a302842ae40cd819a001c0684fef8c8208c2181c1b106053fb62f187388fe713fc28087f29fd717c435a4303826a0c0c63c4fe98ada138a7f3c06103cd3f9604e82329fc70f2421483d890eb22d443a482f905e20927f0c1351fbf00fc0a54fd78d823f5a3e3c6c10f8d3f761e484d107ad3f6e0d885a90b6207ac00882e09fb306c4007801703d616ac1704fd78c66197a7eac08901ea02ba7e9c5d70c513e1636f862891e7180428847ef808e3e123c3c7ef11e51dfe3bf85010f0d233e47a88ce9fa318ec3454fcf80b607aa401c90710053f362bb87c09f97246447b4fc98b621ad23f1c7e300053f1e36386129f8b19242ae48f191ea236246bc3c90b9e13441ec44418356011418881d4886b110421a855c90872414421482382e21fd63fa88228fd7176c37847158aae113a0a2c715028a1fac47847c78c6617a432f859d11ae241446247bf8f7e15343e343e787960f9a7e1c0610a2123be2f8862891bf17c4313487387920f6438a887311be23ba7e0c1ab0082097c0e64fbf80b6079a41fc907107d3ef60f181e5001e16a411b4c6183563182627c1ab189d23763f788dc905f24144174fbb835601242f381d2919717241e4802f08520f6438886649063235c33047e78fce20c2236c59d0fde232a02ec3cd00ba11b42fd83f28c7f18f431f855c9f7305941a44fb78df21ce27dac64104653ece1e580490bce0f8a7d8c3cb0092179c1f248178a5613923f5c7eb102d114e320868c889b114c2a5844c9f5f199405b8fad91b6201e45a88069f5720147d4c8f510e13e9e0d580490bce07427d2c8d9105323d44144fa38b9a00c40dd4fa18c96028c11a4c798df20b7a630c5e50df20b7c00481d498330a2460c4c538c8e08ca627c2d905b600242d181d48d2715b4294858e8d1f1a3c2d08692989717c43124c458bb2189261fc5df0f79305660a8c3f18b60a3c6304c3f84f209d463c4c159896314c1418c4e981b303461f8c4b04f6313a606cc0d188a09d46204c0d850e09cc62d4c0b81461572146c28d1816313c13b8c1498170a0413a8c0a851b316c606828d18953e7e2de86ab0d193e7604e8641046d3e6e2fe863b0d793e6647d88fd10c51fce2c587d90aae11ba3f8c8ff12021fc43f9887f1042102c7cbc4f702dd18be474887e8c5b18bc2cf862c9f2b131c2948510987707dc0f78c3a9f2714b42c84f91894a3e3e20a84709f1b191c35b4f8b8c9208ca365c6cb0da21b3c78046cb9d421b2c7514f899ede065c7c3c17d00413e161e584dd0bc60f9a7c1c6450c8615727c0c8b91eff243444d4f7d82fa02927bdc90d117110b6208842c9ef3107423b4f778eaa1d443cb85bc91271fcc44944f389f213cc3e64f75882a11227b9c6fd05bd1aee32382368d731aec2d486b89ee3028411a4f6f82ba05ec0cb4f6d8bae18927b5c66f1ed31a042de4f678ce21a0c2de4f6587123d8e164832a9ec305640a1816e9ebf0b2417745318a4e1daa274c4c509d214c426b4f5d8af214542b085849eb715e425085210b113d662b18579092e026e2908580812f025c04d855c9eaf04d416e4f55834606da7a9c03f0191) (ReplayFast.packedGroup 6 0x1676482859c8fc724143f1480b920a202a31cc8d50c711676462859c916323242ce48af918e16722a3c8b10a8d22ae459854689f722ac27d48ad915e13ea454c8a909f5229e45684fa8fdb229c27d40038fda000a3f2c7e5000507760d281dc8b0315e42c051dd8a42160e2bc8582a3b708c42d8822f002e0b7a8ecc2f70df204dc19a82dc8fa315f43e851d78e8e14c28eac19f21a5421e0d8908691af00cc46b4fcf835a3f3a7f2c1af1fc93efe0d68fbea01306bc8044f9d835e3e7263cc1b118f131861808c60a3a717f47c64f8b835e3e2a7b9c1b11ee51aee0d786ba83ab06ac0ea41d38356074a1efc3cb07bd0f961e583e48dff132c37f4f71835e3dc209dc4cd0275073e0d581ce83a306ac0e841cd835607320f4c1ad03d107ae0d681ea845f06bc11741e7835a079a0f2c1ad03c9078e0d681e289cf131c27344e1898e1382272c4c709c9107e1e7841e87c30f2c1f043e387960f8a1f9c3cd07e508de0d78236846306bc1184233835e08ca16fc1b105bd0b860d882e085bb06c416e42d983620b6216dc1b105b53d5e0d88f56a3a31e4c80a5107873e441a84ec75921393fce0d78ff29f4306bc7d051cf8c0a1dfa8e6c7810efe44bc3a890c0a3971e6c3cc86a9205641e43bf51c989a205ba8e3c159013714842bc8171215e026a8e1c52123863d728e2c415089d470e41188c2a38343b43b551bf823e020a8dec159065d40be3ae902ea3771cbc38e906ea3731e4c8b244098c2210228dbc66921d146d61cd90d4a34f0bac6fe440f881e029c22748f182b240d2438c66111e221c282cc8a1122522fe1f5842d080e21ee43d888690ff176c31448218f021e1438d902a903b226c20244df8af2416445f88bb118223f4480881d22b5102626380730a4e469c27c84f502e2207c41088e9118221fc48084090ee20f4438084dea36743e43b651b181c20394010515b8a4e01cc308915aa35f0b0475951ad8cae36822c2c5790b0946ae3a3876aa3531e3481651a7898e149c30891a70ede13dc47f890111d2230443f8821081205a41e8813d09c1469e29380730c2205c4800876ea34b0e6486a490b921a242c3d351a391f21d9a8d0c77d0f7a181432786d6a33f0c1c1b0519d8906455285cc1ab2171466e1c583aea33342b40b85197827a425a8cac7970f2a16f28c9c4a9089121f647e887ca28f451c3bf5191a15e05a28c7c3a9231b44d40b851858cea46128c5c81d11fa218c1d6518989da414a8c3c57122d1456e8ad8170a30b19a42de4aff88f62bfa8c1c30706fd460638f873120dd45fe3b788f7122f24642be89170f9942d62bc878f216a16128bed0190edd45ee40c91799232245c81b5177916e45d648c891722e71e3c8b651718cf61efa8b7c7570e4e0d443c0516d8732413e2be904ea06f1e3c85e485ba23640dc42d516b86fe1efa88fc57d0f1e1d143b7911f11ed45a60cd90d2a2cf1d1c3b75165874623ca8b1c6ad01d21f6428590c6a2c3222c43c511b8f1e15f488d515f8182008226ac4c509a9457689b83b2a2b713e43b751598c7643a28abc3d31e7145561f5840aa2a7222c40644e38a56138a8a8c2bf0761453e0d5831aa29b1e142fa8510a2971d4c3c051438636450c18e47e9800622d43f44c53835e314a8a4c5d50b79451e36f87bea28b01bc0b85143808a07428a0c62f103d228646088a0902b21ac40a513fa15a203a445c919111544f601b80c6941f01cc507513b8afa1d1489e4fb5a2761b6a0b9c1af1f6905a60b984ef02d1449e1cd9126a27b1a6c36d87d12277417c47051398efa4274815513782da44d6856886289c7131c271513390d20eca473c8e911cd407e281901ea26315dc33d87bca25f1d5430b877ca25b15dc3de512b813232da271c72509c520f6435883ca2530a941d9512783b20cba41dc8e9107544963b583438686242a891d04510c1442e293910aa20715f43c79102a24343e43b550538afa414a88fc919122e446a88ec78b22391c860a3831d0e421cd42de41478292051c010511d8e1240b288dc3990f994466305840aa22f14342858344a22b15d43e25113882a1572888c38b117e23044339048a21f0c8c1998320a21b1c742de501b8a3e3d74386901aa1ab15e42b2878b21a9442e0b690010ed50d0e48688f886830d042878342a2131e3438487a6a18b43143b351078ebe437a882c60b0db5440e3a2838d20a5440680b83aea1ff22fc460886721fb0e2c1d6506b8a9e41aa87dc70720e543e67bf88f8a1ef1d1481d502d8af2147c2b2902ca1eb0cac1b9885121e7243442d50f1898a0f4c269484f9232213a877c2c91d9d3f2e7e5884ea1db417c47b50eb87d6229648c88a509f543a63ac875d0b79439e163832a90d321ac43450e5923e22464748890a1c70ab475350e18cf612d422750df8f261f6a86ec07102e1436e39985750f8143663a38f62a16715f485950d78af21d1c3c7839721ab1f348308584a1a712dc2c950d1872a36f2867c3890759433629190cb8c161dba2c0c51d09361602864c5f70c51431e2578474a18b13d420550c38ade12c42c650c18c3a42ec2de50bf80e205aa85ec57d0e9a42ca85dc6690f2e1ef285cc5db039d42de28e849d0b05138e2ba84e29fd3131c7f450b5871a15f445b88bf1232230442c891710ce0dd43e78279075d42ce1cd87cca163)) (q (ReplayFast.packedGroup 6 0x452c1d087850fb61cac30d90a2a67f01c43059000a67b0d5499dc7db0fbe452c3c2879b0f324ce62f885d70b794cde30682c100de081299ac04103a94cce3a2876aa663475c525532f8bba1cf2996c5dd265718ec2de532980de026a993cfff02e14c9603791c714750cb645d90ad116e213c0ac816d02e204f4032831d04420b1c0eb832ca6470e7c85187daa643195c520531f833227d298ec1fb1d4d2c1628d852116094c6e5228a4d148e292c7ae835b263322e451c8f7f25494c5e03791c6a62b21dc41653139d7e13446a146af8d621abc2de53118bbe0f8a987c7470ed94c360be80eb031d4c2e1f98510a6130f4c79d5307914e2402982c74d260722a448e53018b561ce297fc5e307bd4bf648092fba11a161297cc6f70e714bde04a80c6a5eb1e243de4f6b9ed64bce8ca87bca5e342348ee51b78cea46da977c67b096a1bc2976c559089d4bae2f183e4a5d30fac8f3522f8ac2145424783d3245d48d691a84d6a5cf0f942ef844ea5cb016c0f552e38c22459a970c0d908b93dd62538f749063167441852df8ea61e12410c75310414b760878470a5b71e4c96cc7530fb14b5e28585050fc24b560c0855ca5a71d3491352d18c4216f2921c87d1166490a967c5e707cd4b3644888bca5971754964c63b0d1941562949054a58f015c10e52c587a21c0484752c38ade3e4a960c3a303214afe311877ea57b224448f87d0a57717c435b504187a6159c82084d4a573448426b52b782b205ba95ac04307c54ace2be81590e9a229c49087caa563116c87287caa55f22ec43e840ca55b143c0c852ab8c460d743bf52a990fa102a953c87d080d3e5e206840b09a23e5a952c56902861c4426b52a382c61d7c1d18344a543149438084e707a2496692c8406a53f155c228529d807a01f294dc75f07461f8294cc0d3032d4a5e31083e2a52b014c03e52938f164a0e3a29282a52301f4947c01102954a36396835d0f014a2e48e815911514a260a19034a50f46542ae50c189ae05ac38084f721814a160b684f90ed54a0e34c87caa50300f401b844ca4ff155c227927d8892010c1f2527b8ae2163293cc03f018d40ce8198168a4ef1d6c16a86fea4eb15043e5527389f618bc205527188361a9c237526fa48a3cda936c78b24d71d143e55001a49640048b35269807201f2933c017029549963fa8922a4c700dc22552618bae3db42d587369137226c269525f813a314a92ed24b2002475a92dc7e31049496627b8170a4af14ac2718725027a423c0b583d124ab13dc20352538f1e49463a287cca49f1a8c3e851978e02465a235cf8308d6107a926d12f232a1f02925c15902e149263a290d4a48f0fac22e48af8c2622bc4665245807a0f82921c707218b182c8625241855e042291fc5dd0d1548f604a80ce9877059461d523b8a5a16327c0cf8109a548e63d9855ca46f41842c252359efe22e42c25233a1ca116a444c3d309aa10ac444889ea463118487287cea45f13547bf88b90b0520762b383d3103a1352916c89311d521ee202887b085544661f59118a457057401052298e8a489e3c587cca44b195c36c4d2387a6348a6dfc3d31b7d488e2f183e2a44343e4269521f882a11ba90ec3eb08c11d062b885928e771d042d1873aa43714b42ca483f9eaa20fc16252198b063e0426b413b82ba04ea90bc89b080d48564528898a42717f40f552119f061ada907c4e71f660c8a906c7930fb9482e3f488b09ff73fec168520987f62292903c5d907c54816360845aa40740cc0b55201822601e47c44fb983be3ee28fad1f50ecd47fe2b685290b191b4e32b86d2a3fb1c048eb51ef916647bc8f983d10e02139a8fdc70723ad47c68f88170a3f301242f381d4a3e342b48f851f7a03216228fac4f5080947ce3058770a3e322ec2c451ef90fa22cc305840509ea1dba8f6c5270b1147ae3c987d8a3d346ec3ec51e78822116a8f2c52b0efe423c84b862123bd478e847909702920f8a8f0c42b0a821ea28efc04707c5449e392877ea1af1a6c1cd87d0a183473c20550b78862157281fc56f0b1940a634c845a9fdf17641ef47e58fca20127f1c82b100e02e247ec8fd0ddd3f5e0408039007a13927dec039007a13827d1c16500b301642884f9f87b6423a7b0c7010c9e1e8a61dc15f0041246623f8657121b10ac22d888b1109241e30b90c0920b1c6481448fd8c763e7a47dc565207d21ce2e788728fe314943f848f58e9a449a474c51f21ad235628d8f6091a715e485b41b78ba606da464c1af1f79231e2e08fd6918b06bc7f748c18b963f8a45ac1f5187521ae0d18fa28b1315e42c442d183520b421eac3c907a90f5e1e483d687b30f241ec44d9898a13620ddc1a3037511762bd845c89af131426b44d3898a134a3e6c57d0f991f3e2be87ce8f9715f43e547d38afa1f4a231c57b08c511862bd846088b715ec22d445f8af6117a0dcc1a3037106d60d181b4906b21ac41a48a79182229a409c8c11025220646088808fcb23d43f247fb91ea1fea457c907115d21be483886e904f241c413488991d22222408c8e9102122a647e88a8906723f441948b391fa23ea425c8fd109518e64868638915724344554887921a221a424c90d109120de48688368a8f24642a348599232216241cc9191071217642e88d290ef217443b4897916a225a3fec8b50ff9) (q (ReplayFast.packedGroup 6 0x485c55584ab1e8d485e54880710926104490b888f25c1485e2939216a7b32a449bd8a9f0a4e164c8ea938308f2280c555807107d6104406c845d111e485e856924a91e34de455f43f5a6f64f441a9870d02860fd453488f115190fd69e881430e1a4dec29393c706be0d641a993d90ae2164c8ea938308f2485c9ed807102de206c7bf939d07ea1d1c53553db8a4e27e450087470af64e9290bc4f702b229ac4fc83d3273a01c490b53d98e7634929e8c35906a64f44262851927b24dec52b8a5114aa159c1e9874702b24f6c2b88a630e0e134c7bf88f923ad4f6e52a859323aa4e0c23c89f714b201c42bd83eb114a21e420350eb8af643aa890c70722414dee2b7937aa7b34f441af835927b21cec53187071b994f669e88519098a0d641a985710b2611e45288a5f14aa1d1c0ac860b27b227dc038927314b2129452b83d3081a220c3fa924aa4e715ec1f59272a7b311e426284b3095a295c52c83d30af60fac20293d78c5e13ea8d9c5192366135a9eac7c1076a437a9e9c4b30b254f461ac8a5aa79f195c3c687a8a79b0f4c3838f3ca2434484269535f82864d7a9e5c5b10d194f2620f855ca78f0d640a751a98e1246a29e2c56526e14f0e39d8dcca087410c26b53c1872a089c74053bf845e4eba9dec8291009227628d85690e224a9444e890f921e41ca9ddc65d0f514ee61338f9d04e14ede2818590a6e31c249b853b58cfa09c29d7d3af276e4ed472b53b78476091c65853b5848232e29d7cde9275e377a9d9c23b049239e29d8c2431d614ebe11e8ca4a75b01149d5c5e503a944ee305913aa753001c00b8150a74f158447453a5898a0fd444c88a31efe22943fa88f902de0fec3b648578cfa09a204dc0710135136642b88ac87ef1f44876876e87eb131427484d907ee05bc40c87f5114a240c1fa43f787ee100445288f70ed94e8e42993a1923a40da9cfc5370b094e762b384d6a73717d42f98510a4cb49940b753998ac2135a820c49120812d0628d85270a422d02236c5d708d94e5e7918edd05ce384a48bc9170b054e562f0826303a923c62b388f0a727056486c539182b205b29c7c16d215e16129c6c70d0ace4ae226ac3d309a9470682c90128f9b1c243c591c10f992c563a2874716294e2e3b59389a032160a9c3c527116642b43b784f902d94e160038232a6bf15a49af53838956164a9c0c85712454dfe81b891d26fb42b40b6537b8962164a9bcc39721b14dde7ff816ca6eb475c9b9d0ed206d4dc68929108a6df12848ee536d8e621efa93fc571096219ec93f905ca6d719ec7ba53698d2a1ba248bc917116d4d9e037816882ab15dc33d8448829f0554004814e941f01bc5075365a59a11829b1c7070ed54d8645b905f22354d7e0ac87112069472e3a987db23961f7a9aec35b0efd4d6e2fb81eaa6ab001c03e532587323bd298fc52d20470d5481151fb872a3bd28f9c041018d45b604e8020a28f1c9c3bf446d8baa1efa033c3a123a1000e236806700052c1651e819d160943062a5858c960b45b451e91fb149229145239147220e293c5828a4b0e8a3d7445b905f220e446c5274b05a28e291c5228561160a0d5451f931f093a01c4469839d117222ec7bf887d215a47cc51c8143218147ce1bc83bea28f291c5228561160a28ec0ac914714964c7c4748a4f0f260e843ee86ad1486122c8f9809aa28f28ec0ac8561128a250c8a38a4f0e9a4c7c1cb932526aa28e2992c3790e4e0d6c3df877f0cf6188c5208a1f092e4c928a3c79320ee1d4c8e887d907720edc8a35359828605b29abc7011166475a9aac143059205b41959349909e20629a0c4a708e548761e7855ca3f72c148b68a3d149229145238a4d23f648745278f5d117622cc9a08a4b0e0e4cca9a0ca471eba22e47bf92a514720d3445d90ad10fa41142b08757147e066498f849d00e20e740b1834526920bf49a09012a6934d44041934ca43b2934522839f0ebe1f6c3c4921d14964c66383902ca43b29241cf875f0fbe1ab4521894512861f6c3cc906f149a29141aa902b147e1dfc241872b26324d1a8fdca4d148e29145828a3b23f6292c9a48753263e0e843ef86950d5a290c24580d9268e22dc51f888b24394d4e384876aa6a30d4c1df43f587ea1db28fdd1fb269f40647ae534d873231ea9a5c8c3102a04229a3c5610b054c6e356846ea2db28f40ce916ca3e701c451f516d948e28f48b691f3160a291451f85610936160c45b905f220e45cc52751f3960a291451f8a3b1eba22ec98f90ad00e2492a8b6ca4723e614bc3b185030a022c1451e8943148a293451f8945263615847ae849b116e22e445d905f1efe411443e90ad254a28e49a3878d269645b4527534b873e1f6c3ef83490f3617f499190790efe18143108a1f00e63e5c3d353479eba230c40a88bb215a21f445c90450936158451d931f268e4d2652791b58e9a46d29a3c07107421f6c3c4855b032e034c08487a70f521b347cb53458e2241ca9a0d1cf1f2d47ce5828a45149a28fc7ae88bb11664d0438391f2a68329345228b051eba22e47bf92a5147222dc82f8a3f128a250c51e931b14964d049a28a4f0f1645b29a2c75722960e7c3c287db0fbe1cac9a1c5f121454d067ae88b91efe4a9451c88b720be126c2b08945128628f451d931f264a287c9a08a4f217b1e2c85e53418ea6) (ReplayFast.packedGroup 6 0xde4a278e6514753a5e28f860d22fa1612732c2c9078a37e61fd83669b030e540ec8d809bcb29d41648a609bb7376c6f28e97047637e26f2c23f048637926edce651ca609246ed4e2da8a609d41438e2ca8a73a4c1398e3aa88b1404a23944d21d20054a224ed39da635141758df2a8a31404a0e908f0bbe5132a27d10706f21bec6d7544d803a007c874544b81d21adaa24c5e1039d511e005800d21d14b962fe92e4a77b4ef47aa5445829600841e584e0a887147c2c25441a85e1612a1fc2271cfd509e2ba86750e5e1ef2a05c45f0a6a160a1fdd42728160d641a983fb14a242bc52a543d8ac6160aa1dc3a1236150e62b184950b05426e2b1909aa86f025406450af8a4212740388589215e492a1fdc35907f627daa1ac6f108d21ba2a19c1ad0356087a1fdc19907f550c602284e6a7c7011402484e0a74316b42d986b689d3169c00585b902961ce484b43fb87f613a41d093e3078545ee2d086b6a16707ac3ae85fd0fc10fee1ac835314a20d7c1ac8a61284e502c290835928620fec8bd924a87f71d1c29093a111661dbc3a3852107f614cc2c288b720be42ca1fdc74702b214842bc88a907f62952859c53d216550c61ac8a64a85f45e445b51e98f8647a43e05197916642b48cb51f78a3e126c8fb90caa85b14ec22d542b8aca160aa13c19d284d50a6293860b00e205c48a0840ca84f41541fa533f8a4e4cfa8cbc527232e475aa12c54108b5508645990cca32f465c0b64f578a5215b4a0f86f91eae5082a11c5dd0e715076847941d212d1bee16d86fd0df61f6aa10c7390bc61382a0fd097211e04d4a0ec0470295506e3c590ed8ed643b43e552f9a32a4be2a0cc0050191505e7b79415032e3e242ac83ef08e15056286816108e2504e20e8020a82311d4239850d281f15640cb540d8466191c32086eca8170d6452e540984fa360aa03c5a90c4950161cd9232a80700fc02184e0a4671a8c1f5841124661f4aa00c60b1e9546c69ef91b0a7ff46543e153fd87f2063a8f4c793236e47a29fdc28919f94fe62ea821ea72b08cc7d08fc4a36346c47c3d3df032a064c0b08f86a69f43a43ef4d2180f201dc01044d780824e521fac4d707ea0d646908a5c9ed302540774d2189ae0d64690835f14c1026e24e809a9a4334847b484d706b20d4c383934f14a14fde2b293f58a4216127b4c3591ed14fce2d182da9a43348426b835914c54fc642e882ca7df1e3c48b4d2189ae0fd41ac8d2114b94fb62ab8448a74f027435d4d2189ae0d7c1ac8a6106b234847b4c4d714b5348626b835906a62944690870109ae0d647b493a6a7d70fbc0738470a74f4e9c5324f698ac20e844a489470f261d1c29090df0fba1d743ac93e30f7e46dc7b48a5f14ae12542c188bb1166432c52a53e387764342690cd21269f4d3c8eb4d2189ae13a61ac835314a1135e2748d210a4e4f8c38685610286135c7bf88f911461fd494253e98b621cf29f1c4e906a64f8c5378159070e436442983a1123a40dc55f53e386a613a4537815927c62afc9f3d03727024de29f1d3e321be1d641a9835914de0b6c1648daf27cb0eec76e53e389d2149c6908353157a1c242b28585117622cc3b5874714dd4f863a3937089d30d7c2748abaa71f1d3486a44e99a420d7c274938ea7bf05ec0ae8190a71f0d7c1a98a750ac214549c752358ac248d29c7c159271d34861fa835f1a422b0a9e3d31507a904ee0bd813a9a430fd49e3835f06b20d4c55b81430a4e34849ef816d1032213c5389379158d4f7e0ac8a709a431c349ef83a11a414f7e0a1873b1a4a0eec6ac4d218286437c538875902b20b2416d90351a42157c1dd8888a7bb005c1194f698c763da29eac5770d0e1f0a9e9c61500ea1ff446853d182f6157225fc469097d4e7623e932f8822117a915c2a11d6548161348d5f84e223c604c823691ab149c94248a78cfa1f0a1fac19d07e9222686f87930eb21f0499787c289d3050c55d43f982c248aa1fac35306b20d7c9e383f51576298453a84c50a3605641fc87010e222b3c2b890210b26140454b93d505922b442be874d072e0cac42a8fff114e23541f58071156212b450443f9957629840a1851b09d228247e58aa5152e159c9ce88991146222c3fa88d507f223c423c84b7095a20745648889156123c62c988f10ae21cec6af43f9952e0fac1fc93d1156113a60ac8abb14c2050c28d84c5152e01c40b7881b0fea3dfc27484d7273a157c5528593094a2ac41f588ad0e9a4f645684d5f87a6100c6af5029892210441f5902891131244208920511114f4625688f191e2164a7e5c56f27a5358e256859291e315c439d8d6287eb4f441a9852707ea4f745378ab902b223c43808709157a15c481085011522182c7e58abf27ab1e4c9ea4fcb8e8e4de47e5876e91e30d4c9ee8a6f02b21d1c1fa8ab906b20d7c9e8852727be16442808a910c161db447b884f278623c486f838721b14f7e2b893c2a7bb4f1c9e881431a4d4f6e3a3874514f14f6690b8591260f140428190a6a55b4c1c3b752178a9e15341d092ad1acf0e843ed4d5f9abe3fbc6b343f5a7a20d7c1ac835307ea29bc9ec854b0ae21cec55e870915224dec54f921707d20fac55584ab27b6280c2498f46a42f2a449bd8a9f242e280c25b859509fe4f6c555847b1e8d4f6e0748470a42f2a449bd8a9f0926)))) (q (q (ReplayFast.packedGroup 6 0x18f43ec5225893248922a2c56d09c10dc626e83e486df0dc42a2836ea5a3186c96854e98be2190c2de533b8a5a1d4c99d47ad857653a23d2c7a50a6e1eb2a74c6590db1539e2939373a6e6459aa72c065021553761178231000e5372a71c3b1202e1f42a70c1af046616cc01054df8016033a444c041111153762d081d0a9b7026411754d98bb601040e854d78bee0792a6ac1fd048e287aa69c5db042e534601d81d0a98b0844a6254cf80ea53363fe882aa9970c343e054c994de0e5c55f54c7867e0cdc18f54c58bee015c0f44ffb8de604bc7fd81ba96270e541cc838b1625530e2fe81e4a983016c0f154bf8c661982a5ec05703cd52ee02b81e2a973015ca5bc5f703cd52d608f86eea96746dc3e754b183ce00542de54af844a09aaa56c0570bfa079aa55c04f03b952a636394a78bd21852a52c6730b7913ae8ee85890a6a13ac22e54a38f0a1e0430b9078a68f14549a354a18e9a145486a549f8bfa3efaa4ec02d0369526e01783d51f5602c2a4cc0271ea9525e030805b08e13e962e694951f4a1982852c63b0bfa1b848525495805a3d522cdc5fd079606bc6299195000e028405183e70ab9165e2cb859b0cc1524e35187cea9230fac241845ca91f1be416e5437806e0434a1b548d9c020b94768548b8c761a22a44c1150985521e02a945ea90b14ac2ba8725211d520e35583ed08dd52062b98415094e19dca3fc3db089151f60758f7ca50f15dc943547b8bb251e601e83e4a8ef17542ee877ca8eb14742418582a8571474a1554718a3a16223e3c5c10f8d51be25786eaa167016c859546d82c60e740cc8194a8c71d1c308876ca57b122434c91b70f9613b427a8583259a116a8dbc91f12422244846845b09d6160a814c69920521d3495e5159a0ca1612876c51d0936245a78accb91bd209347584d5f9abe08c277ec6210f053a7e01e92069cef3bf474f86cd1df5389632085e104ae1a3267ac2550082033a4dbc9790c1625724c9c74521d91ed64f089e3136e264c30681d91c790bde86f875919ea389417b801f0f6a441c1708edc9cc708dc1334e53894a1ada716c8e711790f9e2ba857707cd38963da81af035a06c47168e631c4a09ec7294ddb801600640634dcf8bbe178c3df4d57952a18345134c319462182c513498b931607f40fb82011861262e6e781ff03e6310217bc79319ea0bdca3185a123a21f7486f87590eba0efc8ac83f51316142c2878ddb0f821efc2a5854f1ece46dc35b8d571cee3c5480492dda5ba3aca6e7cdcf18694b767098247199939de96e819701d608ca6edccf5077e0fd48e891070e620d9a17bd1d121be1e4c3ee8cf5077e45641fa898b0f6a1d64874863b0c8e1efc134873d1aae0bdc6ed498b8eba1d6473b87bf0c763d9c4c54e778bca0c3439e4e0d9cee383411d8eaea2b333d43c9857521b64562a31c5770d021f0aa2fc03901015136191813505c1511ea23944d1962090c652544d848a518aa23cccb1c1e090473c52dd819a4eba78ac3c3275e047496e4f0d800a00440a647b58f6a1e4c3ee946d19ea514ca354deb803600340674d57874e2c141e1498f93c6182c4e2498b8bc2511c0e84989807622262f081d08f6b222467a90df0eba1d643c991d1220e1ed43e187c10cfa263c4788ff7131206bc7b3898b12a20c9c788894103e607dc6f5498b8f2633d43da88890f86437c3ae8759220e23c46ab8e429313441c86f87590eba33d43c987b50f8622244788d5723a219f47fb87c1131e3c3471487c328be3a041938ddf03e626244c58f669e1b33d41b58f169aaf06b40f480151ecd23c61ac83be8f6b22241638cf521be1d743ac94710f6a23c47b3898f0f7d23c644487b519ea23c44c7c30d077d23c644487b5037a441c86f875d002a07a40e485770aea071c1f38cf523a21efc12b867d1fee0efc185945f11e2263c1b58e571c520c9c0fb898a931f39047548d571e1a07dc268898e91e33c541b58e7c8f6b15d444482c719ea1e4c3ee90df11e218ec3da8683288e5134a3748f199ea1e4c3ee826904e2191c478547393aa51cc4e38495138151ce24d848f139d27564f089c5090a275290cc515243151c62ba81ab035e51c43da8268a8e306ac00e800b28df0534190546d99ea3c5aa35c36b1cfd517e788836b1ced511640a88c2911333d4444857523a2441ca2f488999ea437c3c987dd0f8618ec8e88889288a251c88382c9129951a6252858ca8cf17940e75465872a2942a31c24d1bbd517e1df945d87ea0d9a8acccf521be14043c987dd23a222243e18c3f22b1399632382349c4f0b2476a4cf5a8be517473283bb220e0de437d837b0f261f7477a827528a639841938e2725ca0a0467a546186d639baa22c5010f2615d461f9444a8bf39941dd910706f21bec1bd87930fba514ca27545d9cca0eeca2e8ea6987f15d43978c3f211d513e7488e9d06d63952a22d44f00365112a2ec37b220e28eca2f945d1cca0eec1bd837921be1d643c987dd220e2544539894d20de514ca13814f044e29bc0a18d34a8bf0dec88382a314755176883837914a1516e1738d6ca8b337c4654824b1c39515e1b58d989ccb39941bd87930fba514ca2ac2271b313dc67d086471ee215729c4d3890edd514e3238230a8a3076471f544f8aea1e4c874872f28a21ef26e7c1f91b9d39961bd910723a2) (q (ReplayFast.packedGroup 6 0x57eaaffc3d32bf557f62b383d30c1647d2afdc5190ace134a8fac52323e954a636f87bca02f546480b9528a77715ac9dd55f98ad641caafbc7310e3e16f2afac4ab23fd1f9e3f38804a3eb134c44f8f7f0c5e23e48fa55f38c96107aaf8c2c30765554e155955290f70fac43d55ef8c16548aaf6c59f0d6d57ae43183b29fd314a47f455e989ea479aaa7c29f07612c463848b10a8531264157954ea58b14a4a0195a6900712641e994288ff3200c3fc4771916621f43b892c50809579e43183b08fe71ab425593830fe61632af2c3d10e025412821c1432085578e2ea8624ab470d3c0de95a2aad715acab54aeb854a0ab457555e185620ecaaefc7070f4d039e0738020abbb1d743f044639116118aaedc7470a4e217c431884f116642b419591d705d205b2aecc60b09221b6aaebc793114d039e61d81df00ee039c9bbc3ef00c521369bb884c8b73224444f45a78b4e16e439c55d5825611a409055d38b4219e411b826a82cb00440ef816518f20d2aae8c6790bca09aaae7c0412af94c062cf9300ab9b37f476682e51a95572e2fe8220ab9316942d68626ab33167cacc4f018b4a16b43124ef784363f3c1114b118e0e2c42624c5ad079a16cc1e78c4899833c0466084291ded571e2d385af0c4d4ae628c92b8ab8b0d241a0875b05bd570e1fa83c6a59f012496755c18e8a4e32adfc3e107be3ecc01e85d9044556f637087d8ab7701c461755b9810630baadbcdcf07bd44fe89f8108ab6b08dc2d085a90c4d56ce18595b1808a074aad7c0452b015136a26831aab5b16842d1879cab5704d416f55a983c6079402f8600ab4f14a47f492230a89435e82f90d6ab4b028c11b53cb8b464f2aad1c07703be086aad0c1ab035e099a907c733241d567e111821b0bee3db2a88d511122156760de827085eb04d417a82dcab3717840e955998b521a22acbc5010a060d12acac5a10b621ce2ac9c05300f523ce1cf88f295b71d1c3a28adaab2316842d88736a8371a8ca0d558f867e0b82ac6c3410692057c16f5561843a5584111558b8ebe1f7aac4c6f92ac5561e2ee85df09cd2cee28c852316755616208847d0d4646dc3e8558388fa50f2ac0c5e103a955fe04c80caaafb17940e947cd8e8a1f32abdc4af08e555e63a388b310a6475c1958701058e0c72abbc3b91b7155d63c987c2aae73c2c1dd8dcca44318442b383d324414b1e9638222aae308ec6bd556f873e0efaab6c399122d55ae3c693ba838f071c13855698cda16f2963d2c700f90ef61ac83bca50b147c2c288bb116642b494255678f16245aab2c3d31e6d3e0624783d31f02160aab1c5e50e71558602b81eaaabf123c48b53e98b424fa2aaec22706e9556e2f287c4aab30d0c3b45557855a0e2c34e955587561b6c4738864aaa70e4c8809228aa9f1a74aa7922d0db1554615687450d360e4ca71522589321a74aa7922d2449553e34e932eaa9b448c1d7554b85be0d2aaa4c6570f49551e1c69545a2025462a95c5270edd2cae20883eb2a552c3e30c861f21452c2e58787090e0e2c2a587cb0f0e1a2caaaa1c2330b420752a9fc3cd099214426abd53f08fa2a3a618cd570c2230c2aa0c0bb017e0082a9fc47b091e2ab2910c519244153567028ea71e065354662553d9df23c1c2148cc4aa770f4c3088f38aa7331ec79681ff1c2954de0d881ad068d54d64b38969004154ce4a8894d0041226e44d84048ed31da42768770aa63417ca8c552f8fa243949975221a4421dc2a96c32306321be4170503b871a40ea9dbc193032a153c9db552b8e8a1e3c34c92b0aa530ae41d5503b8e8a159c383903aa24315ac1e99120a71b149c0a1938c903b050c40e5527895a163c27f850308e252c62ac818e89ab159c26a4fa5835a52c274bc24d1f4939de3a38e968d971b2c73b541b8e8a506a9e7c56b279d54962939144a083145c820525d8a4e4972865c51d219540062939000903b145c40e530f8a4e4c3aa81c35f2a0553ae1ac94ea91e30ddc47850d78e9a435a90cc56124314ec611d93b0aa47149c8b355218a4e492a946c52b2519547e1bc950a86e3178c1b8547d8f16416aa34c56f28d1107620e947c99eb026467a551d813a08ba960c52d22954a960b192c0836f146c95241a3834606da460c02f118115162948544a7b306749ec53ad862e4eb2a8dc571247554663c7838d24a1545e02e8f94aa2b1a64a1287cea82711d423983ef2825544e2c0849b117a544647386dcaa1f1d743ac90a320de1f72235c48307d6116a04fc55d013e11aa892c745224a404a486c41112192466208856b123149060389240a9231044a4852bd8f1e4af2a86c38b072a26caa85c7270f7d26bea8589a70e0e26baa85c70d0e122772a84c1e7068d541e25a844aa0871c4482155058a5215b48474def8e0e3d326eac377078d312635a8476931f156c3e1498b931e278245ac98b1bde22d46ea81fb1891540e3118220aa030dec1e354ff801a006c06380cf02ab12d40aa54fda9f639ac1248e54a9f708ec1218ea2a9f3129c0aac3cb079e0552a7bc4af29e553d61e583cf0aee19ec2284cb7996e330c11f8caea9e70f3c1e6931a9c6b19f41be87be9bdf262c62e8def03e238d2a78c52b09c153be0a18968a9db058c1a454eb837a088a4e9c9d3139a0f4c4ef501b8e8a406a071c0e3083a11c231ed48b0d12) (ReplayFast.packedGroup 6 0x3fdab95c5610ac62a7ab94c37b0f7d5336a6681a2a713147c9c4560f8e121d1cb0757278e12583ab92d045279d5116a228106a04f409c7f45723ab3609b40e64f2d922642349a34c7b9d7239140fb81f503de3cb463d8e152e4300ecb8fc5db03a55c760ec83951c895c6e26684c702a548e63dd9238ae331be416d510d8aea509c88687bcab630c5cad85717809a008c07980749e2b027411b4ca580a601f427bc00701dd13be78a8ca4881713bc27b840aae2b0de48b84e3983b20b2471c5531aa6247b2b7ec88b20be5bf299ec39f0ebe14ac99e57138d5a4b6aaf4d05f11161a8caf487caae23003c0f3570f8e7e53c439c554385f2094cb7c82df002e550ab86c30d2af95c2e0fe94949bff379c6ff81f71ba134ae69582e91c053c56b858f15048e332ab85c24d049232e2652ce0f194a3c52985c60126155c263c99082ae0f1d3419757058c9208c2a85c37d2a155c0e2ba87930f7904ce099814aae03131c265873ea483127c920569f893a5a7a824c38f209137e66fc8364adff1d7c3f056fd88c2117c27a9274aa4f03a4a93819b0a96153c23896fb8a1a063aa71c6a307260aaca7156f5866e5bd2b7cc009000e094c11985b105bd5bde20083d4adeb081c0f156f385b20b6c00885ab03d55bc61af83c6addf0e44880947c8b731a542dc56ed896e486ab75c6411fc9576e0ac95db07594f1628f93c4add341dcb2b56ab8aca4772ad2c5652d513e7e394852b1f3d5176a2e8364aa4f066ca9354638a46518a9ccc51527313f6e28a96aa9677147c59d44d58a2e1352325c64b2b493f6619f8fd91fb608da92bc57524ad1ed6ae487b4a74b14949d24f978a4a3e5a274c01d09d1490e28b9242a46711ec91954058e9a5012a0ac15d28294c8e3af9322917f11ec45f56e78d2a1f4ab72c4170c9941d62b290752c215b8e18086f90e7d5b8639287bea8e31274a3856df82864862b6ec49d00e23202b6dc5e50e7d4e7e9cf84f2adb309b4acd8266994b092c65256d7916e4772b6ac5dd0e7d58d69d5963503a95b4e1e783cb08a15b463c587a8ad9f133426582dc8c13182490555158fa213d4a8a56cd8ea6452c3be862306c15b2e2509316ad9314ac84c52f1a5e22482b63c073238d01b6036814102d55b162f18448ad870d6c1df55e988fa57a2b60d0630b1158fe28f963ead7f3be42008f02ad7b0d3c11156bb8aca4422052c41901495ae633f844f082e5694136521d89924872b5bc2b7020d5a96b528920ad6b12842c454e5814e5392b59c56520255ac625496af882a11cab56cf7b0f515aae2b084d2ad531e3432c87a8ad4f0adc15e8a1ead4b42342c45341882a4d02b51c3fb077d47c624e807123e158be041862d116947be28f860b2cf2126c45d962f23dd5a8621f843708dd21be43788cca18b01c486246dd8cb20aec36e569f80e20422b4ec75f073e1f7a98dc415094e4c6ab4dc4af26355a6608e86f0ad2f0fb486350e18aee4382953c483254e51d2b41d68312355a5638695faad274e6c31355858ac656128ddc793284e46ecb48d09d20dd5a3e3069166ad1b1a6453f568b8f2641728c0c7932cae46043ec5665814e5992b44c68701860df4ace4b2b801600740a5449189222caab43c79322c55a167d984e6aa1f543c3ed43dd87ba139a942c56102861c349425683a1e60dd2b40cd7b03de3612b3fd02f2bc63db43de4371808e0dc2b3ec24d1b4159ee433908d28e159e624d8588acef030c4b0563f91ee58fc48056758bce0f92a98d531116d59ce14f8a4ea44713849119096ace359a41d6566fa5f6219a97ec74522fe1dbc29b92fca2ff1d148bf566d8aee030c3439632acd3147cb34566ba0c63d72b34c85f10ce58fe82f908d2c7d599e0d881ad06955996090812b01a611e422e5663a2062a6ab30ce2d0db5434e2b890d2acbf1ccc7f4565d869e4b92b2dc27d1b0959665328143157d44563999114a41f15d490756578f2644c2b2ac54d0fb5242e3c685691215594e33f8270aca30fac23d840690f7182c208887aac9f177c2ee908eac9b1c248d5564b82de45048aa5457860e0c2484b52ad8a4e1d1c9564f8f89523e3a59fd4571b5d2cf62d4868a96732ce424d8483167d2ce659e8489167159263278cb7048a092c72a50438ad2410ab23c34d078d4d8e28c9362ac8b1c1cafd51218a4644821a1c5190ad21c1c8d5834320e54b8e29192e2ac8712d40955641957a2a641e98aa6ac7f4e7c92852e7a5ce112ab1ec4b30d2558ee25a844cac7307646c2563785560422b1ac3db09cd58ce20a84a9089d58c62e381baac5f04f49c3562d85860eba87dc56921f558ae15b83aeac1b1a74b065629a26a0ecab13ca6908f629b22dcc3d30b724ba2b12d403019110ae21595e50f45588e1528a308fe71fcc35684ab0a961534237850b0fb14ba623d92e8ac43147cb08561f8a46182c1f584c5255958762b49072ac371e34aa687a6ac33418cb08458f894a163ab0bc285076158561098fc0a54f4a9c45d56138a721612b08c5650b09583e2b2938b8a3e4e2ab06c6db245a1182b03d133120557aeb0382c32bd5582e23385109fdb13847f690969b3b0aac6ce51e18ad64782488c8e7122158266d38c2f03f635eab03c60b0a4622cc3b884f5219958161d39603870236e2b00c2bf076557f625b8594abf71244afe45b98b72))) (q (ReplayFast.packedGroup 6 0x204444588bd28155fa625891feafb301c481956758f860c243de513f80e244fc86e51e9855601c406c84110212454c22e4fdd8aea1e4c8f44da180e2437415580d9227d2bfe2a692d895f3050c5224af595ea120c57f4af595f211f457a4d918c7e1ef26c7c3f507724152672c5d50dbe1a2a614c2f105b5110e2ec92b4811f069c047804d0fc5054e1138152806700cc7ee41dd809e17ac0fc81dc82a75fa46b7864f04723684bec80411b165fcc11c97e91ade193c6d097d90082361c6c597db1b2e17246728c290886110418885db0bce36446c797f7005210041eb8e85099e10840a980172005110e11c97e91ade193c6d097d90082362c6728c291a3a5fd46c78fb32cea110cbf89634afeb08e4bf48d6f0c9e3684bec80411b0e362cbed8d970b925fd4bfbc87511a236240f68207042a35f46c885eb08021b3430a57f5804a08e4bf48d6f0c9e3684bec80411b165f6c6cb85c91fba10046c882151b113396bf48d6f0c9e08e401d8da11b0e5f646c597f5041235f413e8ce5021a4bdabfac23900765fce0e697f1860a3622bf7c05500f55fb603e97eb801e031abf4c2431b315f9e6d097d8afcb00f498857e3941202ac55257e1afc2325c11d8c94afc3091c11e8d6eafbf5f7464e8da7047a3662beec23901995f6e18993aa828b1344019812f0de60ba40a24da19b42092c1228d869b43364c11e8da0afb3326464d823f192d5f5e038849f0c160ec4431887d215a102e20590dcafab0e2c84057d39f4e1392be8d0ff2c415f3e48a886921f9465e0ac9196af9b174c1eb9315a62a068abe5c3eb246101ae02d80ee800701ac00157c98c9e52baa18c04928615f1e1bd88a6af8b4a942ad929aaccb0fe4288442d87d61044b32842caf870fac2438460a4631a8c91857c18d465efe3c787cea2731d4c89c57bd8ea65da43be57bb855659eeb3d83b0ac3358641d74bf38d8a1b345f957b98f2a49da93ad4750d4622dc445905f24ea11aa21ac575098e138c39294850f7a011c21a9310a6c34d84a2152358e0e48d2bdbc19f1f25478e2b685290e5a5414bd091e2af6b067c82a57b38efa1e049688360af6344d40b456c98e5a5b22bd7c03700fa003c06457ad9e1a49a2bd5c19d20414a86950813d02d15ea60a39096af4f15d42ae57a58c9e5b42bb9c6950f9d5a7e1e99650a53347c4b4f8157253159aeb359772af47191420f55e7a15a579a409c81310cd5e862ec877caf3f167c2f8873f0ef952ce2b1847d29655e761cc87ccaf3702ac64d524f8732493abccc4690d715a4e2ed9692ab631794ad856558ea659547c94341836206b41a056f7946a0e6417b8a369d0b1714b7b4e499d0a0a2472443f787261a8c3a283f6abbb0794a6195dcaf2f3c8473f828b1c8543de2b4870721ed5e562479346af274ebc1338a3caf230e2caa75191a322161295cc70d2571597e1bc87332cbe47fca8287bf02925e3e2ef843907c55e3639392aaaf17004c00c80eeac1b132c16f49af81b258324d6c9af13594ece200949a96532ca46b853b1848a376259ec59f16792ca66c3824119312c36ac8923e96172c2c59a8b290e222c324d6c9db135a1c444f64e0f9f06119420f4de9a7360f94295862c9bbf377c9d993b11cad377e6f48e0f047e377aa55c52b0aea5d8a8d3c0e928d93bae00482e09a97352c8d38eea9bfb37f41738ecca6db19d49b6482f804e52ac4178f5486c70d8cad457898b9a0934a4a50778ae241dabc3c88b20be479c27a87caaf0b0d543ab8344af07148486a458f8ade163abbfd173207340e49e757578a5a0d6c2b883792a3e1c9cbab976290b70e6442d977e9ef73deca1e51a58a3e1d148d2578186f60efabbfc78d2ab95df675c83b51d4d413e3c5904ea9671a8c20894b2a1af435c45b577b8cfa542a924c51f24915de6b3783aea5f713b497d577787265dd62b291598a424562bb9c38d07595dc68488867211a4fda83bd0772a355dbe3c59050aedb45ccbb5c9232b7b21a4848406180c2079a83bc7930ea656f483b87bcaed340ac3cc92d8aecf1594290966f219d5d963a393c4a46f147c91b9518aec71f043bf87810be64652bb0c74520a55b0629096c107595b1687491eaa4ff12c433d85710f861efc93f85572d895d7e35192b0aebb19dc2de52a78a3a0fac953575b9f7a488abacc56d1f7a569a819c14320655d5e39597558baa1dfaa04c7530fbd3b6e2fb8fbe9c2317641f246c388460ffc1ea44a38d86115c2514da3847208ba1b1c33b06c533a633f844c99cf0bac4354ce399c6368ca048ce899c7338c14282931afd338e673827f19c537d612b94d29a5b3b6c6968e1105d237d276dcedb1a8e0b9c6ac4edb85d60b9476d57539b4e33ac07a8c9caea31b14a5f574f9a6207bc6a1574d8d8652fa168c77b0c5906e637982d08063174417580310371533601494cd00e95d2e2e381b8ae93058cb7f97478ab6065aba2c5d90c55437629290dcae8703c403895b8ae830e8417b573f82f6063a819d03309a9549e2569526967f2cfc6de573d876a0d92439c4d10de621cab9dc33105b15ce66aa82e51da95cde0f881fb1c6d5cd669382e51b5d5cce7098d5b05ca3b72b98cc7508023c623b9c5d70ee61ce2b97c011002e03bab96d2e50bfa4e8435c86b722ca16848514a1d8da2100c50e55998d8e1b347a74ff7ab32) (q (ReplayFast.packedGroup 6 0x54a2926c52b2499453e290938ea287453c8a155e98cfe1bb29f9d3f303a55236a468d4eaa530d6c1e35425943e54a4192942503323e1cb1c55298742293c1c38a1f03b21d3481b891d10a646f2a12ca1f035a07641ca8e3f1c8a0ed4721535b84364d6c111539f81d21ae29b9c0e9218d2be65278af90d02291c8b98921211a4bce2909679147d47961569842961314841d6885f10c6219c82f90ad211a4e7c0b64af996121a045268a471492293c33d84b515f2292c28f86f10c0a447a57cc943128a15dc57c8727210b44c43ca890725dd2be68f28af906aa421257ccd9115f250928f2ca4f147228ec85ac39722d53dde31186f096131a045268b09148e25144a18a4b1492293c52090b514721c9c2908f77148603a425791e525e6140c286850f218e11c43be854b0aae54a2979c18f032a153c2ad87c106f20e928f2c72702c60d44bdc818f0efe153c48350b5949e158c2908f77148642d451d8397216a28ec8b5c74d309240da85ac0e90a42058c8d3818f147a05d485a4f77ab0622dc3c795e896131a045238a4f1482147c3a285630f1e0e6448b8a13891e28fa507c78f2ec11a065268a130d02461c5248b09033640c451f85710b22144c5258a0f149d2c260cd9031147e549c8c393d91f9628f45208a4b149248b45214a0f8c164dca4cec91f11224ba2495c60b22fd1a065268a130d0215c44ce8a3d27b20674bd5892b147e41542898a0f270629145218a4f02b213142bd83eb260640da507c9f5147e292c99f8a48933b27d451f8999871e265e155981492571d343a38b088d0340c40ce8a3d2a360564979892b143e46fc50789f5147e31bcb5398130d020e44527492ba90a0f2c3928a3d0a5a546c2b8916b06ba40448f292bf28d23ddc4ce8999125661744cb516ba90a138c02383cb0e4a14b4a8d857116563ddc988916aa5e70564818819d147a546c4fa8a3f148a149403890dd103e18bc97982c3149212c42558a412d3e290a979c9f5147e01c45228c6325e63a9c041835d303d284e5098a3aa5e7350cbd68c629eef52143928f9f1eee10e430d92f29eef52143928f9f08721df47bb87bcb0cb1c943e05863a26a4372c30c8692be1617616183912a2a41fa509ca4d14266172b3fc7932cfd617e3059556b0bb46e4527585b8a5a45bac2ccfa31f7a01eaa12c14f1aa923fe1f584850d325094935440b80e2182c24f90cd11fe24043178fff081561566138d5506a6020abdcc71f2f71422e155954696071a6c75a4a158d723b22509ca4d142628f40ce839d20aa285457c814f0732357250ac3792c8d284e58183a7142a066cc2c8a1305566154296916f2115616650a819b13ea0aacaa3878f072628fc525951b08f212ac52180d92f95615e29698538eae188c1ab8784942b2c0c0b19853147e40c42b8985521a64e0c6528c2f00e2440c50a5853831e05f41179852b0ab440c58358539b324ede67582771b4d2c0e58193b72eda28f29dbc19d073a4eda75ac3931d695e6623386b89d6b1e3cc214b038d361afc3e48eb508f2546cc298a3d2aa228fc24f8485142a549c5814eb58d361afc3e49853147a0e4c1568da7030e3cbcbcc8eb4b0a715c40ce85932f32372ac28c38b1e2d613e2ac8448b09b001c0ea584b833a4152c24d3811ec548260ac87472a464824a9055d983f254827b1c1591ec548b61f5847b055a1a74aec922d23cd611e3968fe8aa2b417c4458699091a54523f2c7e5015d61162b784a50b25610e88087cea13f00fc84f814ca9c71d14a71584189561652216d65100ca10b2c1fc19b2dd960f63c5983b8e9a0e6c919582d8efe4afcc1650bf8a4a42fac1cc3a32b1560de45288992bfd57b631d95ed259160d69f193aa9b4305646d05833835a06ac10e583181b244fa985cfc32615226e28b83d308f60fac44d582f803e00340a595a6b05b47fc7f495050bb2011c90384b10c514f4626693d0b0570844a5c536b8aee4daac14c7550c2e1e12c13c31328cd4f2e0ac88f4986f315c62181ef186d3d964278f649b2315d426394850e4a138c3bf900d079617640238b2b0eaa1d4409985bd232a36427e6c7951f9a4f2ac12c5ab0ec20b7c1a2582383320f12948c0392521608604a8f5298cf01cc63351cd8aea14ac39291ccb03f133c57c4e8580523a12c0ec7332e05606e1cf958b0d524c8ac0ccb050255605e1cf8348a2a714ac3c2446180e20fac06c84870212454c230581582b2604eaf390dcb02338f40fe8e2ea6871d4ca0493430fb5603e7188cfd0512395ac06c05d032d22fe1e988beb017530cad4855325b15fee0ec97faaffb0764bfe5809866e530a965c03902a11a0650f85712a364b6c3c9875330121ddc371902f0f7a4b2c3408628b01340c4a8d91bf23a20ee429687530efa1c8c39381cf06c20cdc45a52cb8ae214b43de877d0dbe15c429687bd25961df2409c81307512be657c8a38b00f14848a2c15922894936a4287250aea373c9264e3ba7be0b6471d5805861a0d9a2ffc1e5298617fc3ef58038d221ba2c00c1e529861d748f557ff832a064c287855b1acd3e1e0f294c103c616b40028f86affb0b24bfdc3951c755fe6399857509ce5a149888eeb06415fde1dc82f6afeb125c98b57f3a892519c3df4d63833e358aa18d46728620732bf8c1992549502e290806f054e122c06c8109101a) (ReplayFast.packedGroup 6 0x3064241892707165eea60dce7f1d6608fc78f4c198906306c4b085b3003608dc1e58155096a303c1c18c191499306e2d9801b046e0f2c3cf8961096a303c4a283831833089c73a4c1790b230461c5955c981f12d40618ce8936b11ec20883eb25c111760f5847b08220fac97489b508b9302623d841107d622dc461888b10d24ba4b0b845c980f0fac23d84112ebd27c63a289bf8f1e147cab649b98b6616b435b97c4936b0a4c14282911c4526ce0cd963c8d2712dc0cd8692934f1d1491949a18a8a4eb4a82498787465d2240bc7a7208a468a3efc44b08921a1c06347c9879600341e7801b0ade430c258852925ce112433f80c6851b036422f4151874645940b1974680cf259400685b3003600544da87c901e2205c03389a1091605444df8565046e03bc3ef8987074601f414649878fbe471c4d947df80e226e20a8c9f10f92205c4d0898702a21d4c078800d002a01f44b2848b0b6616b44d381eb2a06130435b87df1e360edc6e249a786be1d4c2db801f073e5a741a293a105be4d4417e92be82a31d4ca9f852b01e2003400a807d12ca0f2c2db801f003616944c680ef18220d541ad877905c2074c0a880d91812301c60b8c0f18360b9c26889a69823036460849878f9203c4006801500fa205c4b289a109161d4c2d9801b0b5a169428189871da61e1479686290dc608dc07781e7131a311c60c8c50931b01c4037898c9e5b205c3a989871da6140c3c285b30b5a188c35b4ed382ae1f244b289a109160d7cc3f9329013626324c3c3a10fbd019e40b89b500ce256240bced3102e261c4c0835b079652141bc9867073a0efa769c9a10aca25943e489850916003400f801b002a4bc4a9987c9130a261c078800d002a0e7403e895d00e24d324d2c5211f0126864f88970902f25944da89f10f922614769800d003e62140a589710916007c2db82df23ba4bc445c9045102e2694c3589a0902f0f2c7969073102e36ea769c9f112e226147698980b0d31d341cb8f629da725943e489f1310a0f2ca4289490916477445b905f29de3b4c27c924e9da7477445d90ad0a4205b26ddc00d003e006c00a95348f931f244c28987124e36ec4a4835b1c070e84c114dbb930e0b8c00f85b705be00340a58dbb1da653bc7014ed38ea616dc2d28355073e441cc3483449c07007c2db82e305be003400d80152a660b246a44dbb8ea60f2c29584e10a9a359a6d8c2c91da134ae7018ed305ce34aa4c3c9b512b11f264da87c912b123d645b95828f93249c3e485ad0b661af44b286a3073206646d888f502b2261a6d8c39d1b7523d60cc86a311ea36c24c3c00d003e006c00a953291eb003400f801b002a0d7c1ad953307321d34927891d10a63d8c47a8986a5e34bc481b588592e261fe2b2987ea80b156c3de49f1936a25640ce8965136a256490d84790a5a4084c42800d003e006c00a93d92f5a27c4a998985280a2572c42c9b512b225842b7819d1f25620634c891893e31e3c3c689f0a2d70e348b5587f8ac25deac36c753310a61b2be0c00d003e006c00a95332a6a249c4b0895d1e4f056428d90dd00e20f4c40f862f2ca126d679389b512c95b8e0378c74ac5714b4861530582b24c1481b516b8f1e1a643e749b5801a007c00d8015136a2604bbd8985071a5f044908923310e21a429690312f5a066ca99892722d66174b1589492dc625e24dad87f0f1a26d4c40816330e6275cbbb89deb103003400f801b002a62024dac52d30fa5eb44ef9051136961fe3c6800d003e006c00a898530fe14b4bd690512a6561fe1c6878d310e2484a49577b8796003400f801b002a54d4a428980902f1c0440b4f27aef63c9c006801f00360054a9989811f4b0e8c8e84f27aef63c9cc3f98871226587438088670f1a61dc3a9800d0b6616dc00f801b0b5a169400a95331292058c1d1835106923e9484892bf12f1621e8468f5d12e15deec3f83891e4e419c4b856e3aef62512793c75330da62144c087530a5a5b8c006801f00360054a99875330da61fc1e583890a36433c4308863208a42b4b0e939109a2370c0c28f26b10b47440c29030b0ff61fc4b4588385920e24767588192e25d9ca99587f8ea614acb71953f079652141d3800d003e62040a5838130fe1382c40c52b0ea61cb4808928d211e13948cf987f8a9a36e40c287dab0fb0f2c006801f0a8a5414c3dc72d029561e68a587012c3961de28d9042b0eb1b14b6858738a561d5ca9f5871a6c61c1c48588f8a46b147c91a53618e8a4d82c37c3772b39380e7698d5305ca380ac36c52d2a7d61ae1ce81632f095c8610b9720b0d31cfc80f43c187420f02c33c01f0b6e0b841ad800d06f21c9c0a6831cb0930664c0fc39d078954a60cc9528984301cc61057ad8eae5b8e0b1953ead4f154c288519d8a3a4672657cda703ee3612651cca3195e090c6615445a88a160a4c7c54f131d5a7e2ba908eaad319e4ab45639808a0c440e654438b86100401954198a5a1df248cc3eb07a624629ebc5e52dc54d16109970c9e5b15947969344a407145c90184d4a4a35c343be524d812a50647b444f7800a13da8b0c3eb07a61044b28916108b9489e1f593d72ca141863c7925120c2510a43cd24d079652123f6c2c91b5d13eeb0884ed244d10b62bd847b07d613142b383d30fda229427d888710f22244216552986f2))))) (q (q (q (ReplayFast.packedGroup 6 0x27ae4f689eb1bfd27b6c088dd093d707bc0f98ea093d3516c69749e78b424e124f1d51d13c527962e6949893c7064c0be822e93c3058cae249df93be360c13c8d7c93bf09fc1398d9493bb28840ec8a5093b70e4c82749d9a7be0b646d649d783ca5fea4eac4b71b89274e28c84c50af60facc1b49d18a0247aa15ac60d056a1b6a47fc88f123a23fa452c74702b22292270d08f062e13824e7c199078d1f4635183930fa1272e0cf96ec931b263403989329393263449449c78ade066c7c949c5a15a4e424e1c5212092418ca1c49c1adfa5b5a47ac51d25d2222c47a49bf8ac610448db97870f9622dc27685829373183c8aa49658796003400f852b0ae6423cc3d87678ae653c20aac39b229d019e033815512f9059e0cf8fca82ab059c033896502aa1d9c4bc84891372260428f85650b0622e482296bb129225e445d88b32d5225144df834d06ee1e344e189c5128206f4191870113821e8c32786572cee56724e2c4df12b9270e28f8979130215942c188bb116622e482296a9128a5aec4a489bf027a270c4a0860d270d270e1a68377037a591c0cc89c1801a3c0496349bf86ee00342db801f00360054a99968f12820d640de91fd289926e624489b9116e47b24dcd05f0f925d044c247c98f1e4a0a3b3c97102aa25e40aa816712ca003400f801b002a1f24293953513de4f644c083cb2a0a1c044c287452526247445989b70ecd1f260aa806712ca1f244b083cb1e0225744db91568f93003400a8f0112ba26dc2428f4109663cf449341558f9205544b8499b87960f3c2b9950693170d341df415582ce003400a898b0ac615940aa89611302249ca7a94ff12ba01f41bd91a2931725940b3898b124e122c2d9801b002a036411b80ef133627c44c2499b874233e468a82751a05262e006801f003600544c587430e8e1d14a998985073e1f6c2ad97f0931725744c58985090651d445c90452e820e84c1189812d764e241fd86111281262e24183eb131505562b1856512c205544c0498b8e8a1e3c4df86a30a6a4ac249ec2270ec91f260b3806712ca16dc2d287c9033e3f2c8ea84b721a641542a785950e6e140c4b0819f127a270c4ee93d920da06443c689df162a0e1c919493d92ba0f2c23d83d31e6a1c1c4c047c9801a005403e87c902ce24f40ce800d002a01f41e5801f003641544ae9535124e0f4c0388c2c927b270449a819d2b751f7e1a6956e8ecb076414e8e228d670e24833445d837a087a22cc3cb001a007c2ba84e113d6423a1b6c38d1611059e033897d12ca019c4ac845d127a266c0b3897906da262c4ea955686db25e42ba91ef12b9059e49e845d06da51cc25c895913962cec0338f0112ca15ec1e58459138e27844ec89cf07d613149a38561245e0f4c7c088b711763ccc3b2887d114a059c2034459927a11741b689591396259422c869d00ce51cc25c8f010d66182c9d08f3e8d6751cc25c89c5138627049a388b71116259499785b3003616b400a82370d6e0e2c7248f29074607aa22cd473097225941e585b30b5a1acc7a28f370d32274a1b6cdbb12b2117449e896506da27144e489c686db131449e895908ba266c4e58b3b00ce3c044b289d10ac2120c2c188b7117a239c3ef897920be54644b285770af60f2c1e785b30b6e007c00d860b13ae114422480c3022226144a2811d04661e4c15c89b9243a311c72d8d0105c205d422c8e9506da151a4ebc64f055a544a3efc577079600341e7801b09821f7a4e8c93d12e1272e033896513c6279c4ed89c9891244449a3499b80ce25f42db85a5127a019c4ac845d13361cdc78089c9131627946f789d6939316dc2d2893d12ca019c4ac845d1336272439b8f01079612244e889cb13ba182c9a38f391e9a22ec26889ad10fa35a48ce8f1d07960c1cb5f49d192ca019c4ac845d127a266c4e484891676159488885829393271c4f389e113d2276424193470e0e242e48588b8933725944cd89c713c227a424190ff2855266e033896507960f3c5fb89e3139227b4244942b0f1a159445c9045279e1ea4b5489d10c9e266c2b996d30892030c2604bf780ce3c044b2897112ba26dc2418f4123de15cc25c493d80ce11744b283cb001a007c49e8bf70a8a54140a5830f062a3bb25fbcbf712fa26dc4c089690e0e5564b0e4bf792fa3c042bd800d003e006c00a879322ca25744db953307d62fdc769c159255927be1e5800d003e1514a8289eb8e66052a49ec06708ba256449e89eb2206279a49ec95900ce259449e89ef139b5dac8b5493d92b211742d985ad0d66019c78089651da6019c780800d002a27343058dc7033624f479ec07d00e2320a769c6991da6066c6e54ed38d3250041c6893305865512623c4852209306670e8cd704823a2a22ec95900ce259422e895d1da625f43e48961188e30644c24c478f923cf43c99165188e5f0279ec961124e0f2c00a8f3d0a8a5414c179269062a468e0388c749e7b26044be83cb0b6e16944b4873727993cb61e591ff1e6e0f4c4b44ed3879616dc2d284b723fe25f44b4918713021cdc3838f471e7a58741fe955899d30e3487b4c5183363f2a623c3cb2a0a1cccc174c198f1e0e344d3445d92ba25c460c896512b2019c4be851d2b0622dc82f9519130a222c97486952922034c2d9801b0b5a00544c3823708b930664b2895912e2) (q (ReplayFast.packedGroup 6 0x2e7c5c883092976531c1418b9486331f8c18c85f7172607f45eb4b4f969e07f40fd8b54969f2d241008b9a86331f8c0f68b6500962ecca5e81e516a22d3c19b8fd906312d465a88283173d2d460fd828316b12d3e5ca81fb16a11f8e5b08b8300962ecc5b08b7903da2df43f18b4f16ae2d6c129824b1f4e4eb45a947e396fa012c5d98b6116f22d1c0f682010fc6094c1828fa7179e2f2c5e3824b28b51f8e0158bd917ba2f0c5eb82f31db62dec5dd8b6917aa06a40978089009a0f2426887e310da23025bec313061a2f0a5a2c28516892dee2638fb096f306bc26584c90c8217842de4b618bee2d841008bc9060a2f5a5b0d47303da012c5d9859f0076074426484cd035e015c010809d04a62da40f6804b1766167c01d81d104a62d941428bda968f2d940258bb3035e0b8c26484cd16fe2de45be85f716f608045a3803b00ae008404e8b6096fb0b8c0258bb316f22d945bf81ed17062d1c1008b7b1db62d861428b6096f307b40d784cb0992131c5a68b73048e07f40fd8b7b168e3b6c2fb947b16c22de404480f50ba606ec415880701662df45b8c64122912d965c0804b17664e9c5b24b6783de52425b2cb71178a08e45e68b4d00962ecc05382e3098e2e9c12d8b6517222d9c5d28bcb011203d42fe886b0d7620ac007880703ce02cc21084292b7e2f1a5b2c64706124bc45c68baf16ca2eb404480f519ce20ac40380b3084210a45d5932d000e08da996c4c707c14bc62fe86bb001e4e840f34ba78472191c0d782e3099613245e18b93174e09c42fe932b0b7a2ea45eb8b6b0bbe0c845ee882b17aa0ccc43a944303ca08345a74b7184fa2dc25f4c20730112f365f4830517992fa60258bb317a62f0a5f3c23928a52f962ed85bc97a7094ca294bcd80962ecc32381af099613245e685fd0b7a0724a294bcd80962ecc9d38b7104fa2e9a5becb7d08522de25e2c04b28a62eca5c5c24717252e1e26584c92671069e10e89eb143d012e025827304ea2fa40d38bb096db0be41788b9096d758c40dd85d117e92d36016802b16e5170e2e385c317411fa62e086608c2b1094978404b80962f02116cbcf09a22f1a0d3c4cb099a563a025cb8104f2012c1b5827704e61852025c12f045a00b41b5823d05c6012c5e28bd306122f9c2e881bb104a210c0dc832504ee2daa025c12f045a00b411e82e317162d34a4e827710562e1c403823d0116069c26383373012522c1069213168a001402580ff0fd202cc1e4842107c22db25c3cb87030e2d9a5a6c5fd03da07ecc0494bd16992e2e5c5818704ee2dba5d4c4cb09924cb25c1c20929792dae5b592e517c918565d48b65030e2e0a116c61529e206b411e82e3099613242638279045a09dca798b7517862f345b3812f062617f4a4f92e5179e071410581bd064a16f45e481b90c76170c4238bcb28b62374366866128762f1aa79c305040e2f6ca4f8b68a9e318541b58b91172a0cdc13c8277173e4b945b1549183ee2e6a30ad4910c2a0c141398ba6a92309cc5c6548b8bfa59747df5473969a0c145a7545b814e15241e8855108a2131c2688afd08522f2a9d6c0a70a920f442a88451098e2d5c9d68b468c2b09cc5d2459790ea236c46885970c2950ee21092cea853044cac95419842a5c7aa00c5c703e617ac30a53cd823609aa9e3c5d50dca18a2995c5f126554eb6268842915f94e861a781eaa657132c26485d526554e1e31d86b6a6a7013407c8074a68b00fcb8d532989fa157272bc573089d37867588cb9048a395a65bd649196e08f47354cb3ac923a8a653cca7048e092c11e8de0994f327c653823b1965327e11f8249193d4c4e123824b17394bf67d995b1211d1ad62cf85a10d694bc62138beca1e3145c8784f3789265592669ccd319a23cdc2138f3a99a7334c7a1842519ad334e211842919a5204e4099636905f17b441752e98ade15c4a4552e18046040403a52c5867e5bca956c3fd1a014a0e2c485652d592ca6bf08b28a4af0f7c97f97a0a44b1abc96d49bd8e0e57fa49cc939137a0abc4984939855a0aac49c43d788020f5a035c095022211a40354a1d820a287290ec199287521ce1748872a3fb06b4b9651f18a3e4bf28e3c52523e1460679a91809cb70abc72d4d01806a34024c6c5272721173e0f6898c828b173c0a2489b8ace226a8dbc5632fe9468e1d097fea33b00d4be651538a525d62882cf352dd11b0e2e586c2a1cb091cb8549a58ac626921ecc5d307b143163a9941899cb18ec6724c29866230a2827c219010500ce2e78032a00f0be4b7c47738dea1dca7e1c5712705312662480669f3f00ec9a2488984c622227c0c0a32be53d562b98f9e9e7f53cc0334f3da9ee019a79ad4f900cd3cce15582a114791dc629187709e53148c8624f0182b255e2750c52524ad3a56292964a9cb703649124e498ae658d2036c51b00d938f629393529c470364a144d578afe355a710c0c32ca537fe28e9678914f15c44534def8ada4b121ecc03507b11f2e3e58dd1a1ca5f0a6ddc1eb00be3f0a6cac59f0b561d5430d91530e7d360e01b92f69afb0854b864d15b04e5f4a680c5d3278e068a64ac5cd1ea9311e17e813918f1310e8038f82985b09241258c9497ef07d461b4b3b85ca0ba47104b15a6263b2a4f6c9ed188638bc1008e3c93db27b40fa81f718d927b662b81f91d41) (ReplayFast.packedGroup 6 0x2b3c4bf89810f0e2a242ab854d2d3a17f49918b690e76558c2f185d70bba2dac7b995ab002200245a88ac515322db422491ef159612d496381e696db1e4c4698b690e7615343cc85570f0e2a245ac8b5d0ebe2b3cab1897f13025634b4e85fd2646178c2eb85dd16d656ac54c8b51158a3dcc0048017154e123c5b68efb1982032408e83c496db1a543058acb0d5a23d45594b6b959e0d14281815f1fda052ca018fbd08a22a9c54c8cc10c22088c51a4b698f26234c5678b5d0ebe2d643f1854d16d20d14281815f283a053c5b28abc96d31e4c4bf8b5d13021e1c544875f16b21e64ac6969d0bfa4c8c3f188d3159e1534ad58b65157a139c2f38b679c0a3c2c1758d5496cb050c3868d5291a72d743af8b590f2625fc4c0878715121f8c3cc940906aa4cf499d958d029e2af454c8ac50bfa050c9918b532f0a3dcc008800911a61c043bf8621146a020461048d38ac2050c3c9855b27323dfc45c97f111a6282a5a9c50316a6407a5b1d06f0e5244e25aec7930fc61e6416d8a7705922d6c5628b590f0e2a245ae8a0b16c342bc54c4b5d83320e546d64b5b8f261e1c9ec8a8896b31e4c3c383a115112d5e2ec85d7211d0c661b2831895fb058c1a58197068a0d4ca4f4adfa7ca3b52482c55b0a9a14ac80687850be224124f3cecf07763b5a4c4c73b07022c2c6ac47e38f26298a3c3c7930f0e1f8c531486b890a617a423c3892c592116aa687a88fc71e1c42287e32ece29723f1c7870fc62942422c7e30f260e9c1c088450ec62bf2422c78714c214b42a68f930ea61f8c3c983a70702154c1c58f17131206140c388468f0f1e4c1d3838107163c5c56f8793074e0e0443587870fc61d4c2a987d5108a06840c3852d108f211c7908d130526390a423c6011b7521163ea8793074e0e04423838b10d61e1c4f387e306c22d5c3a987891dba0eb44309045033621143d3870105d22d646ad852b029d21162b2884514e12d663be8215272d2b7e435818515bd2d5e4f38793074e0e041c5879905b60cc478b4b558ea614b49608b538bae1e1256cc2c915b11e1e1c58793074e0e04776878706c92d462948fec969f562c0b1855b032e1d7ca8b814e969b17ec1f948d78ab6058c46b819696931d7c3cc854d11ae3dccad5972f169214b4b53958b08ce163246bc75f11ad2d263af87990f260da4ac683451f7e3dcc2cf93010012074c6a54b4796565cca5a2d2e51c852bf61b28eec95db3eec2f2970e95d31ddc9cd8d2d03562f9256fc3a70f260e04c2849e78f260e9c1c08eec93131f5478b48d78696231ea4f958a916317849fc48738bc217746a548458592211476c486b8f265812423c793074e0e043cc87e305b629dc1c482c91dae1f5476c8dab108b0e241648ed7030e341c142829107520dbc421c85910bd1f8e3c9838b074e0e043c3c79b1e2e3bb419b87d51c863c84bcb8293046e027468946c79c823aa40f781f703ea381c7888c710076506230ac4cd2c1917b6252841524fa47122e1c6572a224f3a18cc2c91d9908b63c7838d075a414c97d886683730f844f383de836b0e3451b41a586ba3bf2097c4cb099a0cc4170404b81fe02e2015cbe100962ecc015825b118900ae1168b6505c600ac0978b4d034a06e40da882d11ba2ff418c8bf30b9a131c5ff863300663a5c5f8842107be0f8492295bf0b3e00149d0821e845b0b8c015812f169a06940dc81b5105a217446e8b6500962ecc50f825b06ee08b418cc4c717fe2ff42e686c50c6600cc3308bf108423fba116c5530a0e1f6426386e917f22ffc5fe85c70bd21b1c46386330cc23f1c56f8ae920762bb20dcc12f17450696123812f00962ecc989823916ca2e7cb7585c2825f2f8409783051796012c5d98253118904be2638fb10496193c189830500962ecc12980a70aa215242288b75178e131c214822d15f900ae5b2804b17661414283802b037207d409781a516f2095c30194d316b906960dc81ef174504be09781b903ea07bc5b284c7034a2dcc5b38b91173e2d245ce947b172e172c214803311b23ea446b8ba106122e4a0d2c1b903ee07d40d28b6500962ecca39831916ee2f0c5ec8bdb05e60c3431985ed16f62eec5ee8bd50de6172426883c9116221d4460431984a60c14a698bc8825f092c097931317b20c145e5412f856608e40dc81f503de07b40258bb3098e0c645a68b7316ce2e445a48b8b05e20c245c78ba128f6175432080a70aa2131c2a48b97025e21cc268879f14061a44a83868a86332624a3941b980562ec2019c6c50c6610a4330402b83da2d940258bb305c6131c5a3802b0fc60c640198edb0bee06e4989878703f6210ca62947b064a2114435861510562dbc5f78807011203d421480b2908b0b8c5e58bed05e20c242e98bbf1ff62fea30ac4c728f60b8c2e6886b0d8a18cc41688dd0cc210a430a8beb237e2e22421cb4516b11e1e0f68edb173e170e1428b62837306bc26584c916e104be210842508522e645ce86e50c82096c7fa403386321f8c5a382e3169e210c123931317362e445b68309171e2e842e1812f0de62d4c0dc8845108e21d43c38033172e177c5a84b5383da2d4a019c03309a218443894b51898e51e2421c7e3169e0c645a3802b03da2d941718b5103fa2f241788309177a2dac5fa812f104a210c0dc8b53864a52ea5a8cb4f03da))) (q (ReplayFast.packedGroup 6 0x27448104bcd89424d2c7ad4bcb8ebe058c1a497c5293e06525e4c5ab1f9127869ef8163032a2784c128fbe978f064c4794bc58ea6064c3ed4bc385c60fec0414bbf8ae614ac8474bbd81b248c2418c5c910612eee81c903697630e5ca504bafa2223d725d6c2ad14e52eae33f8c0f018612d4710826d1f62192c72b41238dda1bc43549744807b15642a780c1095203a4225803d02452e9e0748126974b10548c946d3892a1b4a5d0c53713252e7e0cd9030973b14b4a344b9b875e217c43384fba0be423427d4ad9a15a3c0409e898c8edf581c3b74ad595b22b525ccc3b705ed2e5e6518245049a37725cac09f032d2e4e37c8c289723141c7c190aa971f0d7c968877e971b54148ef8fe8971712ac90d4b898776369a5bfc52510fa42b492c4b7d80a611a408a8b7696f71b04a5f4b798b9600bc1ea4b77813a03ba5bac7170dfd2dce2bb844e96e31df43c2835d2e012dbe0a98c9b1b2609046bb4b6d8a5614425b5c57708952da6105949e96c750dc63a4b5da83a053a5acc5570a9a51fa5aacda7076e3aca5a9c8d31b792d4678b946b1db92d263cc879b20de4d3a57ed2f7000a3da2576cd1313cf09f472149d9800a4a3a4ebc67f0186113a482c4951ef64f3a46bc2791b951f8ead88aec8f0f07841a44739800e499a2d7c52b16ae1ca43be4319ad5a160a146ca75235229c20c9c1930f0e1e4c1c083190f320a3416d907d14cd0a360c985af02ca0a341ab87390f260e0418c855b03360e8c0b18b49032d1ce63c983810f0e1e6c2ad81a10746058c46b81971ee6043c78a80092e465e4a2d7c1930f26580a146c7870326059418c879307021f8c1468a830a4225644aa87530f321e6c3c4854d20ea410c3808a810a561e0c847941f25a23eec6fe428d92b225543a987990f3615347c9852d0b1a1e1453d92d1144a46fc633419387420594a0487990e720b6c18c81930ea61f8c14685ad0b5e17f44eb933b1209275e1af93d914e25ff4517428d82ca502439c831903261e644eb835f27b20a324ebc73902ca0c640c987530fc64f64482c97112da29c4482935f156d1ce61cf81650ea60d541a0969d0f3256342fe819313ae25c48518b532f0a3dcc004801106321f8c99e8ab7036e227c4088a930ab65fc45b58f89140a1ce456049d7873e0d541a087990f264c7c99d8b5530fa1cfa3f6c4832d8d064e0b287530f32156c2ab87ed03260e7cb4e83552b1a5fc457e816316ba2dac7b9819708d2525c5038009152a01f4b6e419386321fb43cc82db03260b241d0839513ce27620c9c165074250243cc82db06321f8c4a68a7312a2275c0c986ad0e22050c4fc8a6d091648624ebca6f14e625442958b6291270b2482647ed8f121f8c18c852120861afc0b287990ab6584483a88c30e02205444983a113ae280cbf8819905b61fb453749d78a420abc94c8a9091271d4c2a9854d0a56403484b908f0efa50741af804716ae04c4426cde90c5120fe56f8dae8e73034c920431982ca1e1c52983a128120c6477a83fb06aa530c4ee8e4483271e645b582db07425024837879b0f26156c0cc921d03264c1c1e18f1522720e1405f95d086331e1c529831914be2daca32431982ca1e1c52983a128120c6452e855b072a2944bf8816306aa2d744fb8197094211a477f45e380e6470a18cc78727b2294a0b2c787109a059452993d914b9059642687e306324f64561870916a20c649ec83a1109a1e643cd87930ab64c040b28a2f051a5fc457e8163140a3dcc0cb806f0012564c78a8fbf18190a3651782db14e20b244eb41658f321e4c39c85bf0bba175c2f19563109a0c649ec8ac307421e1c3c481ed02ca2b0437886e908f21a543568aad16ba0b6c538815905921d1c1ca90d91dc243d476f8df71d2621542a18035049220fc449828c82cb1e643c987390bae213418c93d915860e843f1855b0f122d64538875f2fe22bf41a98165140a3dcc0048a9300fa182c0388c6c96b3149c0ac82c90e8e0e549b8853921e92d46ab98f2293133c0c78386cd1d4d234e77a83bb1e2d0c6642687870f321e4c2a68381150626245a895ab11a60c645334989829e26245a7c1431501234e1d187930f3215345a78b50909b1f8c3c3884d150e46a4529484d96b21f8c4268a6111a6156c3c4854d2fe227dcb1088bb10fa42b452a8071093a4a848164afd873e1d7c57e969c96b31f8c426856514a205645ac819913ee026c52a4b59909a2984528874702b2234c3cc87930ab615341d08b5903221c042818fed027a442a426c7e323521f8c290855b109a0e7cbf881631412065cb0880d3118620545b48ac916d75a743568b5c96d3490454b4b5d873e1d7c2ad97f102c62bf40cb972f1ee521363f188d30a4215943cc87930ab6153453a815907422da43808b5d0322140c4264b5d82b215945ae484d9fda04f44268f5e96d32d645aec19914122d6e04d8a9696b3156c2a6819127be140ca0e48d391a6298452d87e30f124c62469c5210fc61e248d4904315751f8e3c387930fc62a245ae88d3159e2d641a98a3515322d6c5628b6b029e1cec55e81430e1a2da25b5c79312fe26042ab854d23de2b2cc0d969d0d2a1ab455988f528162a9c505867707b612d42244b698f260d4c51a93990ac240d445184f90fea46cc6a0820102d12d665ae875f16b21e64ac6879311a6) (q (ReplayFast.packedGroup 6 0x12bc08e8cc300ce13bca2986e90c0a3b3477087970f86157c2ba8583117222ec7bf88b31ef64c3c7de96df1fb63f1c1e9889b151d3f1e52b951f15493ef65488abb2d8e188c516489badbe226c54b951f14a93dee5358a6914da226c5374ee18f7e17940d785bd0c324e140e84ecd8b621c7c9c293aa9ae7338c0d783a70dda1bc457d864724be11b4804812529a613bc582894515ee16f2051c24719c60a3c0518d730dda497c80481269ae71efc1e38d73013208cc2d085a90f2e191c3e186e90aea3bf26b9c4b508f21efc38083c7035e330c277830d2fe608547cf86e924be0482661c521147628fc520943d134a22ec52288b310f24cc2051c3c3078e338c33d86690466028c7e383f506b215d477087af1f79091e67184411ae6091c7f981730dca0274093424799c611041238cc29c3f30b476642479ae6338c2208e65096a091c7d0828f06f21ec43dc877728ba366e7de822e9ae7338c6b987b71ef535ce6718441198739041238ce307ea15d4660d0bb0461091e220837919c654741238bd31c3e1bb437484b529a633d4090424799c611041bc8fc9051e2f6c66087b71cca12d47ec8d9b1ae63804a4682472142330a6b9cce308820de47e4828f17b63f641248d729fb3389c51d4fc986f2326451c4fc784663fcc1dc800f000e027404081209ccb1bb492f8e65024d3ef600380a10e724ca49114f7ba8a61ba277ec3f50eee18aa725c56721e1338e725837b0cfa263c3df81990c96338cae184c70aea15743cb92051e2a09547cf812099c7392c147837b0cfa3bf40cc87bf06ce232418693b51abe191c376811119c53bf61bd835f1df93dce1cc8f11872a29e277ec67d0f7e1ddc37486470d764814003970c9c970dec4e74e31918a5c143e14b018be217f40d34afb8dda17c43784af78aea1e5438e87c095eb38fc1398e6e85172bd47438f450516392a57acaf516022bec2478af69c5338a411d8e309df70f3468380669dc31ce400393111b552d1e0d88b4713293b7e00c94de851f066414748fd895e23f276ec61923293b6635d86e89d9f047cb9086f09d2704949d386ec9bc3378473dc23d199939e62ab94832329378673d827f1c5132c66f08cb11cf208f46654e799cf232c6125823f1961387e26b8e932b0138461428dca982b005c00480ce851f0e7414749df898e5e9a147c3c3078a0de41bd83531c82384414786e90dda42e4a368111022a090c3d9d609143d0a3ea3683c306f6441c3cf8af907860dec1e2835306f25124720867b051e48f4594428f87860dec1e2835306f251247088e410f66277c2fb86ef022204545948a1f2a72305414781ff03f63b12147ce1f051e378a3d9c00d00160f0c3d987b7078a46143ad86ff0666277e70883c306f60f141a98e4113be369a708ced9078a0d4ca36949f07860dec1aa8e4106f2441c9ef906d20d6058c8d3855500ce3b3c35e85b5188642ec9f491b1069614047084ed9878a0d4ca36949f07860dec1bc8ecc9d9f16ac3b0954a9d9b287c6d38d851d4607dc85c8dc69d475a046d34e9380760482736ce5f04923a2a72bcde31a8237c2720d4db045e54740908e1d801e001c0404e118aea0dec1bc94031b5a50743db82429a0f12bc2384beb9a0e2faa6c9d8010ec92fae5f58de69aef089c1cc8e589937054c6c94c9988820dec1bc8e11118a32dca6d8c2d993230b46bb8247193532666b8967d1931384611384411b31329e4f18ca69be703a4abd4ca7844e37ca121cca70485381e117951d1bfb02840c74df78f1e089c1cc9683223537ce1cc8d8c9bbb11041e24db1821a063a6d6c57523f260d4b4f4dab8aea139a69acd351cda0ba47304d598542397a65bc231045e1684c264cb3996e32ca6a9c757203e0d226a0c23b047e3872650c23b048e32d2633cc671be1306631d86df1fd5090e60c8243049a4ec2121cca1048632b269bc2431d8d34a675194fd049a44ac1174d07a9fa377411f8e0099cf5ce47024cc19a56053c39c857502e63e2c3de4c8f87320a8475c4c71a73618aa636c0170012031a633ce5f048232ea630cec7049a32ea610c575029d2ffe04c900297fb32a46f8823d1bc52fee01c814a97db18545f64bf99aaa0bac7024bef872e234a220c3b717de11025fac5e526692fce7d08bf181a208ba5f7c39911a52e6601d81cc88830dec2208b99149e0eec1138e6e88830de41bd91db08812f6e16d82d90b624f72220c44106f22e641dd837b045e001c5ed81d50b4208c25edca650e7234aa220c37917320dec52783bb0f721ec43db844117b62fbc124823b17e239aa5f7ca4f07760edc5f7944f17e33e84117823101424fa4263855c97df0eec63c8017045e2faea7d8e5497b70de41bd8b990f6e0eec5278bdb1c0a4eac0038041045e32da5edcde7149e4eac0038041045e32ca220c7b706f22e64532837b149e0eec3928723157e2f6c53c9719059236c45f7824b04922fac22093350286323a5f7c2c91d212fae1648df297b72e643928abf0f6e1ec43dc837906f60eec1db8bdb17d52fb6623855c97d71d5c3928abf14ca293c1138beb02c60d1463081431a6e34cc1248d2897d73e841178017014231e42ae85092f092f9669d8d4f047e34d25eec0431c212f6e2678379029d2f5ea2c8249048e335a5eac73902664f22313c5db0c4d2f3e80c91ec93a3) (ReplayFast.packedGroup 6 0x73c0988189051e028c6ec86ef1ae2043c67782892986374a145c1191ae107de0f981cf01460a3c0988189085e07dc08d810d0dde33b4a61827d1ba507de21780a3026207cc0fb827d19da043c6b741f7839e028c14781310312069c706842f03e630cc10092ef1bbe19d40fb8dd30516193c053828f08f212dc25786e1023a0f0c1c382f4885f073c098828f031207cc1398dd3051604746ba428ba9861bba0fbd2b51c120ff42008e0b023630e20f9c0a3051e073c0988189034e377c33a8e0d25de07cc11d81f7256a39cc1fe84011cea046c62641f7839e028c14781310312069c70681f303fa08ec2e38ddf0cea4bbc35f80f1256a39cc01a81f70dde530c71481ff189a043413e8cf683ef04746c541f3839e028c14781310312069c70685c71bbe19d432780a725de1afc07881f303ee3164013828b08f212dc25786e1023a4ad41e183871d5610040ff82f595ca2b8c5708ad70822158c0ac842f110a213c19797070e8647ac573428b81460a3c0e781310312069c0fb8c59004e38340f985c71bbe19d497786bf01e21bbc14581ff298638a20f4c1e9058b001400780ce8517100c20092b51d7507fe02785eb27a507de0518119023604341e383c30dde602471493fb1b0d07ce0f981ff1c5252ec62c41a7943e07dc1458ec503e607fc71b81a718c50a2e0fe81fb03de320c0d38e4c83ef386c6f8820103ee30f46eb81a78236015c90986ee83130a3c0e7818907ea2bdc1ac83fb02624bbc8509733182a0b720c4cdad078d04c60e780a3051e0a2c9d782c50f662bdc42081a705ea2c041ac83fb168e1ce49cb872f09b611640c487af25f232bc37481310bfa23f6690821e83130a2c05193af058a0a3c0e787b315ee069c17a8b0107f64e5c26d84590e5e0d6439c8b470aea131c97787c30cd223f48c2841f17aa157403c821f0c0206640c483c2995f1ebc97c86e90bf617e4b534b01851e0a2c05193af143e2c040cc8ea29603287ca5d81992c11069e1e381a71b5a530c50f86ef237e32fc70d8c3d040237c2420cedf224d0b1642082c501460a2c9d781cf25de0a3c3d98af7160236ac65794d51b5b08741118057242652d26d5c28b01464ebc14781cf25de0b143d98b0115ee21041e38caf9bf20b6cb994b0195ee5fe23d9c3a7160a0f1c1fa87b29083028c14593af039e0e9c2718b052de21ece50f8d7b1b8e07f46d342c581460a2c9d781cf051e0e9c3df86e90de212bc03382c50e4a547c58283c707865bc4c048e1e858b1efc16283a7160a0f1c1fa87b2858b1efc2ba8af70e5e1ccc3e18b4705b64be4b998df916010a2e0cc8caf014632c46d591f9051607b41d386bf01e20f1c1fa84cf1e32369c16288411f5233344608f1e995f32bc2f28dab03aa00ec006828b0356073c3348199078e04ac1fa82070dc22bdc6d685bd09fe14043014dab85160d644e74caf839e4bbc3df8caf00924c42657c7bf195e56bc18589ce995f0a2c6d583f5139d11b61e78efa8517073c97783a72fe63e9c9b681d1000a00ec022828b1d9a287c23689ed061a1efc6d586e130310a2ebf9936d03a2001414781e3051511b61d3846d078e483c582446d874e0c346d58b052dea0f0a145c1cf2fe64db40e8804500763e9c1d3828b143e27b41868dab160a32bc6e3428b814637820e7c1cf051606642364ecd814639ee6618eb29bc337847594cc39cf639fa236d4d3078e2fdc095428b81460a3c14593af1dba287c6618edd08da028c14783b91d993b7e1ad8b4710f13b36a6b8ecc9dbb11b4051828b039e083c10c812b07723b367228e5f1c6e0a1c75c4e459d9a391413a8e2a9d9b09cc13d8e8088db028c14593af051e0e9c1e38b05128a15d457b8ce3143e11b408994c51c83390472f8d03051238da720cd131ae709dc73f4ce39c0a32fca628ea703de38fa145c0a3074e0a2c1e394ff023250fc582857515ee11b450f8cc19c0a32fe98e8c6e88db11b430c821b035a46149ff428b814650fc0e78cbf0dbe19a433d828f074e330450f828b15ee2c14661cea3298a5822145ccbf0cf61e7c34081cf0cd21b7c6608edf143e11bc23680a30b7a17d42fb8ea3021e431c1454cc188de11b41fa861915ee3b7c2de446f879a0f3c2378066997f073c051828f0f7e377c37687770f660fd41ac83fb0aea2bdc3e182db0aae5ccc26e844921411ece1d38367143e1ccc58294c31d45073e05186e5039e047408d83c717ee32fc6ef87b2997f073c08e83c70dca12bc03384b508da0fd430c85750f863b7c8ca4bf7842a53620e7c6e50f7e12bc03380a3051e32c40e783c70eee2fdc10a980497ef1efc1e3846d17ee0fd477e8a1f0bee3a8a5fbc7bf0eee11b42ba87330f860d9c5a38edc839f1b940518cb10f7e12bc033846d051e0e9c08f8b050aea1c9439987c3039e2d1c75991950c3217dc1b38a1f17ee38fa0e7c1ab1dba073a051c19901452f6e74d8cbf04963ba2051c0a319c633046b940a3a1a6338c051828f078e0de45ed8379198533062ba8ce3198238c26cdc0991fe63e2c3e14cc399322bba5edcbdb14e20b246d44cc186f2338c7d08575198633043d88d9a998315d46718cc09ae70fd47204cc3896a19ec7d086ed2012438244dc35f0efd028e0518ce30cd208c2123c35b228d028e05182470a42338c0d7828f0f7e1c046b98479096a)))) (q (q (ReplayFast.packedGroup 6 0x13e4276919885bb0cf416e44e186ee481219ecfb309c10cee19e833b261514ee8ba890888b34ac429d92b288571a643c5856b0cae1044bc38885121210aa17ac52500e626e216ed3e325fa55f4b4242c58a4e447a147c56f22250a2e98a83d8819f12bc074846d051e0a2c0cc82f508b22b5c5748995019e348409282dd0d5a1b7c10f82c52a8202fc0ef8af0858b03a42368d21043e088c2578125189e0b140f583332e650b7607484af024a313c2369341282211cca09854b0aae106c05f82dd0b7a1a443e086f92e650b762d188b110e6177419b82dd1a59033e0d789a3019e04649d78267168d033e00584af2866049436f86232682169c33e80ce932b12bc074846d05ea1164574828b03320a3ca93899f1352265408c94330c0a1b7c3119411172e26ac1c391f1136126560d793af04ce26524cfc4af01d211b417a845915d2267c1458c4f0332348457783650c46087c57380e9189e11b425786ad03d60014578c3a5282d2bbe22c80e9095e11b4690812505ea0a3c0738ff3017e50fc51c4ae98356135c6908124933f116417a80e908da267c0b18ae9043a086c36f8d21218e142ca9b4ae981d2267c22c82f505160664147846d095e549c0d68d2101ce049411180bf1fe6181436f8623307250fc5778a3c933f11640748c4f05ea11b44cf81ad1a42088c36f8ae7a18e0fbc0f5499f843a086c302862300ca34844cf90011355116607482f505160664147846d095e11641b08ad715ce1b7ca618ae915e62bc45104ae783322b9a578c3611a96523cae64ae7895e03a423985572822458c1d24ad782962fec01f812488b30a3c14582f501d2313c0cc846d095e30cc1b4875708b2504423990c70dde0cc42a58557083613fc2ea8777283a1bfc0a785bd15ae251a22ccc33051e0a2c17a845901d2313c23684af0d7631c45798af119060464651893f15ce0b140104ca3990602fca1f8a1e99074ebc1338a1e95e706ac579959a98e306b40f39809000a505a627c6ab2d2d30ce1478eec95e7512401d8ae695af268c69695692891116614582f5033203a4257845915ae28f433c8af3282211cc86386ef030a15442ab84ff0a160fbc1f68c7122c61e0461980e9074a5042619cc792a112bce51e86790d561b7c5128ae903ce52f400281d319812ba64f589ed0076566a22cc28b0332116456b8a3c88b30a2c0cc836106d21d5c0b1828f05ea03a423684af0cda1164a088473218e1bbc198854b0aa2155c27f8777283a1bfc0a78ae914a51166074828b03320a3c23684af0d761164092979300765b6222cc19901d2046405f814b08b22b9cc04941695af0a3c17a823902e650fa17ac28b051e0bd456b84af0dda30cc07484af024a30d4353920520122bca61ac0412e3d2bce35386ab033203a4257920515e6287c1628a3d03ce0a94c074c3383320464b9084ef04e2287c51e8af1854a3aca56bc2f505160a3c074846d15e22fec6909721043206c4ae68ad695e30a3c57881ab035e377c134894295e303a4257812505ea187c2368af104162b9c99a4b9781d22e5a578c0e9095e049417a8623051606641478af315e22e5e35690c7130e0fbc1b2935a95e708e46ef8fa1201211ca578c2f50c4603a423684af024a18141458199051e549c5788269017e1aeca094af1947a291c527839323e2292a577caef15e62bc41c991f095af046469084ef04e226524d1c1b1035634b23d9c52121350bd625786f0851703a42578b97095e03a423682f5051e052c1454459835606c4b9989a2851706c4145428f81d22b5c14784af08da1ecc22c82f5172f04a401b8126967f11b4690812896035cac2c24ae781d2049405f9541282a4dda570cce313d50b169f5841505892b5e14787b308b203a423684af06fe0e0433e8ad7282e504405f86bb024a00ec1354ad7851e0dfc1c0867d0f66116407484af030a2b5c570825f1d9e0492572c2891c5d2b8e69d8ea505d23a42570c3a50d760dfc1c0867d08da09ac08c80bf2a82052c07383ef00c60cdc19f8ce71982288256bc67d095e1bb23d9d6870701116614784590f65210629091908f6706bc0d5837f070219f41354459aa4e0dfc061895512da260c4af8563045910be5cb8e6b19460904700428f81d211b425781990252049c01b82f5085e1ab4147442f81d212bc23990c70ab25bea17ac0e900425054a5893ea851f469c0cc84af01d2049c09480370026251ca9990b513050a2e0d59733128d07a63a39388839f365c6bc823b1b49069eb4896c4831307a476a413199c6287a051c19902620dec05188570cfa1efc0d5826d017e02ec4c795011afa069c23693fc8263028c147813106f211040c48fc9039e35ec6d79719210e07de6e682eb1a4d073e2208db3058e11040e741e99c0a0b9c785418982620de41478c4f0882028c0c481cf876a2cfa0c4c131088236ca098c28f039e4bbc0988189008207cc9b681d106b20f1c08e811903d107ceac093ab0f7d07a602086f10dde135c1ac80cf0442003c90941a7821e04441e386f111120d6426b418983e607dc14781cf0262062497781a705ea1bbc14588b50bfa07a217ac11d1ae1069e05181f303ee376414781cf026206240d38ddf0cea193c70680a725de0a2c61a842f08f212dc25786e1023a044495a83c319de37b41c3840105120bd2217c1f703e6) (q (ReplayFast.packedGroup 6 0x58c3af858b22ca60e42ad980d2d4d0bd617a80731047208c441464d88361932421c4f5255114ee3ad834489e3188c0de9560840714ec3d44123840606744748a9127b22afc0918a9f0f1e0e642788abd20623f0c4b444f182462a7c101819d11d22a449ec8abf0f1e0e644d38a03092601c42b584f1155612ac9c1854f20da210c6408a5b17863bfa278c123153e080c0ce88e915224f6455f878f0732269c50184930afa104406c983b2466491c53784f1111a41b40ba88aa934f60fca9389699576269c55548e984064f6455f819d02462a7c55c88e9157a40c455d8a9109222aaca938cf7140523a610193d9157e2ae4091977f153d1f7e5e383770fbd18f63a994770c79215682f90bc84072adc2908123153e158c4748203157a5d0455f878f10aa29bca6488430e9a296c48b95291b592156ba08abf13520e74220896884072adc29088e902462a7c1018a6f1a5a2ae4a1c8855116e45e455f4203956e14844748123153e0d543ab8163073a0d240eb8c33029e296c4d88abf1b7a608c5018a911eb201c483a88bb0e022fe4419877f257e06cc3028203145930ce55b8521186536f655b8123153e2ae48bb94389b5b125c50149f1a28a4d249e548e982462a7c55b856311d236b455e8abb0146280c24b974113e22afa6d6cab711d22d040918a9f157a2ae4a1c88b720be5d046d5d173157d36961698d2096030ddc0cc964691d32adc5a08abb11d246a452d48e982462a7c2b582e3186629bc0ac8b012ad629141bb8da5033223a45018abf092e4c5c1d096a3145936963a395c3078628b41c383a103b22afc197938124a52c06489908d160130ce3c68123153e0d341ce98231866280c52284970cba4a0a6cbd3a3279535e6253936b1b9e39e26a5d24f0d4603646e84ced95f61bb45a4841519d92ce62f8878482472ce46a5937b02462ae24c5c39d13152f764f1815296931bc42248bdd089d1dae5a4950e824710840918b391af21dac9614d799af22afc55d8a910a4e182c88f47c98c161a647da87c89b17514cb8292d89afb0d6c5e249af8c160fac15789ae99ef2afc1578cf69af34f6459c4d75869a2f1a6b7c19d1ba9352e21081230ed533de55d8a91093e0e6489d4ba78c1a447a59cc42102462ada4b4c3991e2d210e85a8a6e8ed7067455b431998f23c8a14cc5650f1a0c62091c123153d059629c85371085048e14c8a6f02462ae40b28a8107121daa0b2c29914de05940918ab92e822af42b2885515761d1c4b4938909362a424b4c60b15212156ba08abd0aca0e845e28a91093650ac45c90452d52291447896c714590a6614c8a8102462ae41c5876b855a0ec4433908d1bfe2a4214cc123157205948838abd053251b48d380d315562ce4548869d07d64d94a1542999406048c55c84a102ca441c55e8565073e3d6c45c88c3117a411440a88e72d52291414c8abb2d76296c1bb82af15223aa4157860b24820a5436d429982c60e7c3af940906aa2f148b2981711e2156ca4f819682cb2afc0918ab902ca26ac501416582ca2afc0918ab905325db45404299957e1e3c0918ab928da469c0698aab07321224be58a9082cb148455f878f02462ae453794c90e9a40dc85490b5123624845408a5b208a42347ad8a030332059455d9529157a1594b548917148a11e424480c3174e2aaa0b2d037123a22cc3a690cd1521048e0918a810532059429091b9157a1cc687f96108533048c5408abf071a1e3c14c976115750a660918a81157e5ddc55e8165071a0a6450196c1093a2a4214cc57715e233dc522837f10a90596537812315020e244b39767157a42a455f910515761c7caed8a5a82471dac55e856512ce25a42908123073a058c6a58abf0ebe60e48b28731214e1a54356816503322aac1a68c330b0a280c06c9817148a22dc0eb8227054220e414c4d4b8ed62af46a591a51575352e3b58abd02460e743c6835530462a445019471093a22dc82f839929263cac2538aaa8e630e7c1aa873082471dac55e8a6f1a5a2aecbb28a5b1a96048c50190af1521048e1d081990246278c9e08a449a9729bc3b58abd1a5a2aec3a38abf29925e0a696c96712d234b41d08bc506b6472a696ca6f0a422afca64938e8ed75d0455f876b073a34b455d83990a4258fc6de844122e21c049994d2d873a15dc1aa89a92f02110452288559c6250fa3b5c5212e822afc53794c902b21d3442a8abb2c7e4f9c3b58a5b0e025c5242ac1590146280c33d951f14b63d8c42a8fff21ba2a42421c84306e52bbe57792a499ef030c25a867f2cda4384677c6ed15f633b620b86bc997f1d346fb4caf86f636e2651c4b50cfe303ca3d86f09937089c64d4bf187462d248b24af186a21d5c2bb8f3522de5ee439385032a6e2bc2398d1cb17891c7eb45837d2cae1c7c39887931e6a19ec2bb918120de141c874841717e25b92641ce9304d531c63939656824712d433f8c0f018661bc0914c3386ee0efa5fdc19325b12e5e335975c838f03140e34b53a5ba2d1e7f9943e95e711dc0334af1920e1dfa577c55b22c92ba625a8f7695cf02f48af4ad783320ef24d1c3910a420eb44d190509373435cb5a49b187422f124d5d1771eb526a61aa981e934714dcb37499f872a2d4a4cacbc506a2472a458c3a326752216a1088fe90e7440482d433d857a01bc1d7905310c6) (ReplayFast.packedGroup 6 0x2d8c6665321a6422924551865d15954c8699086810cb62a9a990c65926413f163258fc4a69709e4790431186260c44b4242359f421124227804307ca168411a534982c6381a9a0c47f2f0d4bf6038852510fa42b497e4db782a636da82dc0372fd9114e11c905b0a5215b48ff90551c0212dc08e8452a67b00dc963424d847237c465d824d18cd4ce61398d30a66308e464c838490ab21543d444538472114a42ac85512114cb682c89bc88a713bc9d7964f08a54ca632e8cd6a64b053c6b6415fa83e50740af9784a6473bb48c9d5771e2d2c962639192963b2c74592531f873a4c9298ec2af1d654c6613b8d129aa31ae46a853158e4a053a989d38127954c06721827d04e609fc6898e7f274e3c8281ac005037e40d297ed255217d1166292874d08b14bee1cc9122885711fc21544598d320fac22c52f1ae32507a974c6a309020364a974b1d935e2c72966c19d0785412e82a81228f0f0e6c82547618ec21e1a126c173049a3b1a76ec16307461d7c76e50d9a69243625a2cf21168a344a95cce9905ca37c2624c1d7043911b603380e908da3122958c3a51de94aa61528da6a533001c94c5099a1323eca0edc4b50cf61baa0adc1db02b5480606196429b4b3ee40b18da504464804834415b82b60cba952c1490ae60f728a8c6b50bd91f2624287c89f335a3c7cc9150990719fc65180c319054a6620c92e69dbb3b7476749af891a26ba941cb9708913f663838fd8a4fb51a40335267855a3b1292cc60b1e05491e294856d211e2e347d985d9043d14c61d68f990a6148f69489152a46714a42b6940301921ce46f749bf88fa26fa707c5511c1d069639581a496f717045bd4bcb87462f2a64fc24b193d48c608792f687af17141eb4d15ac723452911c2fb210d2ffe12c8bfe9f930dec7e44b7988522de26c1c10d1b05487e18095888d8700a436150e58b8e4392540c1231501486635486a50d5a019c2de51638d5a37cc2ab9162a41f4b6c35286a92e26019c81252098a4e48228f2c3872ded37a62cf8de8a3b71c94a554f29893e3ca2707c54b1c1d31ee0f68c7a914b149c4524f87835a3e1a7e6cfcd0f7d470e16197d6a367050c95c51998ada14a41388269013258928c9c0972c4944c68cb8863219d416e8fc89a09faf0bec17e8fe888c70364231499d8d4626743e84f6b860e0c247f444638d460e4c155906f20b6610c42f84f50a82118a67bc6a319ed270624586a3138110462088fd696b315d425a867b22622d6457d87951ed530266049582a3230d9477a51718cf245c2579c3cd079e2bca8c7c69503ae0a5a838c7530e521cb438c9070a3175794aa450718ea6064c83851798ea614b4a3b92e896eb52141e584e30e4a15d4295875325b61e4cb8185af0efa18ec817908716ea2cac2de47298a561ca430e877c93af12d44eb4fd788f6491a7d1c4c71f463f5a8b8c1c904d521ce83c92aa87230e444395161898e6162425d863219d0bbe177884b10c5457eb978f6ea29b14ac39697a897370e4c5cd5149918621a48374fd985563f62831d0632091441623e91052739451e1c99122a0530e4481443638eae14ac2638363068944ee3ab83572019038e8a683f2819f038c067512ba1320c2c7105127a0a60eb427c84ed226d448e351899d292544663ab83510f050d8e1a5835706c5442e24796c6a20b4b348ee50478c460d748238782a2030a2472150ff88e2019a878c6872a1543860d7943ea01f1d5c1a8900ea1af145c23d9160a17b4114bd250b18f1661da853d73f019d42862a790b0a12f0a94bbc509580e605a2840d56904d541be1c99080a0b744043e8504d8556610a823c75509e1410e1ab92bea0833ec42264b9b85562e6a81dc5c7115d40e60308346a06b01e49ad5019aa2a217a801c1211efa01e469083f92e7d40062bb90948bdb15bc2f64ffb894a487a030c5110c0201827fac8612be13f6ebd895f093b7276c4844fd98716586a7cbc49d1f2d3f4e30290409f8f1e047e987849f873e2c5394fbd8d3629ca7dac69b1f1f0e4c3c591e49f171a6c1c991e49ef7064c8b24f65a8a60be41214efd8d0a529277dc2b107613ba61438caa9dc301c42438c809dbf066c57747f78b3a1fda6d2d667069e0d146d282229dbb0bc41a54ecf8ebe0e8ca764dfd8d764e9c6fe4ecd84d230d41364ebb84d2573c1364aff8dca1b7c57f923a9d4b0d4474983510efe185c30e902b214649da751d0472c213a4e0d8800b003a06ac0a6831e8e4751dc2b887230f7916c62d585b09ceb076471b4e73a1464b62735c06526b539362aa818e9c5f13b47b24e298a9e063a488c9110db134b669693909c3f4f3410d45b18b621ada706c6872259382e07496b09c1303a47c74e01896640fa6fcc81f0e02239c8d04ded90c20ea26f0c57125b61e4c39392c1218a1ef41ae8f849bb3462c9c84845855a195c42246d58cae1b526ead123279d374e33c861f0de135161648d449ba301c424381089b7b05641c8918e9b5b0e44c0a4d2d8712579a67bc0d92f85117e0728062860b087c11083052995103e43184f92331041e34e848d01b21b6422f81070c9e103a619c57b0e8e182c24290cd07d623dc769888b2859276e82f89da934f1e2c1c9976091ff127c47f887d111925a69e795bd122923a6306952509f254aa446c52700e244622c5caef0746))) (q (ReplayFast.packedGroup 6 0x9c2ea84bb03463c6498891df001200c212ec0f118ea3acc70981fb256a044478c8d13009a097478e9731295208e4a66425d9d664eb412e8d72898731d475987fd199a4b7407f89f5141e27fc2b180330c9e15fc4fe848f0a3a3c6c2c184c311721b9433e8887208a3c74505840123c11ff67598c750066283c3fe8f1b16c6525c4fe47fd8afe532c4138f1c80671ff46668f1f1d66092c67a8f1b084e51cc52086ed15f609b4138803317061b0e9d38aec83eb09f468940338ffa333478f8eb3049633d478d8427148209c4a3986f10bb61bb401980f118ea04940118b690172390c40281f51f5228a436181bf07c63c6267ac03319ea52b463a487f8dc621fa67ac47900661ff47598cf50ffa333478f94a520f533d666680231e3e3acc1258e1303f65e2425dc82b100e440468981171b7100ce75987fd199a3c7c0198f1b16c6109c4ff403399ea31d43fe8ccd141e15fc25d82711f663c6401984c2897733d463a87fd199a3c7c759824b141e15fc4fa8a4101ea10a46898f19098612ec74f943499eb1ff46668f1f1d66092c07f89ff289e27d25bbc05b16ed1ff63fe947f0ffa50dc6898037282a3aca3feceb30ffa217667a80411cfe524442e4a1d96d253d242ed4f301911ff663a8eb31e3e384c01381fb0492279441588750ffa2174a358a1c90bb31d478f8eb31c2609240fd89e5105a217441587fd10ea009c507857f019a09a404c80c900863c643618f1b29ee3c84a7c8f1d0d9a5cc4a0093531c8601ac68954f98dc6130aa7bcc75049207ec4f2882d10ba173413f82851c86344c76d8f1d2e62529a76dcedb041e3bb2a7ac2731c8553c67598037023653c4abf80cb1cfe53ce04a9318a9e315fc08d825d1cfe09e479086e1097e4c62a76c6e1259152a670985c718ea013475981fb004e3c64b989353299a1ffca1f885d2952537e8048f20a75b1754372868d259219049d68f20968b39fc5a28275066e3c5a466c25d27b9209e70985c718ea3acc0fd802709861b8479092b51e325cc4a5488cd11a2209c3fe81a326a608e4a1f94d5add6344aa65c57f0dca130aa64c037023601fa50eceb31e3e3c6ca4b86c326a63c6468984431b723c74378810f1439529e36094a6a98b09dc1398d131c860824a4f534b804644043fc9352a14b39fca628d13022a42949a554c584fa09e472194ab1e4152fe6fa94bda96a39fa852c6e1097d233e10088cf0ff652a403a93531e42013c68990a51c8552d61398e4304ee17dc10594b19f7e344a5bcc02f049610a45bc8fab0171519608a807ea72f00bca4794b1100a3ea49cb8f1d0b8a0ff41ea53978dbe37d4a3241bb9c26174c01781a321ca06ec0f681ef1e3a3bb472185d5298a17dc31583330eee4e5aa44c08b0206526c78e887f26951aae666802f1d66283c2bf8e1325ba1aac41588071faa344ca5894891e3552c6081948f01711aae0d190e503da07bc78e8e430baa4322019cf1f0b963acc125802f141e15fc25d94b11a263f5440488dd00663c843558b8313cd52c601d8053286a085c03f54ad823e36e2a55c209295921fe2f8821710fd4ef666680231d6603fc70992dd03f6174c9de80b8a94b3c6c01180ff141e15fc12585cb085202e4402880110123ea440588dd1d0a00cc78e8f210dc612e422a84691a26013404480de8063356c0188e128633080413c8e7f0c8210042e294a9119a234441387fd21ca5c5c7098d1304ae3f92018d49d00620b8c18c9732a9370ff4a4d54a181723eb4ba6549b884a1714a4d53b38b8210a49d952b58bbe4ad2a4bc40307fe3c742218f18a92309dc689810f1b71523e21384251e3e5236bf28f18a8ff04646dc547988ae2abaa39c4270d9e2a8aa35c11d1b7151969a58e7e8507061c1418f16a8b727f41e98a02a89f029c78f8271085241eaa21ca010d462832a1dc9f300e2289aa19cf2116fa344aa10ca0700e22a52880c08901e602ba83dcfb31e31341e8808d12885b145c2164aeb88d23e3256ecaeb15ba0aa45964a0fa0f6341ca098eb31b72067450781871e2e4e14a059839274e09d473f4a0f9d6636e40ce8d13286650844fd827707160a1413e8e7f1e42390c35d85fd001e07ac0a89857141a283c5045433810631d407c89fd00e627ca683d4331a0e36e40cc818730a22a0a683d43320f636e40cc8a831d66344c1408277050a09f41528f171cfe3c847218a2f0c96191c35d85fd001e07ac1d18ac70d7a1e3cbb08d07158613fcc295433940a3acca198db9030e3c5c15582a7072a0e645418a2f14e22b1c1a9956ea8673acc5028d13284303e407a8c75199a00dca0ac0c9013235ca9fdc27f1c8541ee83d93fb2827066c6dc5411ad1a2a2a9fdcdb9033a4fec5038a8505563aca9fdcdb9033a4feaa05c38b072a299a9c2c38b27094ffeb988f1ca7fb15c4aba53fb9d664fe615782ad13f54f9635c8f21263b1a6c9d0507b95824c746dc819920f62a0a98ecac1263a2812324c6491e294f7613c8e7ea7a7089c51e4b63820603f40828b62a79b28cc87b8a34a7932aa454d847b15694ec67908d13275b0a4473f53ab829e2d3c6ad53a395921a6455853a1959a1a7455a539d95520f4c54d4b4584e609dc13c8b44a733190432580d181a208da9c2c39915154dde543870715014d9634793211e3d4d6e3839558a69f15acb684b639a26) (q (ReplayFast.packedGroup 6 0x1b340fe90e51d2e20ac3198637100e3c8473f80b7010e314a01bc02d1d6609242e68033006210840f78c95105620b440388dd04e600da025d82b006500de7ea9751286639fa01acf1f1d66384c12485cd006600c421080370876046c78c803500963c7436681fd192a20b446e8b7b0cc23c8431b8e7f16fa344c13e8e4300ae01f2025ce13006a3c7c75982490b9a012c72181ef192a20b446e97511e4201360468b7d03e9012e02b8211299100ce7598031084231d4019804b009a08e406f8f1b020a07ec6668cc30c82024478e8201080602c47f28d128163008c04497170ff202c2048cc7500623acc019804b009a08e406f8f1b03f6330c0488e4304fe3c8492f81f483f7041422288891e3207b401483ff03f63c7436885c503fe390c1038eec83f72fdc77640df847200c42108439087e3c646668cc3005203fc06f8f2124be344c04480b1100a3ea47428f1d04c6279a06fc031087e333421c8f1906323c749fd80918bee082cb888172809b012c0198c751d6600c4210804d1e36041406f8ccd004602e440287fb03f6024478e820108064b849a5804f1a263bb47218207293d02460198eb3012252f2131c20b1f090246025803100663acc63a804d01be07ec36f825724be02420fdceb31e424f747908eb318ea3c6c08282572dd6344c09296af08ae284206fcc75009a3c6c018844504c63c641ff8a3e809b00c42108439087e3c64666802901fe02e44028fa91d0a3c740268e4304fe3c8406f94bc809b17dc10593c6809700cc63a8eb31e3e012c666824b004600c421080ff0172202446e81fb009a39fa0fdc24b0c6e52d478e86cd0fd10136210824b009a3c8436193a71a260a0478b8be91dd9037e37185f115d6024668989e70be2176c1058628809b5d4413f8b7b0b9617247218f1d1e323c8c2fb820b00925d14abe872d25d5012e78f80331d66012c11c8c1b201231d406f8f1b020a00c42108f2101223e9c0f6804d1e3a170420194a711a2225c251951d1a25037e018843b29be024678c85cb18ea00c421080911e3a0804b988e8510de529a048d4d9009b082c9fd404b9e3e3acc0258f1b0d9e013452486ed0de200cc0488eb2809b3acc63a804b1e36041478f86cf006600c40618255140e39fc37686f1263200cc50e8eb280973c7c0198c751d6600c4210843b1e32172c026804b1e3a1b3410097310b2e3a12025ceb31e3e012c7908091a9b2082c7219009011b09cc73f404d806210ec78c85cb006631d4759842104aa39fc31b804d1e3a1b344388e84809b00cc12a8e7f0062030c7598c7500963c842ed86e3009a281c04681ed057e30d446f8eed06b627ea046c0331d6627cc10594f4809b3acc0198c7501f22874689404b88763c642e584212ea223647d4827f1d0a390c78e85f70416536412a8e7f04ee52c2019cc751d6600c42108e13004e07ec019804b199a4b749de80ff1e3202e41e585df100a20a48729499293a3c742e88f23011a0134790863b19ca1b7c2f880911cfe09cc72181ad204a578a048cbe124be166c576404d84f2013473f408d85c60f2c759804b2b42099c343804d1e4217c477e86f92e663fe43bb8eec809b0a147ce8d1280973acc70981fb004e108421f84451e363c642e983ff1a020f5411c943f10ee1ffc9a994d4806731d47598e1303f6009c01884211e3e092464a882b100e00cc0258ccc806700c42108eb31e3e384c2e6824918ea009c0fd8c95105a23740198f1b0d9e198431886371abe39fa019c03108423acc78f8e130b9a092463a802703f6325441688dd2ea23c84019804d1a2609dc8048e7e809b3acc92f806b29ea39fa019c03108423acc78f8e130b9a092401381fb192a20b446e97511e4220ac43a843b1e323a1478e85f100660f6413480c3035e191c5758d1301f201340468e53140902364938031084220b446e97511e4217c401984cf08f22f7c5f1857f0ac24d1c26088b7117211547bf80df012202342a387890c6a4f5433281b70f4227dc791907924c1037e412880b01bd00ce35f86e30cc218cc7904031898633340198f1b084a3c7414180311f66523c78c83fd151900ce0188283007600cc2f08eb3104e53b40e884bb1e41209e018828300663acc507857f04ae42923fec1d1097708249fd442585063acc01880331bea534c74f8e7f0472098c78c8ccd084a3c6c9cb9488884b12ec141ceb3006200cc1418f1b0986333496e948d1c2600b45b180310066109405c86ab900a20a40dd44c39d6600c4a1b8d1300663fcc6b942839c26283c018803329e2333401692dd1d665f9478c81bb0d5620ac37088071e4209767ea8d13050636e2018cc750062097466684c31e363ecc78c842507fe2a32261cc751d66097466680ff004600cc01885e11f663c6425d8f1d2e6217144678805098653b418c8f20898708e412b80af011639fa25dceb30066283c2bf86e51c4a12e473f82791e423e14234820b1a0d0976759885d0063130c0188f1b04ba049450784bb151a03a46ab44bb941e123c24180e9153909760188f1b18ea3acc70981fb0066525c513825d043e088c7f98b4484bb00c478d8c75292e283c5468495152a3acc01986df1e422d1c01988cd147d00c62618c751d66384c013803304ba333496e80311e3a12ec87240318066130c12e92dd199a31d47598e1303f6) (ReplayFast.packedGroup 6 0x4114856885311525b448398171065e17bc32a86510e0a000a58bca7d1516549c32b934f0f1629fca08934112112bb63a391bc8fd31fa486795f113f1211e504884714e91fa6430904510c64f3c5528a6b21f61fa454f4aeb8716211250ec3a7142300cc8cd483390c620cc430904513ce4f3c55289ff21f64cdc54f8a291f2a3fa41a782fd222d14c62938a1114e61d1c1c48dd90a6204f45074a118ebe058c1d189e7141e5f3cafc4a0f8e021c1c7f48ab893cf0c1c17d834493b70ae416189f49223276c4f38aa908ff549c55a847f0cae4e849e782ad1221279e7da89db959a1e2c55183a72a4e2abc566938522462a52467c9db119d237e527868f019a5e6a466c3a7162623344ff89f9279e411446f48cd858658b4b778861119a29aa46fc91b10c251f4af88a0c910f195c822918b110d236e34e891891ab37548674887910e41148f048d182b258a486e448d8d3212343d648cf8cae4d3a466c657208a4d3a45fcf8b159122163a28884912f440c554487fa45a2aca43bc38d202d21d6566838d2a32248c434954e90e3440c566486f959a118c557485da2062832416c70d02862352415c3eb104f0e645de480b8ace22fa403d3bb053e55323ffd0591c951ff61f5857d0e9a4a2ca3e47fb8ad62a7a3fcc5692bbd1fa6294856d232d1e865068a0b19d2280a38ccad10d462ac238aca9b152e2a646748a908d8715a4383851922491aae11c925f287d199e2cf85a90d21040e0818c0287af00a41eb46638b8e39ca31ac7d50985040609b82d8810f040404345eba32a1bfc7b34103989a090461c40fd81fa040c2f546318076074a309c15d2e7d180e1e683cf21fd03f607e8c888bd733f407b8eac81fb32e407e8cc88bbf003c9aa45d380120b622e8c039251e517a081c10301ea3442080cb4f14a501fe03f8c5919720404756404b8096180a2e6c7171f99171e2ee975481f7082c2ed90c8806b00d407d8c588b370014bf54599847208ca2cbc6630b32199a027c9e5009e533a2a3c04118da052c7244255813209548f944c38aba028435d44c180e230aa07dc0fb1d5912ee3c993d4894700ecabe44578a9e613a22ad35d178910ee2958fb0884b153438a43fd8a9a4a7a1ecc54f25d90f562ed88ee863317ac2e3861327e2525216ed7050fb10a16b8287dc8507131c5b642818c8e4aea13dc52905b903ce51a81d914ed022604480f3276503ee07d8cfc84c701c454d425dac462a12019d3f9006507f6b90812481a33e0406840b983fa0aac15289f280ff02e403f421182221bc20feca25054e27ea0fdc5ab2f3d07d692887848377176c46f40f99b2a1dfa06fc3f9032d02e608280ff199100d601a8c7301fa304a05bc21d0bfa558205ad33d044502c67fd84ff28d1000605a80010171024611f8f12811b141c2a987d8810f2c7c5938b17245e2cb203fcc0302063202026c56700e222fa025c4ff0ef900de1538a06806b041407c8d108067281c1558a84806319847d6808b048a02da016ceb3005a012c01a80330062178401d825724be01fa018d4c51cfd00b601a8b531c263acc0438f1d03fa00dc78d803500621084016404b806a00cc7598f21009608e45a9803b0bc21ff2025ceb31e424f7401b8f210096013437780351e363acc36482571491013601a8033297e3aca025c0371e3600d475980310842384c0258f1d03fa00b60168ccd088a4ab478c404b9d660134689804b13cd01367598f211db64fea01bc037006600ec759804d1e4252ac721827d1a26045494a407f83a2344c10489e6809b00d401b85e1006600ec75982791cfe095c3fe4037806a00c421f8ccd08723c640198eb325ba1aac01b8f21006a00c421f92dd199a10e478c802f00663acc2108fd5016e344c0458b7d1cfd00de01a8031087e4b7466684391e3200bc0198eb3037620ac403825c806b00cc759803108423c7c01a808d1e3a1b340268f1b0de200dc666824b020601fc79094ab1c8609f46898a07022636e203fc5c116f6528446d8001100e02d201bceb3006a00cc06f8f1f1e42013404686f11d663c743668033006a00dc08693fb00760824ac9404d9d6600d4019807f1e4252ac0268e4280ff3c7c0188033006a02340488ccd1d66092c78e842116f6236c40393fb007600c42108057041202c403f8d1301e2022405a409181223acc06fd4ab1c8609cc73f8255201102467598f2127f6046c01d8057041201ea046c035035600cc01885db29a6085cb90808d04da02442f8887f0c8e11341e5947b2e8a16f438c96c90a5642acad987808123023401a80332e42085c2ed803b00622f8404886ed089a51ec314862d1bd2521cb6440919d6600cc01a82170bb600ec01880911c8607d4058c05328c9024602b85f700fe12d4314408d9d6600d401994d304aa39fc10b94b929e900d678f8eb3006210847098249006a3c6c0438f1d011a3334016c103005a3f8c872408d9c263acc0438f1d03fa00d43788f1f1e361b3c019808d1c8609f4689810d140e28c4155827b043a464c542408d9c263acc04380350de23c7c78d86cf006600c49408249011a02441348a488123191c9029008811b00cc02b8eb31e361b3c01b810d00fe083477640879d66012c98040379e423c6c0188d132d5e51e201acf1f1d66384c1248031084200d46668271005a00dc721804b1e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc02980ed020e02c4252841528d2164c8ff84fd09fe14047c8818702fe437c91c9150820f03b4029810714fe29ec4fd8a87150a121c446807111fe220c54587f5237254845334107820e47fc23c852901da15bc0858a07141227f4500860b07d61dc44318a108217041c8ff847901da014c11a810b15922ac416186e7237229d40ac98308dcf03b43738ad0821747fc11a84790a5215bc08591b92bd620b65578a7302b200ccc18410ba3fe042c11ac5290ade2a5454b95f110c6465c534858b2cc5041e08380ed046a281c50489fd1402280c305857b07d6131476989f90b160c164428a0c846b03b40298305046a2b2416186e715a246e44688a74860b15bc54a8a97152257c442f8863109e22cc85688e9105a289c52a966323721e4cb3f8a6907125484576806503ae0c12083c56f01da014c0838a07141227f4500860b090a3d04b3f885c820f40fc289856f020e01c411a8ac90dce2b448dc88468dcf1e3c6264235821646e4a05803323860ea45578ab914e6217c2bd83eb098a2292085c8710216127c47f8cc8820f2a5454782c32be2217c432888b020d042e5578ab50e8a102a076c0530ade430c33d84b10a5203b420a8b4881db014c25890c30a5215bc0858a7b13f629fc24380ec82ef1d146a540ed93f629ec038867b0dce03b40a78a53169e05da076c37d147a08d407646e78cf62d22085c6e7152e2824558848714122a5c0388053218614a455d84b10cf6042c1be814f14c2050c0bb46e780a6430c29485010dce249442e8a03230246e4b2b814f06ca5c644fb89f902863512373c05326f6430c29485010dce46e486f940b030e21ac03889af12c629b48c081592a42436452c49af80a612c4243810b06fa0d9406c8d0a90d7256c5478a91230203640a78a5506ca050c66f46e7acc6440c03890c30a5212c433d8ab5090e042c1be814f2cb205de6118d4d209e1bc2085c071218614a4258867b0f3e15bc1bf8681046a0adc0768b730892029c1e8810b16fe203a076c557083259d4635913d02ed014e2b7805301da1b9c3f984a5082a47fc540838316c60f4453d8a8913f62a1c54293770ad22dea373c6e701da29ec4fd8a8714fe26bc542479d94f627ec5438a85267e299a373c0ed09621ac653d89fb14fe01c424380d91902329468b40ed80a615bc37387f30162129420a94690d62164c8ff84ff1f2203b40c3838107062d8c7d88c45253a1e7454b8ac9141201c424f8c808f3b00cc75c8ec528165af461846e780a61b9c1c0879d152e2b24504852500e2286c423479d87021b9c029879d140e27f44358a008f3b1e742938b1900e22c74421c49f2be2102c305884310c52c762b78c39157247fc294858b226229ca58cc56f152a57c43c6886110c641143fc8a9123fe14a48cb858b14d11e763ce8a1bb07205448fe8edc94330b0c468479d9532282c565807117c51b9e25890c323fe144c1c1867f0f3a2a5c5048ab100e2121c06c9637101a203c445887d2f86455434a86050dcd1e76409879d14065f3c87d479d94322a443ce8aaa943315a47ec4a1780e230e2415cbf13072054476e8dd3293d204e54c8a0b15661e76038848707160aac147c0d91025014e2b7805301621294a34859309fa13fc7c8817f051e3e0c6158bc90f39014e0298c2b10562ccc50d8b1d166d20ae615805314321e345918a17165e2c64590849f10552c8e53d89fb14fe23fc5424b1ba8222a1250cca19166a2cc459188ff163530ae02984b1151247fc45fcc2b150d014e2b78053117e02c425294690b2613f427f8f9102fe2f241478f830f3922fe0298c95117e11e4664878b189a55444384c4d959228249d1838d1899332654d8ad1141a2ad4566888d30c2220a45fc053192a47fc6648065117e2b4461c8abe917f1e2c4d388be992b2b2c5678ad31532282c47f8ab280a712c49bd90c323fe13f427f80531f2205fc14783832b5a19fc2f6405380a612c464a8cc99992269c50484631561332654d8a0d1dc22ad264aca9914163b845594053a18613fc25891ff0ade325420a8f9100a64a5494e9262992b32541c14cc3959e440c5694c958cfe33bc5a447fb8ad21fea644d32d21f531ce74e8ef10d9a3bba572ccfb15ca3952629c78f06e9313616198429743149c3a291b30e1a2e8261cc52721f661c448984f9264d103e8c4840e98572a2c3c58a810ff2242482f93852451304e3c6987111561d1c3058a68980714a48984a1d8d7e28725f1ca0b17c629da5fbc5290ada44c25f1d5f1226a54825ded52715620fac24286bf27460df4525878f22d6246c48f90f31122116c2a18c10881f0eb42079052908f29d45de884697c32834bd8962c97bf2c4c53c962d177b05648c641079022239c0834b17938e2c5a5becfb514192dee305849f23e92db6019961a96c71124132844a84071e2c2b4865904052d162be9304963f2c7c5674b2d95ce1132593d3851779216e0ba885a963f29848588ad091574d6c3fc46558f1e4bea2f7c5a1280d10be0399202859f1fc48664177a08210ba049c57b2c3d000e0bb851b0ad21314545878b0afa254c4ab8a6716261d340ac903721ea246c48e82cf059a43cc82288ab215a214c45483752da205c419785ef0c6e024c32a800282ef05e40bb851b0ad21314545857d12a6255c5338b130e9a056481b891b123a) (ReplayFast.packedGroup 6 0x33455281230fe22a5a3d3c0ed028a000c552840b01e22b3c1bd8fc9019a292c091814f2fc6050c54b807107a630049228c9088170de4567414581da05143cf837b19321a020a2c0ed02461e9c20581450e762b4c383814f2cb235b20a2c0ed01e2000c1bb8ad3019a293c38381448f4f03b4091840b0e8a03b43d387fd0e0e06749e147fda71a298a3d3c56701e2000c1bb80cd0ffa1e2c38387a7122622844de8a3f028b000c05581448ffb03c4066868101561fc454c440b80062a7c07680f108160de47e4814f0e1a2aa454681430afa1d1403893a502b26154535440b80062aa40018a9f01da03c455390b10e0e067452b8dcd06ee56441898ff1019a29041188b6e828b197466d8cd72b223fc2076c14501da2a1a19dc62f24a905de0558c9c81db03b40a2800306760df45298a8b14fa1d149c68a8114f6102c54295f502ee29fa19dc00301e203340a28a3d06fe0cec05587fd1ed633123fec00301e2033451e80ab150229ec3f8c07107a630149228cd081db0514545874506760514544878d117e47fc2b6847901da29ec0388a850ad6149c30593cf102e244c7ff8881254103b623c84ab14f603b453f433b828a000c53e4145828a2b44188c78f071a014c54b4203aa0a3fa41e8813d040659420a2c003062205141bf80f1112e1fc482a966300e248cc91e8529098e0bbc6028c6f10e20d941b4867d2bea321419d8c630852491c07a8c7f0f6230747d9817f04d63e044ef47f18fa6598cbec9103157d1f4e8818a64828b000c44b879f06fa1a0405582b701e203341d98cc510c60c2418382f119b6324c65e81452cc601c42498b7e8623000c44b80f107020e0c66187d323fe14a42b683111ed611e43f88871134e098c63785df2eb65ebc18a95d317191fc64438ff48fa7330c4d38abf04c630e23b8cc3f17191db65538aa5155233a454f400398a2000a373c383181e3ec4641448d8ea614b486283090f0911660388525231a57c2177c0710a4a210a029c071081d000e2b780530a5a16440ce8053000627ec29694692c560bbc53d42f59ed6404211ac2af04690bbe5428a7f006608d634e8460800715bc029852d0b1a000c2c5946908f258ac11a89fd1402281c4fc852502b20e2417a89f308b21e4c6f08b7506fe27dc0198a031c1a0ea416481430e020bba22cc7530702282c946835d1406452c2b4870116d908d602980030ea615bc296858d0b22162c23c94692c5608d43c990df23d637840c3869516ea0dfc019814f1c1a5c6422c846111a229b222cca8f14d2295454882c901b2050c66e4235870208d4161845911a229b434e82c308c111663a9852d153229a40ac90cf10c2218c82290ad08b201bca1d928d06ba61e4548445982e205a428d813d308e2a4211ac82d1529080e8a081688007014c00189fb14f614b4a348a7f0ade163423c80ed87d62a2c3c78b268007000c029852d28d208d40768b1304060c164fb89f9216a2832101c2c3040503b6029800301da08d42b7852d0b1a11e4a34875702c60dfc1828ab51536283413182c308b2218c40783a91ba20e1c06981970aaa156c9858e0d188e0d2a22cc87d215a3a84b2c8168860b0c144e68a00860b118c54782cf80e20e34147c78f081d08d6b158acd2c5650842969469155e281c2b7858d08f20e34019828e81db0e04001c0030f3e014c878868130b615bc296858d08f251a4b158b1301da08d44ed820313fa28344fc878f060908d65898a8b282229fc53d8a670afa0fac292878f02b21d343e9891d123e22a4448942c8407080c54d981514f1080e1018dad2c5a406453640ed940e2a1454a8acd284229cc15b85251b79000e029852d28d258ac0768003201e08d41678b7d13f50b3e029962b0ade14b4a3480ed0006403c11a96c9027a163423c84591516098c5898be0846b2a14566976f14e5000e029962b0a5a51a4076800313f628347da8a068007014cb15852d28d203b40018ab915023ed455f400380a658ac29694690ade03b42c68479000608d4167845915162a6c50c8a7888b31e2c10183051f6a299a182d05108b229fa167c52d06a2058c3c082fd068e4c2c0198bb6846b014c29694692c5621bc54240038a36014cb15852d28d203b43ab810700062a2c1318bde80073ed4001420394f62a3cc2e8a68820f146c2628a85155e2a5456687fd14e503b65448a0b1566118c56940538ade014c07684a5033a164a076c05327b203b45048a9700e2014c56880b12746041c1bc8fc908824154091814f0286080c5648a97010618b4519860f1849080e1fa8d50820f041cc258122820f2b445678ac9163e0ddc1018a4a81db014c2b780ed020e1e7c1bc837b1f92110434085932042415423c85010246053c0a18235059e437c8f59453076a2f943db8b64859f050c1828a01155e2ad4038860b0e8a0b3a182c305140e042c506430582861c342938071060a182c74a87f109f21db2182c177159908d67e4844120aa048c0a190210a021e7c1bd8681152a27f454782bb02162a6c86f83b51a75042e34c8ba0820f014c9ec805301da041c2b78c950216281c1828a00821706742c9905508f2048c383856900e2042c921890e82171b0c5664107952a2a644fe8a8f020e4f6454d41078e8a4a4c48e891f1166239c71e848d14aa0ddc51f40ed80a602c60ce937a80a7)) (q (ReplayFast.packedGroup 6 0x6dc1f5874d02b2145c90a462f80a6038c076819d20aa14b4c2084d31f26153c83681232f56000c3b6851b0ea2050c0db889f114618bc3fa878707a601c4b2892b714d91e1e9af8a688ea3146c2be84c514aa294452c83d30ea11db62be84c52c822a6453b8ab30a361d460ac80710e9a489a1a3c4c50816146c8588a55068e29622c8cacb30ee297a269c0e302ef014c0ce80ed1f26153c836855f20aa048c29697ab00062a9c5358a570e221e1a071c05301da067482a81230a5a5eac001835b06ee033407181b902ee1a3c9909309153227f418c8a3e82ef000c0768053033a41541ad80e306ee14b43c7812330820f141c3817683734bfc7f7877e82ef033426983d30b225f7c0bb81b928a6510c6e04591a246290a269c9fd02ee28fa071c0ed0a5a014cbd5878f06ee06747c9854f20da157c0018a8d14d61d3423f815901c511fe553932110a9038e0ce90550246145c2be84c530822a741f59303249d00ae5a1802b1695014e0768053173e038a15ec1431ac1038e02980e315a60af45668003155211fc54542bd81da60fc02940e381c603b40298a89307e2c5c54241078d1e4c846e440e381da14b40299527033660fc82a85910a92153c15e81070eae058c1c0818f0a220d4407280e2820f549c0838ab315322b2c8148a76820f549c467810715710af602980ed307e000c4888aa6851f01cc3b6410b8a2e202a029c053151603b414782bd159a1d4453c8159141a0b0c26983b314ca042c42f8e2f22b91d46506852d22de042c1318fda821704f4271965880a70af40298a8513f603b4147810b0a5a1d4452990b514ce1d5c3fe8a7b00e2203c1ab8a2505820212407cd910f0a3f4c54047fd827a138c5a7475182160a3c15e805313f62a143cf800306fa033434080ab057632ea029c2bd00a65db4503405381da0a3c15e85710f3e14b400184d306fe1ff4029977b290a1c942718047027a2cac903877d0eaa1d5c3a88b131ece4bd48934053871a1e3c0298a908ffb1e9cbb68a5e8fe3050c89344d3851e1e7c269810a8f4f050c0a2c38d0289134e001837d019a0b3e34080ab056e32ea15ec0ed051e546c25582cf156a2a6c5458a0d0216000c3d38a6509a60af23d3c0710a4a5f6455f872504051e8605596b6859f03b4147951b0956042c1678a7b0caa29fa167c0ed059e27f41c6878f20a227e4c2b89f3081f01cc20742cf81da0a3c08587a1059e29541c6878f216a103c534985707c11e863cf800306fa5e34066868101060f840558c04892315ac248478189261204547476d8a4a208cb2846c398ee491479242bd957e2a6c13186c314f2056446890dd057a206c51b8f7f25561c0472546c3957e4e74296875706a2615c92b808318d1134e2968f6b0e5a60a4c16431981564ca2147c38106322a2c569810b051e25a4566428f86322a2c50680ed051e29e40ac884b15350c661c08319021603b454484d314ce05644fd8a7b206e247485690dc89a715ac2968757201e0d4454087810e02404c48988a11c9629ea18cc3190701102e5288a77216229ba1f0c06f28750d1e1f58b44863303b43c79051068e0c6414789f8868f03b4001834706a20f7e0198ea6868f29dc4668a7286334144076828f1626014c534428f8a5a1d5c0b1985706a21e0417e834717a201820a2c78f224d042e085857101da14b43b1800314fa27fc5468071028a295c14794850e4a48f4a0f8fb3190e31941738c3c851f2a7c0a78143184e355404197af041a084c10c81ed1926350c6988d2f1ad20b0c15b8318828b2aa453e985b16260a3a085c145000629f44ff8aa9151a1e2c1c6805281db000c076840b021628241ef819b20a90f7e54b8a61154a2aec0a7814307a6358497f92cf07be0f846b68d2f0b46002417382df1a9112461e985170e224704269410b892203b400186c308823f2482a81230e1a15c43b690d31ac6042c5548a9b2bf62b32085c745271a2a8c0858a9c8edb27fcae08a0c8d87124420580ed0006067482a81230e761db4a9386c315522b4c54d93c9162259147a384b715991b0e205849100061d140ce905502461e843fd86c28f431ff4553476d941a27dc8588a0a8923102c0768003101e0e040cd9055230e12445548a65157e2a6cb4a8acc8923549c3b6849114f91db63a288972aa2297c9c68ab8881703b4001876d0f420ddc2058a09154a292cbda856b0cba2a5c55d83d32a4e2ac423d83eb0e3224323d0c76d00062a9456880ed14122a1c0cd9527152e2ac423d87a1119e275456447a194122a5c5438acf230e2ef4564476d81da1db482a819b033a203a3b6c0030f4e1fec3b683a71502000c361c7070f421b0c54d907320b257fa3d0c6c315511db63d3879f01da000c3b687a1117e1fc455f8c8915351fc6a93874519d22a444ce8aaa8f431e844fd476d8eda29f23d3c0ed00061e9c1bc8ad314162a9c3a295270f1e2a646038ab28f4f03b43d387f106fa1a042b88003101e066ca9391870a4e164c23c8817157e2b3454d8ab50ace4e7432d887a902f549c40b849194f629fc2488a84902f21dc43a480f90ba27ea3f8ccc315111e9e0768003155205142b8837d14fa29044ff887722d22a8a0a2c003154d03b6076984b0f4e1e7c0a280ed02461fc4530814f0e761c440a1819d1a491fc60768003028a0ddc0788a4b2fc6) (q (ReplayFast.packedGroup 6 0x280c91197191fd109fe026838100a646e4001837f04fe1d8c1b283de84ff15c40c9867d0f7a0adc3f9876323720d94b8c940b04fe294c5338a7f14f61d1c164857b0a460fac0ac93931772136213fd1b9281609fc17a8a6d13322a3a17ad1b928161e041678747055641fc4278f62859f29a41f591e884ff295452c8a5100e209fa15bca8d14fa46e41a34285809a4cc411c804d06fd05de3f98067124a41dc50440b98fe6019c558896320ed024ea298284809b014c02680930ae2164c05c84b7095a408427e879306fa27447b8879f0d02000caf68c9a81730134049902109fa014c3c9837d0ae227447b880030f3e5f7c3404093809a024c05c921b095a000c2968053091a1d4c7c9854d0fb21b8c31e902f0a924f6457783831b763e3435b85a10c520d740de8e1e81db281c15b8a7281270134049805301da05dc82a93d915de0b3ca9382f5062a2aec54b8ac911b62ac218ad52705ea0c545558ab9245a2a4218ad8710e8e304c53942f5959e2b2c43f8a98859f2a1c5448a81150a591453d42039b8610a46e440ed809a014c57780ed22d257f42a6854f0a02140c3ec818f1bfa4b946cc8d8504e6369a076c05327b22bbc3f99055012603b45438a8914ce2a049bb8a7f14f605643a389d281db014c9ec838315de1fcc82a80ed0126080c5048a7515762ac47938a9681db03b4029404d8336014c00180b90ae21e4c1be804d091a4b6c39390890f79013605c837d06f2024c02980032372013454389fb14ce05641a28a8505ea2a044018a7a809b014c8dc879f06fa1a0400180cd06f2024c02682cf141227e450385270e8e276c3b7860b13f90b3e049879f06fa0b3a17ac7930ae2131c294981d187e4b24346920d030218fa15bc8d1152901368dc87930fe6502c15b804d1412280c4fc8a0113fa149c3a384c502b215ec1f5829f075221a445642b78a521ccc3b8404d8f020adc055804d02b2604c1d48a8f10ca036440887a0809b29d45378a6d14d2149c02640b982ee02e402982f5091a14b4049800327b22a244ac895508fe18f4542865715023fbc53d83d300663af205cc17700a60bd42468093062a0d0c05c840b13f22354503440b874e18143a9840b0a9a1f6c96c83870d2a00cc2488605075e219447386d502b2604c54a449194e61264248440b8c0a14b42c68479092214b42c6847902b218142058ab9219e146c43190ad0a2f50840b8449194e6102e16185c281730d0c1d38053091a14b43f9862300ce02e423f892512b623444a643438a5a014cbd68edd035a124218ac053091a14b4505897f130211fc56582c3092229dc4688a9882ef05dc18a809300a64f641c18343081509fe06c84812a42206440f884f11162044576932f04fe0422205d3d914ce05644fd879d068b4f643f98a7f14f6437440c888b13690d0e02993d913f6024c3af81631dba0e8cc1c81510686522c1a291fd150a545c17e846909324ddc7a3431582ee0e9c1c1820314120c542058a7489a7234454b440b93322a5a18ac78d012615ac1a18aeb1591080e101854d0ada014c8b283a70a4e502c1d6885f10c2218c4279045116642b418a874715da459ca90936303ae1814032845d03b228b218ad0fb14dd080e029800304060c5450387e90ebe058c76e83a309a6287218ac34313f21d1cc388c031405080e293809300a6145c29887f30686102c29491311ed6024c0018a6914da01c41018c6f062a454a28bc05300061fa4af8875f02c63b741d184d383ae20ca205c34308161d1c0ac987110962a42205ca69142e29ba1a1c0530fe6019c76e9165307205440d685fd00b62ddc7df87991ed206f48404177959e014c0bb805327b22a245058acb05de2a620bbd3d9151203b63f98812812703b4029800312be2584049852d091a181423f8aa31f26153496c86952caa0e1c90d847927b229f415695548127000c0bb8aa500a603b45469055153e2bbc535874702b20d0c4ff91872a4e2a8c0498a9c8687000c5468379081629f20bbc00301da2a94553805320aa2a7c577834314d503b60cd805327b203b4029800312be25844ff8a7d081605dc552852d091a11fc55182c311a229ac248c351116111fe410902b06120bc484e440b80a6000c3cf837d23721a0453582b711a105de038800314fa014c0bb8a9f1fae3dac9518347a816265c5354177800630e455340ed80062a32071ca5f31022962029c0e300a606740769055024605dc1a3840b2a4e60fc54d8ab5159a4e8448c440b81da014c0718347033a3e4c2a7906d14f24154091840b26be2992205c0ed00a6038c0bb83470a5a28342058acd0cae5eac0ce800306ee237a205c19d20aa048cc208ab51536098c06c90d6868f14b4bd58ad282ef038c0018aa881c705dc0718053081603b429697ab033a3e4c2a7952720da4154091878f068e2a6453b983b156505de0bb840b81c6549c076983f00a606747c9854f0d7241b482a81230abe14b4bd5800306b60ddc0dc840b0d1e4c846df8a950d363d3a205c78f08fe29aa071c05301da067482a81230a5a5eac07184d3081627dc505849113f9102e0768053033a4154071851709a63e4c2a7906d024614b4bd5857d0f1616445dd840a8afb2a64bec8a628a2f038c2be8053033a03b47c9854f20da415409184c50a5a5eacc20862f13ee282c50089f913fa) (ReplayFast.packedGroup 6 0x29c41a38a4681ab000c541806d81aa001406b870106b24044091875300da359c1d0878902d60b7453b8347ae0a4f0216ec78911f505ae09185610a2a3a8c52640d781aa00141ac901100da1dfc80f8e930c36188409187531ace0e842ad90a3032e007c00683cb2a3a3f3c0a68e45162903561c1806d86ee075c5448a8728161d4c16e8a8114ce0564290835d0f1a15944ab89532c2222dc45c88bb11862164822887d215a205483987a90e021c3c382864f14f601b49558a85120a126c3288a7d02d627ec85f8071248204fc268840d01aa035c304416b837a030c135822506de0b1c18f813d1e1a39ac0b542dd8a420d742b2872d0a56411c3c18a7b150a18142c08905093622ec53e887d177e0f44206840500e20fa41f589fb1c1229fa0ebc2dd068e075c0018a2f054a0e2c1d58863116642b48ad8a9283af0d1c0eb834f07160e8c77a41d780060b743b181cb148e0d1c00182dd0ec60014538940b21fa075c431406b9dba20acc1c815117e201ac9d3917087b712d437343478ec6001416e834580062a0a0ebc1590e8e22cc85688532a465484197860500ca075a18ad7d510ce4234a388a9885bb0c5416e838b0a3e15e41d6885f10c6219c42c88b3215a42342c285390a6e14cc1b982c7153248248ad8a77146a0d3c951431585ba1d8c0028a8885bb5884461886921fa0b72183d09112f10bd6a0583ac85bb1d8c00282dd13f6072c51e800303420bd45778a6685eb588445d90ad116622dc42783952a465484c038aed0c0a019451281d783ae117216ec763000a072c51e878d205a4ddcb1088bb215a22cc45b884f12b225542b282f514ce0e8c0b1875f13ce0b7451284df14f50bd61ca95232a422bb4302806503ae07e422e8a2485bb1d7c1d181bd069e3ee46d292a305a60b54aa0983922ca05449d394e90a9a561c13542cf896a57a213fd77910be14e429b8c16839f514c703850f05b9072e11c8005070505de6c388c529b6537461640758b0229a2002c377000a293452583770006291c03a8a490f1a15948168707024605dc1dd82ce82ef0ddc4a2894307421dac0018a4723f628ec0a8969d04fe034c34a86ad14824414521407580060ddc52385650a4225144a18905148201d44fa921d02da41cc489908d0b0228fa0b6c7010e0e4a94091407586ee000c5238521120a29043c68f5b205a22ec38381230ae605b451f400586ee01d44bf8981074205dc3b5859f039648740cc8e03060e00141ac89e314ee07ac49e8a348397073c505417787420ddc0bb819913c651520bbcacb14160aec5c48ea680eb01d40bb897d12f60e843b5859f039648740cc8e03000a0c1c1ac81eb14ea360451941cb87420ddc049822703962bbc6c6839514e9072e50482a1044e0ddc1d0809312fa25ec3b583bb1cb20e5453a92a31dba0544c1c82f900b61ab47b48243195a19dcbf1417780ea072c0bb9621117241143c687f9024606641674177ac4222e482283770f1a55ac3fc8123039e249c49289ff07421dac0bb809327820eec13f89f8839f0ddc1d082f48397000c4b6807512e20e843b58377062a066490e8e03059e072c18489e302461c1c0e7431580060e841bb8a0505eb024c1138d5880eb000c03a8ac9158656942b28913211a160454b40758f1a0bd403a42cf87420b3c1e242f58aca588481682f511761c04383865d0cb221f48568123154625d44bc857306860c5490e4343952a281ca10849d254101d6001897112da0ddc03a8a0503324874003822f28a901d60018ac10cb20ddc15d8ec70d1e01d400185731526182c24f816d11ca1b7203ac123161a1c1c76540519bfe2a62012ce772a4657bca90898d114a181c01280510fee01d218ac14907b90c1e1cf834d07890bee0748e090a1a065217ad6ad2c410ade6c484b5056d09fe2b9827e859f485c9839456856f2314732428593d6264213fc3db0e6a423c27382fb2b2d05de2b9876b0e6a0f6c27383071b6505b624f8071116621f485692a11e5103b61bb969d1eca4a8a05cd221143d014e11c8382809b338468482e519e1000e00193d900a5000e05c82b7173e014c07680b9056e01340018edf0ae259fc1b2816d0326066ca93902113a213f4281869520d25e8c2ae817b05b2389c5308a5f14aa30cc52c416d94e629a492c8a7481db02e48c382b68173014c9ec827f050a01340298003056e46e405c8a0913f627dc0bb89f916ea0e240ac8a030066050c28d9137075102e68dc879f0d0215c40c980b9059e0bd418a80ed150e2a14296875325b22dd43fe849902b21a5454080330ace146c9448df902d903b618a91b90ae2064c1a1852d0ea62f1496c8b752062546cc368723070e1a540c2847900660ea442f886110c62194427888b1efe42b4473834508ce144407684cb23424894380895b1c96259a1a2cf6309f213b427a91e726b22aaa1a1cac90586134a18aca5314be0b0c4688a5485eb295c53e8aa3154a0b0c1c48b7502b20ea454f88630286146c9be42cfa37229ac5288a7516ea29bcbec8a68817346e40c987f301720b3c17a878106860c5454343438ae219f43de920f0032002c0d581af019209aa18acda1152d0bd63f9806712be41dc55242cf94ce29acb1382ce856f01341c0427f80a64f6413f8053009a0e0400189ff13ee1d8c8dc836513f21d1c164938d1daa)))) (q (q (ReplayFast.packedGroup 6 0x2b02062c05b0006031456040f786b6607a062c37700b6000c523805b000603dc0628a0481ef19641bb81991b922314a2a40c5857619648b9869b044e0e6448d891f106e20ec4738251053603dc3d6405b800a016c569805b1596016c062878f1f162a22062c05b018a2b2a0b8c745073237dc29c9060818b016c0028ad300b60ddc0628a4c82833d7445b905f206e29da062c2a307325df2035ce0702a5016e0a0805b018a15941168a8480b701ac062814106ee016c0b891a5160d05c6035839d02c603140a0837700b61e2c2b285212c220c2445c88bb208a21f485696d12ad605c40cc8ac90e0e048c5518573068505c60ca951d02a5016e1a6878b201e048c28a83090e021dfc30281231eba22ec856887d0f161454184839d00b6066454a94211f2e281a02dc757069a15940b1906b032a402c1a4951d00b605c40918f5d11724114b688153149105c61a887572a6e61cc8a64141818a04fe29091772c2103160028acd00d60014062813f201e2ebc55f413f95a2147c4828aa920ea1c1c55f857323de598a06dc005151503160028a8b06ee1484b0888b9208a5694527406b818a01ac062800501b603763c6838d0aca1484b0897790b0e22e482f904530ea1f3a06dd76714f1035e0d08da6818b031406b80db02aa29ca06dc3770aca055451d95a5122601d6846807481af001456683770aca001452795a5122642342c08a9a818b00145428a8b0f1a15945898a670e9a43b453d40658c1a539a002c065000a000c56240698a7214dc6084005800a000c03281cb00d20e9c1c1823912de25ac3c680dd01ae29c455b81590a36031451782a5152623440398a0522c60f6c55680db154103162b4800306ba4aac27886230e021aa454986e90c9e19fc3d587ff154101a60e58065000a0e9c1c1800315821e340628a2f057e580442f886110c6213c42c9045215a4f3c55081d7156e15a4b0e87a90e0a1c3c328838b00d229c41d183511d3901a628d800312de25ac0ac8dd902e204fc0a0806903b20cbc3a7920b045605e41ba41d780065b2409e909515250316001897112da1e343a983a706ba06f41c581d7156e146c2b482f114e20e8c76e816325463ee4848884503c20b1c16982d5068e217c55080c510b23bf4a57836e85e306f41ae878d000605646ec83ad027a217c4308859208a41cc9e787a90e022a84327831f15260b1c22c836f140a0894061826a83af0d74001897112da1d4c263872d0a561e0c0d28a930c36428c29281d714e23b740b1929b05ba1abc98541d7800637641d6813d10c25b2482293cf1541072e03281d700062b0a06ec3512546037417e92aa82cb44a450f409b8e02148483a406baece29ca032c005074e0e0c002806500d60c54505406b80060e9c0d08aef074e502c2b285212ece5de415589f880cb01ac002809b12fe2604290838b00ca0e8c1a8899525462b2c16382ad21220594bbc4065800a026c1c5806b074e29dc0e591631566035c55e856100ca28d43f68a9880cb2af42b083a706ba06f4311822315320f6c0329641254d035e3a9928d01ad072e2908acb1bb2419c4e1813d157a5b24553409b80d6001404d835125460bf40e58f3d05e1072e2b283a703960e2c2909779055a09720e5c35125460be416982c707460d043c685652b460e2c29096112ef222dc45c82ad10b241144bc836f0f525504be4409b800a159403583a72816072c79e83df129a026c290909714450f7ebb3800481370d7495588210e02026a0e5c5650a425d9c5d6977880d700140e581d7159e25ec4be8a4b0a425844461976710d229d4848806b1591026e289907481271c0483a406d835e45b47c440058136001403683771b160d6c80887531ace0e84701855b28121ab403391cb03565e2c6ed91a3032e2c1428182430dbe4b7a036c09b000a0d6c808875306ee01b46b383a10f36024c22a8b0508160f7c189923f17d50f7e0cc83a128121d4c6b3855b0aae15343bf901f19ca23bc1ea81970486176423483de88ab0e841e2440b874250241bb87531ace5c143cd855b06b61adc2f88b3d0efe1e141898503260e065c0cc8afd04850f7e22480cc8613159475142f1a01e3a9204dc09b00da037606e8edc840b131c295806081bb60e4a4f81508137000c04d8a8281b7435c901880b01ba036c0a0813f0fc9035e3a9872d0a561ca4808919f05e20f7a04dc30901ae1d4c036852115121594102840514ce2a045128a7b02b201cc04d89fb22c629fc241947507d622e445d904510fa42b483991c9080d101639683e38a561df2102c56514ce2a1451281d9055229ec03985810c1e081441a88c287bb23b43894309861201b4a6b8a6728a22892184c0d700da0bc4184877b07ba25544ac913887bf5b2427283cb07c6002c89c43dda9ae299c5428a2502d70aa473a40ed80e629ea036c06d069e05ac00280ed073e1d7c22a878505fa565a076c06d0ebe05ac1cf80050fb61e6c3cc834f0682403ca04837719ca4b440068377069e2bbc0a8923101da2c120b5c06d01ae05ac1a792a305fa0d3c3bf43479f12008407081a120150b7638d927682d701b41a7875f0746058c95189e70ec20d0417e82d5307245940a8879b01ae410c80792d10d6e0f2c4dd80e912722c5206bc1d7150d035670486b680db01b406a800500060ddc1d087531ace) (q (ReplayFast.packedGroup 6 0x2a2c1be8025000606849e981cf1b3101860028379150a00944d589fa804b00141bc8521004a29f403080d52d0e29fcac188b71116213c8dc940b14ce05640988a870e8e0cbc53d8411052623d2098c563000a0de4bc6813114490356002837915160df451e814100c200141bc802514fa158cbc68a2501aa299c098d10b14f5035600283792f1a2894393852106a2403c53d877f1502123c03986052f2a0f4c9574061800a0de40128a7d150a035454585630a4200141bc8a85092a160c45e88e7117622cc1be8a3d0cb60184543807914ce57bc53d4079a3720012030c0050f260de4542837d147a1c9c96d91650d2a4f4ca2982a300c201e436b40d58ac6148424a91770b050096002837912aa04c438f800506f22a14098857701aa2a1c01291ef14f500960028379150a04c406a8a8701e2254c4ab837d147a15e454084c50ac23d7445b88b9117622cc856815314ce22948eb83e90e061c2c704802514fe194c34b8791082608a431c4153800a46e409840d5800a1e4c1be83790e4e4b6c8b2912d28a64f4c030866f06ba452c3bf84ff0c360352098c00506f22a2c0988a8512aa25641be8a3d028202de39380b6828305c45434131800a0de453d91771bfd02de2bb908480f30d748e7406b882a12a4b1993eb15cd01865338a3d30021d94512405b8d461182002c06b00062b1402d806b000a2b4a02dc05b07260184b3880b680c3016c03589a314ee058c3ab835100f2131c396852b22763e8c81c8a3500c22a6417c8073186d01e6035839320ce2af202dc06b00f22a240358377149a016c0b88ace80b7016c035835b0282048c263872d0a564aacad480f31c7d01e60358079016e2a24035837702e2293205bc06b159d01e60358079149a0ddc0358a8880f308e41a8875700b6058c1c1839d2f0a0d2417e82f930464aac3bf94b70b36075a035c06b00060014563800300d601e456180b7134e2a0a07bc67f018612d41ec40b7816e01ac1bb8003148e000c502839905425df205bc37700d6000c523805b06ee066403c806b00062b0c3a28227223637dc48d8175208a41b4ab58aa103960ada03cc079016e1e2c035876300b61afc0018a8312d625bc50281a107260aacc21906f0d421a7c42f905f0706446c3a4833d145e188c0de8d9f207635c203cc079016e1e2c03580031506414453840db835a0a1203cc0b7000601ac4b8896d15061e2c02d838d00f21c043968ab72c3a242482f87cf29261a545568df301d2313c20d907880f3000c1a8805b0eae2a4c541838d0706058c4b8896d01b606f4311913b1b4a4464b5e821d156e13fc03c94c7027a053400b817b01ee063c08c95d307ca303c550865509aa2ab444c90c720be5dca07bca9301d2043455695d322460f946078aa081b7000c549838d081e28ba05bc06b00b6000c1bb835b01b6281407b81530626000c52382a1148e089c0988a2f0c46558405b86e90dde231433384a71cba1a8c5564153800628141bb8a4706b64aac51782b300de020c62b40f780060d6c0b1839d2f0a0bf417c92ab145e020c66040db80d6016c001897112da0ddc523835b033203dc11380db0e361cac1898131145e188cab080b70b52054cc014131853a379c72a88c51a51036e523822714e20d6c955877f203e05e4517406b80d61484398406b826201ac06d41318aca08b40358131000a2a1c9c2924882631594116856500d604c4290961111724114b6888bb215a21f445b905f20ea1d8c3c6800505c627ec53d849d00e2254c4ab85c9270a446c3e784f909ea1d243a58633217e101c2ce84d107b904c62b2822d00d61484b0888b720be40dc53385650a42584445c90452da222dc82f835102c61d5ca9b864f00b601ac3c6800508da4e143e794930d2a29fc25780e9189e11cca3785570836187416e85bc80d701ac1bb8005149e469414d83bb00b601ac1d38377160a292c1bb900f02610a6e0358377000a293c02d806b05360ddc8d28a4a853703dc1ad8377078a0e1c14d812302631cb429592ab0efe3454098429b86ee14549c78a3a849b0794570422b84722ca40b98c2c83af08e40b688c517ae3184a2c416d98ce32845fe4153896a1bb43778617172d024e4f18d8c80d7014c0b680930f1a159400285212c2222e482287a9045601ac1db8a0d05423c4475c406b8aca1e342909611117241143d4823900d6054c0eb818d29b65d4c506422b84720664035815303ae0634a298b551c2233aa0bcd4d71c0e1d920b6c053012614841ce834d0682058c11c878d0aca016c0029611061222e438090452ad61ea4035819902f228344c28aa915a2089c150816d1cbe5474117800f1f110786a3a8a9a812708e4049838283af08e45ee40c5921213ec489409380b6031429080932c2222dc82f903702e229d20e5c23905c60fec1da8f8713c639146bb40938a421e3404981cb2c220c2445b870120be4aac81b8a2307c2020c14e8c6280d708e403541cb93f240dc48d891d208a214cb5993cb0e024aac4f9409386b614840cc8093044e08e480f8e071cdd031602d80c50332058c1db878d0aca1484b08830911721c0482296d102f205c46478a0882f30d3411c978525561dfc6a982f9296e003c2cd822f193e0932062c39d0472329a02dc00300b62b140628003000a016c56340c5818a016c0018a831f6a) (ReplayFast.packedGroup 6 0x3dbc16f4385a87e366c96e43839bba4d421c0c701201908160b1839d0a560d543ab9853040a0d221bfc3a1178a06649ef974103263cf4701921711e6359c8d1930706ce51743ac80e12166507427495630ee623f2067c4af06fe14340ae80ce86ff03a483490a686fb15dc704850522250b3e48e96e6837314ac39684c701ee0b3c7aa857303722e447c194a286f317644264377837a0a4a1b7c79305350b5616a853a86c700141ad89ce839300142d081c90cf248121a3d4c329ae1ba21a1c2a71d4d0cbe1d083be865b0e840cc83c282a30e8476788c702a10ca62de8323a1465bfc323863b04d107fe45d88b32a4618140ff432181e20f8207cc61b01f105c60b8905c82a7141c0a9431f800a310a18ec00528990c6e002952c862b000c78f431380063bb217ec603282d0be6002914284f715b413d42f58006114a178c00515ad0b76002910e859b00141de42bb800a5cf215cc0052d850ade0029114856300149b642a1800649fa14fc003114d0a6e00290da852f00141904295800a0c72149c00506450a16002831a84ff00141c24251800a0dfa127c005070108c60029344845b000cb844229800a3f020ffc005065907e6b8d8bd483af001439041cf9e6a2d620e5d78506c506e6002912a834f001456c4179800a3c020bbc35d09e105c679a8d7882cb07e40ff415b85fa2fb20a9c4fd16e105060018f16826307c441740d580063aca05bc4a1055e01a2056d1b514e502a614a8c5a80f3034c80e8ef680d31b6c36c86050c9e088ca72827080c300144c54025ac8e00160018005004a01a40308aa106fa291c1bc80a9044e01e450280cd034202ac0e78c9680f3000c012800506f201a48dc8a7102b22a0c0568ac30e8e149c1be8a47053e502c4b689710752217c427832b058e01e4c0e80b7098a2ada05bd687155a43ac54940ad80d2000c012800500c22a84b8981792f1a2ab455b8a93145e0f4c14740a9800a0de40018025150602dc561852715820184550837d148e196c15c896f12d60b8c1c582270756217c43088631072213c42c883711660dbc128824f015202b406a8a710e8e3e640ad9523059a496cba540d5800a000c012837d148e089c1bc8a83071601a43c98edd231e4a6a05bc003004a00141be8a4706f22b0454182b900d21e4c96d916528a6089c05b835d1ca902de5388a471b2628ba034c005000600941be8a4706f22a0c14f8069158e0e34098978d145e02dc53893cb109e217c77d40b780060014012978d145e0df4523822700c22a848078351156e2a4c0dc83d300e631a47348e1d045d01a60018005004a0de45418ac706fa291c06a8ac080c3000c002802512da018438f8003000a00941bc80610cf60df405b8a83158e0e3452381a100d102de002837900060094541837d148e0a7c0308003000a00941bc8a8312da25c405b8131958e0e34aa28ac280c300141bc8003004a2a0c1be8a4715820ae42bb822701aa2b1c3c980610342361c5c28bf280c3000c0128ac1000a000c012837d148e0de41138a8301aa2b1c3c98061176615dc4b689710282382488981310a1606043ed4141800a0df41bc8003004a2a0c52380d5158e2a4c0a091b914e101862bb8fa1118a01820a0c003004a00141bc8aad0d3a15ec541815906fa291c113838b0572149424283eb02820dbc0b283750a7e150c0a941658af614f42a0815388b6223c44a88a9107a0ca414b414180060014012837915060df4523838b057243cc6f64131882a12a49f5911302fa05ec01e802081ab0ae458140938732314a03cc7b70cea19a40d34069844e024c64d934907490186118822f29b6028422885a1000e277c1f24025800a0de4012806100d201e4a05837d01aa04c428f879305ea217c4338859211a05dc8f685850e6615d4a1384790a7214dc2b1965721763cfc1b9895f058e069a098ca4b14ea14841c483ad10be219c42c908d02a50356002806900c200941be978d18e205e4b9585210b0a230c434816480f300148dc8069804a01a4098807920ca147c012800506fa161429b97612ce501e60348079004a00141be829f149501a603c8025000a0df409883b310be21640a08a4b0a4201a4bbc4079800a0de401281cb00c25e341be807901aa0ac452789a31475035651b89a3144501e63cf807910be035482f84cf09c65dec09e918302e2473481b894c83970014030916f0a26403c578972b0b0a230c434978d004a0df40b2d79102c9054e034858482630e2c01240d590be219c82f908d1eba2afc81b8a6e80f30ebc1c68a4f2bc228da030c00506f2009403c940b06fa035403083af10be2164433908d02ee05e40a9813082f300141be837909c6460c80841779eba291403493f480f301e403041538a3e03548cd885f10ce2164846858500d24bcc524413194962b242909091071609fa030c00506fa009406a838b075e217c030905f028204c4271813d201e0e2c1d7885f20be054c0b8ca790a4234b20a9c78f206e3f0a0a0c38b075e217c42c851f2cd25de40348a4e82632b248b98ad081ab0a7c1568a4880c3217c433905f211a3d746d58ab8804b00141bc80250006068403080d5000a0de44aa837d147a1c7c0e797de81ab00141bc8a8b06fa28f40a08061000a0de4001802503420df4bc689fb147a289415993d302ed0186002837900c2))) (q (ReplayFast.packedGroup 6 0x29e2160c28d07f601641609741076742d456342c1851a01641fd8353058242d4857974115350b06153974114190a3602c8037051a27cc5178a311446441c4d58a36851b016401b89f3145e28c47ad88b720be5d0481b8a3680b300dc02c8359069a0d6c4f98a35145e28c45118a330aca12843a38c312711016601b805906be0d4c1fd82c1051a29da160c03700b20d7c0ac82c1159e2b0c504856516b50b0601b815900b20d7c1a9853307f60fd43a393e705822b1456387092c9a4dc40c98d6711f2157c42483b3027a3d7a160c15927ce0b24bb28ad307421bec41f40f394164f14502405993e6288451a8a2f146246a42908f5b146622ec1aa90ad144650ec925403781e6016401b837b058219f414f8e350f2e0c3490242c181e6016401b835b069a07b427684d300de0ee456482c12f560b445e18a970c1e31721dcc34d077113b6079803700b213b41ad81ed141a2b44566857900de1834bd582d117863172276c35b069a07b4c00822d061a58ba1dcc52713e22e9c5394059806e0d6c1a680f306f6016433e8e350e020c3439993b510ae048c5a080990d761bb437484790c0a5d041dc853b0ace29d42768a708acf451485687f51176240c9a3930f158514ee504937513f113b69ed856127110ee65638a0d0ace29e202cc35b069a016427684d30a6627c453a8a71077229ca299c52109e3149c56144ed958e28345688acd07734f6c1dc44d3940e282403289f880b35fdc276403781e600dc02c845b833a40c202cc05901e600dc1bd81ed0cfa1efc3bb87790eea3aec37486470d76481400381f487570dec09181c98e4a521427187bf008e1a1c988405981e6072401b835507560dec3cf81ed00b2133c0a7851b08b627dc4f88a5088b7050c15393671032213c22d986914e5116e1608d4287570dec5638a0d14f22b348db96cb1552158434396e102450166091977b098e14ac2ba8725290a138c57b87c10f7e50746e78fbb1656011c7b3879702ba42ac6f48058854f42d44fc427b8cfa14a4861827b233100de0f6836703ca00da042c06f010900de0f6836701e60dec1ce80371412058c0f691af054e2b2201bc0f306f607b41b3839d02c600dc153c67d0f7e263c75d83ab032d00de0f68367006e2814560860d058214ea01bc0f306f60e741e181c9054e116c01b853e88b707b4566857900de128463191bf1d810a9e1538a0c8773147c306917d2d690a9e28f8ba7140d072607981ed220e5fdcc0082a716ea053c09181c9006e0ee20e4c37b0cfa07249079728877307b468f8d7f02862772153c1ed08b50a460018db883cb000c2b541c98032002c0d581af2b42032433f826881e715f40e482910a5a0d541ad800303da079407983b91ee61b1a079c1ed0a5a079400190570246020c2698a0b01e60a9c0378c4089a707b404196e313f24d7c4fb449183b229e222dcbc706cd0a460e485330af615f41a681ed08b60a441dc937b20aa0a9c5e18123092213c42694291854e0a422bed3d903910a4675c8399052115ee01b80d503910a460f6829114f114ce29981c88af328341608acc8a67000c299856b873a4b32148c3950521159e2b093168a874f6c9e2454195a629dc85a8a6288b3294453284558a4251020e4c1c908aa0d541a68ac514ba2b0c2938bc72f3a2b1a22ac45506aa0d345e38459054e2e2222ac355069a35d422a84588a7f0e6475c453d94c24d845324459941a0e6422c453b8c5a3b120e4c1c9005a0ed40f68a0514e21454153829183b20a42283c2a709e238da148ce331192530ca608e591d6e0a4467f41c983920ed45c4899f0a0507260e483b91b4e140c1d082a7064f282c22e8a0c839307241ad81ed1d66140c1ca8c7b1192530c74082791e5d07260e483a10a0e07b42788e3703b214c20e4c3270392141e153845a8a070a9c4fc445994162834504845913ed072628181ed0a66072428385ff2e3914ce0f68366864f0c9c292853194ee29e48d28a748a4b0e5475c43278a0607b475c8327039217fc71b81d90a0f25444a6876a8a07141c2814515872a29c2283c03717110c9e0c986fb2bba1f6c74c8e370e86379407983270a3e15949b88a508a0700dc75944fb958e2b1422e8a7089e32324a6194c11cbe3b241488d0289db369c01bc2a9006d13a6238847307da3f9a26fca371442406c51744d98f7e5c3413841e583ca535cad4859f0eaa5c043be44d1990e31fc2688c2689a7318cb9b8df0893312c433f856f19d91246185830d259e2c52246ca21146a4d7c511445b941627e4504845b141911fe9e68a3688d32aa4566865715a50166ad488b52fde016403d4467aeca2b4222ed3cb07364e04969445ba7960e6c429891d2451116628f87cc88ab0a9c75942ff85fe4264272445388923fcc22543238b4216a4191441b892a1b4c71696aa837312d400280c32b42388433f8c0f133606e40de86f115f65d120afc52b02bd0a4e00282931ec209a2209c2a91a8510467d28b74881f123ca15440b81b22702203c4b902550f961d18994838f00140e343e1849e00b21efc1b103560a121eec5810936183cb3043db832a4e7c79743d997123aca1e2c51f174d0ef6a608e4d2b5103be8af87590a1e14042b983b3283a276439c814b1ff2508c0779403281e11421d9c5010eb23fb21d5c6490c963c544ef93e88753) (q (ReplayFast.packedGroup 6 0xefa02cc05913f2140c042405983ca016419341e5806e0cba0f1c39d004a27820ecca3514465d94510411b806e36ca06dd5c701b503ce07989f680cb154c8ca85fb2cc9017e0a1884080b307642834037806e01641af83f506a60d641fd811b01465ed4299837f0a8201940b3854300bd046e01b8199195e046a0b3ca75216a2b4208dc059006e0fd4bda83fb06b20d4c1af853302361504032805f005a3dcc1da93df05b23b8c2a18de4823701641af803707ea0d640c983a127be1f749838d67242e468c3ae941d2b2a512a077c97112fa2544bb2898081c70dec01640658f1a5ed429c856514e22b0c3a381590592145487a405f94e24f845614059806e017c00197b5033e048c02c835b06aa272cbdb90310a5a4b0c90d854d095a03bc246921b08f20d6c961903106aa048c03280e315962a645318ab30c1e0fac40e40e38a36046c03983d301c61354217833b113d038e0a180e32cb1046e54d8a69216a2952077c63d0ea64b640fd8f8d04da09a476680bf03e901965538a6b26be295a02cc0591466016401b805f2f6a048c0018a2700ca028c0b395b70c5a30c48ab8a2880cb289cbda8123033e000c51a870702ce28a4b228a3123aa12dc1e1854b0a9a16541c384ff0a0211fcb4d87d90b7228aa02cc0ef069a00dc02f805914ea0564bda8123033e059c5528a9727b22b443a6842d2a4e2ac202cc0ef069a00dc02f97b5024613140cf80030a3201642b880a302ce40843a08d632b6e11e41688c3102364f6c0328a692a7629aa032c15903c601cc9398aaf00ca2ad20f1ca9b00ca2a5208dc0a3033e40843a082d109fa15c41a680030f2608b4c009575061a4e6445a811b04cd0166bda8123033e000c0b383c3070e4f649ed805914ee2a9c54c8159085a549c55940598e0e43dc53c8aa9153601644de40ef80be07941b3405f806e03bc051879f0582017c1aa832d03c62b04563828d15850cb651b8a3114661e3c29991e51256289a0f1c03701de028c160805f06aa0dec0cc946d073a469c0b1906d01ca11b49ef86b90aaa078c1968ac90a3e30c488f432da34e0e741e2871907320aa475b41e38d72260c5668ad12742550430682a927723b0c168969280bf0b0401b80ef0146017c1ad81e3145e2b045388ac700ca2b0a0f1c03701de028c160805f06b6078c5118a7914e629d4146c533174d078e01b80ef01460b0402f835b03c628dc1468a3283c703bc160805f06b614cc6cb803706b6028c1bd8acd15a25a3c480908d28722aa434380c3038e13620e4c52322fd017e160805f02d728dc51190b51441017e01b80ef01460dec02f8a5114e60d9c1d581c90286053c209405f806e03bc05182c106f606641b3805f02d6297c85a8acc80bf078ca60805f031e0ef43bc90a085835d04077410b8ba64fca077c0ef069a0d6c0858f73059e0b0451a8a7715a62b3c9899252859f13ec51742c181de0d3408580371ee60d6c0028565058228cc51b8adb144614cca7393ef18622eac514848f144d0b063c680ef069a042c7b9835b058229d453c853322fe184453442c181de042c1ad82c108ba2b42160c10b01de0d347b981d908ba2bb442788f725c62a6a085c0ef006e001419640ef806e03bc13d83550a82042c5108a5108ba2992085c35504f615043c698770246131c29582c1216a288c7b995a9021631ea160c4c7033228dc53c82c91ee656a4248810b1c7509ee1d08d7c83c329741d98a7082170ed401640ef806e0d9c0cc839d234e058c8368bc701de2b44561871915621e3c1cc94b3154a03dc1ed40ef81de2b1452e8ac7155a1c24299941a81df147c0778a3515a62acc3a28399223e56143068aa701ee2b2a077c56501de299452c874524ea2952077c5652d764f144898745211a078455a4059a1f2518a01bc059006e0fd429480ef2f560d4c1af8a750a4e0fec53b93d92f3a29e2077c059006e0fd429497ab00b200dc1fa8d8f07f60d641a9835f00063d5c16483951dad00de02c803701de079451140ef806e24fc4a08059000603bc167835b05820a7c33e8e35056209ec8ca8a2728760c3409182a115f64ed451484ab014e042c51542c194665d0416042cf81de0164192845b06cd03be01b8059146a03bc1ad82cf146e0e5c0ce847f20950b3e9ec8058858328dc146cc3129cd03be1928a2106ce4d7c091819d20ad0166077803700b228bc1a98a7080b303bc02c852105820d7c1fa835306b20fec53a8951129a46a453b837b0cfa15d47ee87bf2f8e29e4380872f05190b0629080ef00b200dc5118941127e0d341aa8bc7144228cc51b91a9203628d4091837b0cfa15d43df97c70e021cbc97c933315f6240423c846681df056402c8037058228bc4b8896d06be0fd41ac83fb15861d1c077837b0cfa15d4ba087bf2f8e2b1c397878925f20e5c9bc8619059d03be164815907662b143c68ac30e8e131c19283a103261bec3ed87dd0a2a143c3568ed721ea03bc1dd8175242e2e52160c05905820d7c1fa835907f60ee41bd867d0aea2bdc3df95d709a50b3e3748853059d134e19282db0e020b2485a8e9915a2283492e91d7020a2f3a233d08d23d90ee616083fb06b20d7c85a83b908ce2b4a1dcc32507421bec44942c1806e27cc0ac91c7144d0a363c492f9132618649b4405980b20a341a982c114e627e453897411356) (ReplayFast.packedGroup 6 0x3dc35189bf154d05ae02b80750146057c079854082bf036c07980e3006e015c03a815f0c4660cc05180f90332033c1e3806702cf5584129826104be3ddc37486bd0c8a400c08a92e52a05057e06d80f30581055653a8a6914d6147c9ed955e82932a5c2078aa4827f28bc52e8e3914e1038e02b803701e6608c1ce816b00ae01d40cc8037078e608c1ce80e282372b1c278979c81e7015c01b8e0281c70524753825304c239bc1a382731c7d01d6071807481df42d4539407580ea036e02b8037309101d603a80db005a001400181e080eb036c01680050a8200b406d80050aca01d45328a5114be1e2c1cb903712362484822908d0f525aac367977c80eb159406d80ef14f229cc7b980f300ea2482077d0b5006e036c016976502ce0b24002811b027e048c2b9852b25e23b5206dc02d000a2f1c01680050326036c3a98d6681b700b4002800300ae00dc06d819907424f7c81a814b00ae03bc4a48947243903be1d0805703324f7c16c803701de48740d585a71a55036e01680050326000c02b803703320e847c381a702aa1ed406d921d145e071c0dd803b13d905561d0805703323e1c0168005032600dc0af8155038e06ec4f6803b010200548d841bb8376189c2f987e0838f015c01b89eb2b923fdc90e8007017e56d413541a78742015c0cc802d000600dc17d8067038e036c90e862d034e28ba06dc1ab01b5071e1d0805703320bec033802d000a00dc0aa921d0c5a057c0d3c1fb13d9057e0ec8a3282ab06acae389eb127d052657094bb198104fe290846915522b3424a82988237227453240f38f164b4c7de87ce81a7186c11040b78eaa2ce205acad51d2102a6bf482a08137154c9cd919480af038c02b4085a7c6500c138407995da1814624406da7d208da030c1bd1891015e02b806d006e35ba02bc06d00c2015c5628a0b16c229da036c05700f22b4c069806c80f32f1c036c0570a82015c03683a10df600dc7138a7680db015c53140699f8a08da02cc0030519015e01b805700060efc1c3932280af016401b8069013600140de806d0c4653ac10e805700f201849094079806e188c374866d016a177c731406d80da026c002808480db01b402c809b037a00dc03c8ac7158629c49ed8397206e05649ba891d0e02214c873828480f301b404d8059006e01e40aa853080f329e4568851f00f1026e0348059006e02a431192bf0136058c1ce82052f0a31e49eb8009258d026e01b805900d202a495f87010c4603e4036809b158e297453882c9072e1d347b1885110920bb40d99560813700dc02c80690152026c95f40a980da02a45638ac314ba14ccbce40a980da02dc05480d3806e4c7a054c0a915a102de03682c0815346a4532406d806e01b4002832e80db1f7c02c80370742069c37d806d14e214548778a5c80db09340364079ac421d1c45d935703fd01b653a91a914a101a603c80b7073a034c0348ac1158e0abc29f406981a601e405b80f300d22b341cc93f72f0622ec27c90ad0a42145a034c13f055e12840b18037073a1d5c1a480591f725e142b28761068226147ad878d1172230c45e9045102a239c08d8005037a0b4c03480a90e020c0c83c87a30526190423481c700d902a615787571f720b74131926901522f3208dc52114ca227483a829902461c040af846881e71594030853d27ee46a445b8ad122ea2b22069c0b7140a079450640b780f2016405b897101a62f1a05bc05900f20e7c0d380f3006e159408d8005037a4fdc46188bd102a239c069897d0a3e02dc4bc40d3873e00dc0b182d5037a00143b08ecf06821d7c7dc83230652138434285dd0baa0b74b5e80391f1250dc9dc40b7894202dc1578695130e034c9dc80a72889046e5e3807881e701e41cf8059006e058c3b092a31d9e069c1a0875f1f72249c50480f3000a06f416a82d306460ca490285dd0baa0b74b5e803900423e2404a93b881e728148d489f680f300dc079807915820abc753407981e601e408d8a79135629ca08dc3950236453c566411b872a0abcbbe932281e701e45028a0d02aa27e203cc037074203cc03c8ac1055e145474e407980b20e840d3803700f229cc5649765072a046c52f40798aca03cc02c83a1034e00dc25082d1129a254453a82af0a3e160c45c88c3117a411440a88e72212294400281bd016e01e434a869d1ede29b418d813d246a048c0a483050a1a0fbc7c443059ef211dc2ac80de85a303cc1d082af0a4903ce02c83a1034e03cc50441a791e22f12079ca0513f200dc3a380f3072a046eb1081a71175016602c811b0fbe28dc1ce808328764d320afc57302bd046e02c8a350236067402c8a23145e15941688455146d0b4602c8a23006e09361d091fa83eb0f4c249840c80b30164001811b076e001401b81f5178a093403782d102c65e141828c7900220024abe807b19810c163ab9023201a048c0a78083198210ec26842d1978a0934037854105a22b1c5f78a7085a31e3429083090e021dfc637972119c509364fb8a0b140a2274182878d0a42048c3ab8381061107d602c8003000a093401b834303e90b062b284592352059a0faca0b03ea2832126c0370236016400283b711a62f1c0c986fb0fb62b7c3ae824d04a65182146c0371dd907ee01d89ea83eb2814504911d13ed079609f8a0680b30164042c39d006e))))) (q (q (q (ReplayFast.packedGroup 6 0x40fa0b3c26f288e02e20aac38905920eb442f886710b242340aa858482bf1e4cc32415182b24d6208dd7351af5041e1c583af10c621f47c58eb50d421a7c41888af03e903560b1839d032902e605c8107147902e605c80d50732293a06ac0d5033202e41c382f727b229345238061147650941668a3906fe2f145248a4b02ce583a083c107149e0e3405c4107817203541ca838b1476046c51e40b9820e054405c817902be09fc0d3415f82a25d0405cc17901aa2be40a880b9148e018451d914f149d02e60838179017229240a880d52f6a28fc81892c324362914520868f264212b41e98f3b14864bfc7f78171218a293a083c1790172292406a8a4b020e291c3408a3f02be59147e58a40820f292c0a8806114761d1c28f80b9149203540b39425020e5d041d08a4d05e25c9c51c4107817229240b3817901aa293c0838af88173054406a81990172292c0a881bb06be05aa0ddc0d5014606ea05cc17901aa054405180b9037709fc1e340b982a202e45238061147603540518a4d2eca05441fd816a82f305440cc80d482d7054406a80b9148e0184a128a3a817303540518a4d00065ed40cf89cb26f6291451f8a4b078e0f0c52087071b1e02e20a8c151148e1a043cf800301aa05ac25b84b326c905c6340842b0d3205c20b5c151148e05ac0018f1a82e32464522416b82a2291c06a819b2a4e28fc521848508f629249bd8a4082a328f40a8825102d6250c0b38a492eea29340b88a13148105ae5218483147d059e24d8a3e82ab14e429b837282a35b0451e41078aca559a06ac107149e27d406a8a47147e12740bc8a3b0e9a14741cd816702f228ec0838a4f07361d344fa80d5148e28fc24e851d27de05ac52481791476041c527839b13ea03545238a3f093a05545258151128a250c2b18565148229342538879239a3cac1da825082d705e451d8107149e27d406a8a47147e14744dc4167948a15849f7410793ea041c52482af02f228ec06a8a47147e12740aa8a4b072a059cb3d89b11479059e06a8a47147e27d40838a49000a05ac0aa8a4b01aa28f40b381a784f60f02083c179147628fc083815514960354523815113ea25144a197130d5a2fec5269769000a1014bb38b052e865bc451e417982aa292c4a2894302f2069c1f28a4e834f28fc4fa80d5148e018451e914928e105e65248a3f13ea03545238061147a05ae8889470820f05545258753149e1d5c0838a3a82ab03540b38155149e05ac51d89f521a20e847998da682d705545778a4e82ab1d1406a8a470a3e05444fa8943020e28ec0308a3d04a20e3491b953121aa158c2508a4d148205c45244107a06e248484680d5148e27d4a388a3e81ab03544fa8107149605545828a3f02f2293c3a2815f0d020544890816a820f035451e819d02a22e7429686810f3e610408341798d021e7c0a889f50fe629240bc8a4b173a1a3c99082af1d8d05e60a887f31492035434089f502aa057c5828a3f2c8a05aec228a4081ab27d415580d482a3290c0b58a4f02f2291c0d389f501b205420d3ca47147a018451d83a102ce43420bcc16b149e290c4fa80d9000627d49ec8a3d034e28ec1d1838b02f236d20d3d3d9147a3ccc1c79815147d05e668981871e2d05ae52189f502d6121c51f416b81b21a8c0b581790f9628fa0bcc16b09ea209a0b5c5370f161a042058a4682a30e9c4fa8f33091605448cd416793ea291c0d08061147642bc51f415f948a055482a819b13e9055651f815527b228f417785290ada28f42048a1f00e203c452485290ada000c8619131062631d451d834f2479055652786813096554c51e415190be219c445908d09d5052605e841916e50186030815106a6052451a83d9006e0a74526414980c2441c0a4803702aa066457c4155806e05240a88353143e27d403795b9077600b20a4c163073a05441a6835306aa441c0af80a307b215fc0aa812302920acc26f8a3282ab00dc2ba943102aa35ec805823b049208ac6cc8ff31b91057e0a8835306aa441c030857f065a0a741ec815082ab00dc1dd838482a305440aa839d070505561ce815103c611041df4151806e09fc0a8839d26a105460a88061263e2b4a0a4ca09141a406c4fb411b83320e745e3834d05e22f2a07cc7070e22298207bc547019903ce04e939481c747e425a963b0de2187c99a40db848a397a03cc4ef1ffa377a03ac005005901863cf803704fe00b202cc30105fd015e2ed8c4a806f016402b80750146018456280db00ae2c0403080db00b2015c03a80a3006e29c47018363158e145456192d3123a22cc42982cf037a01e4a91406181b6001402b8075014600dc0cc8e03004a0d8c7b98061159e2b4c28f92531242423454c8bab21362a9a030c057006e01d4701819901b600947b9800506c615945d5852100c21e2c0aa92d30e9a056422e891d1242245c45990ad10a642340a481792a46475c195813d0e020b1c0b78285080606f4513406180ae00dc03a8e0301b60d8c0cc8025000a15945d58f7314f22b445548a9b081e123c45b81e9109e18143088aed00c228da06dc0f300b22974079805900ae01d40518ac501c6015c03a80a3006e066470180cf00ce03dc31180f9078e036cc19816681ef015c01b8e0301e6016408d8ac281e7015c03a80a302be03cc569878f02d60664067906d1566) (q (ReplayFast.packedGroup 6 0x1ec0ab80cb029a00dc0b3414d800a00342d280b903aa05b203dc07b019716cc00d823680f7003400d80151e6a032403d867d037501ee006801b002a3cd4064807a818f00dc03dce7b017100560a680c7001a0054493807b049e06840ba407b819601ea0a6c14d00f5035eb4d846c80f7169406b85b30d1225e44c089610cae05c403d85ad0b4a18944db8f4882cf06844b082031939035e00f806701ae14a4a3440d780f6007c063857302e2019c1e583cf0b5a06dc06b81c7089619fc25481a12bc6059a06bc1b7018e25c40b8852700ce16cc1e685a52d421a544ac89812c2222dc82f926d130a4c6c345897901860ab406b41b7818e007c2b9807b02e2019c1e585ad0b4a3dd45d286250342059e4db8dc6818f031c0db80370b6616943488deb12e2007c1e580031342059a063c1b7006e007c006801b038e031cbda8970836f260403081710a3e00dc05c85b30b4a25440f081c70d2225840db8979287222ec459964d2d1e25244a0800506b22f6a0dbc067036e12bc4ae90af124d071e00f806707960f3c2d985a5038d0786033800d079a006c6f58e09018d071e2b981c682e301ec4be4157803e15d41e5800d079e132400287b7247204cc27340cb803e57d4033401f803e032c00185b700f616940ab81708197032c00fc15700f6003400f801b002a26044be87072a69032e03d80cb02ae16dc2d28737049e3c8a065c971006e02e40f180cb03c219644bc41e1806e16cc2d2815701961a2c2db807b0b4a055c39b8f51135a001478f40cb83c600dc2d2815700ce00342d9801f079a006c00a814d03ca4c6c065869129c207820f2c061024626145d8895083c7055c4c041b78796334a0b8c7371e45055e0ab8171024606dc4c2846d006e003400d80c712e201844a8892703c650bc9a341e387960f3c23c849716d625820dbc171006e02e4033800d0b66007c00d85a5002a15c40ce93830b265384252868d193505c60ab807b130a25f4881895882af019c00683cf003e0f3400d80152e82055ca9a897112b23d74461886902e25a6c79f91b9124e257423c950d2f7505c6183895882af16942d680670fe601ec312974112f225f44ac89b724cd01ee0b880370036055c2d985a500f61a346f581e280f701ec0db806682e301ec0338171036f0f34704417182ae0f2c0b8879f12b225e44b0977b055a3afc1e9895c82e305c40ab89590b4a16cc344897912c2260415691ac82e316940ab85b30d1205c44b8807b00ce0f2c1e783cd01d211dc301895912f225744b089810d2a047c15686570836317c2008ebc82e3055c03d80670b66169400184ad2a36180c23786892436043c9d381ba82af01ec0a6cf3d08d901ee03d8971124e0534033962b095625744b084931e5901ee0a6807b00ce15fc290815703ca1e2c0f489311266584445b88b920be3dfc822947d072624bc3e784f32f5a1a54295846f1406129c0db85e3126a05c449689292776269409e835101721c041bb41e980f625640f28b9b02ad07964c28157001a00540a6807d00f616dc2dd85a524322bcca04818703d224c4bb39839125d055e0a680670796055c9b5898082af055c267977a82af15fc0068015029a01f41e58157126624ec49a8a0302e20f4c0a18c7f125a173cbc689c882af25840068015003e006ca9a800d002a01f41e5895d00e20f4c63f414d80f6003400a8927029a14b40d081ea829b01ec493897912b205340ab88c310d25eb48248950829b07d403d8927029a04f44bc81e529de25240028959127249f4bd6895103f615c4c3687c1130a1e241c841fb92c225e42d985a503f626020fac927029a04f44bc81e529de25242d985a50e4e26040fa927d12c207ee3448657062907d6493814d12f204f40f294ef12921c9c4c0801f002a003400d95350e02242c0ab41eb80fa07a6add895c83cb249c1e584cf0a5661f44b284e52ef6055c4b087011172195c82287a482af25c4c42936e829b003400a807d00f6019c006801f003600544bc8157034261f429697ad029a54d44ae895100e2127c0ac8c23240612944b0415780ce0f2c006801f003600540ab987d0a5a163c0a6953512c2348c4ae415792f225c4c42852126de22ec856939112a22574006801f00e242fc60f815730e605320bac07d0982257203dc07b0b6600dc00d82330b4a05d434581e882eb07942d98037003608cc0f4802d09920f3c01b89850172003400f801b002a110491c89a902ea32fca9941e9806e003400d80c703c101ee2d98037003608cc00680c703d207842d98037003608cc0f2800d0b4a0ae40ea807b06be188c963407b801a16b400a807b03ce30340fa86e503d507d600a85ad03ce003403d846f183207ae45a89c883d316cc01b801b0466003406380b90b5a169400a839d03d607a40fa8603030e01f4a8181d1165107d637081e083d300dc006801b018e02e403383cf0992169400a846f15e6129c0c5807d2a0607440f481f52472090a0fac01b277d07a62d985a504fe1a440b341e58b6e16ec2d281e524320e84a0441e5ae82006c01b822f001a031c2d985a50d1607820f1c23303c300dc05c800d0b4a06ec121800503a9076601b827e838f5b4c22584a70d15059e2d9801b0466059a0ddccb1034f09b405c419585c20a520bcd72b23b905c649a8a03126e48bc499416b887e) (ReplayFast.packedGroup 6 0x3ca042c0850171038e11c80e280f308e403c43c1893202e21dfc9d7017106e60dc80b8806f00dc05c43bd8472362a1dcc23920b50c0618080b881ef08e407b43b7847217321dac23929a10ece25d80b8875f08e49e943ab847249e21cfd201017105de0bb80b885c30b8405c439d9d7602e21cdcdd301710e6670680b8872f4f5405c438f84722e620f9c23903e50e1665180b8870708e4718438184722fd21bfc23923e50dee11c8cb686ef08e46c14373acda02e21b3c23918d905ce11c817286c708e4b1c435b847242e21acc2392dd50d5660780b886a708e4bed434d84724b221a4c23923f10d1e11c9466868708e499a4341ad7202e214fc29f01710cf611c9580867708e4462427b84f602e2197c23929a50cb611c925e865708e497b432984725122193c23928190c8e11c8fa6863b08e47d043198ce602e214ac6710171098613080b8837f06fc05c41d584720752132c2650171097e12f80b884b3096405c425b84b602e212bc2570171094e12980b8837b06f405c41d1847207420e6c239039909fe33f80b884e309c405c426b84d602e2133c683017107060e080b884a3099c05c41a5847209fa083c23904a102ee05d80b8817f02fc05c40cd959a2ae43c5987714be15a41c6810720a20cf45648a73146214b43ab81a508c641bc5578861217a17b2033c6870171007e01280151582019c5658a85159a2ae428d80cd003e067e564810781e200ccaa3401f8a5a007cc2d835d14e627c451840cd95722a8c52f97d91529019e00a8ab91582009456680030ff603345518067047225dc4b9878b01e2146caa9838d067a00cc837961b10c21c3c3829045269e2a54a10810680cf1e7c0788067017106768ff800309c61c94a4287bf008e5e3a06ac0030e4a52146e78b8c804b009456080cd159a281c06a89c71545035654a8b9f15960e343c5952722462aba066c0151509009650380251582005456480cd01aa2a12061c0c3017103565668a952a4e2abc2918745072626741fb87d1154630c4491968910d2553c05c40cd802a2b045648a5f150a2b3454a87452a4e2abc0668ab91366267455140cdaa4e2abc3518ba0804b2b045658a0715922b343a2819b1f96009455191211529009682a8ab8802b2b040cf8acd004a067400a8acb140e00dc06680b8802b2b243a2819d159600dc05c801514e6216c83640cda5862a8c34780cd063100960cf8acd004a297c85a8a73006e000c0ce839d20da03549ef951d214231e45a8402592ea0e9cb2f829515022b2428d819d004a29cca10903702b2006c932431b80660ec218ad47115290c4e1648a708613050c52e4307859227e2182c0c104910c0e1d68867211a37fc513409b8c8e07fa006c00d01350196006806480d700340354301801a17aa17fc00d0cc50bee006966481bf003406f42f9801a39ca17bc00d10e50bc6006928285df003483842e1801a3bf216ec00d29450b560068ae685a7003473c42d1801a42aa167c00d0ed50b360069224858f00348c242c1801a348215cc00d26850ace0068fdc855f0034afb42a1801a0fe214ec00d2f790a660069138852b0034bab4293801a4872148c00d22190a3600691ba81cf00340734285801a2c3a13dc00d2a8109be0068c3a84db00349684269801a4cea126c00d250d092600691b0848f00343574233801a4652117c00d104108ae0068906828f00340a341d7801a075a10ec00d21d1081600690a2840700347c441ff801a16f2010c00d0041067e0cf829083f7003459641f58296053c023969e83e306248438b6683070034288966503063df20f5c1d9049d07a677a82751cdd0796806814e809f009c0f8804e83c7003459e868b0b6a18ec73941e19a9e3b441748f04838f11040ec41b1806e02e464c827e835b5c645b341678006420a062c00d00265eca00ec67d0171004e0b38955003a004c0b3824e803b004c4bf8947038e06bc0d5838b018a00744c140c5836206b483e894c802703144c19103002503160e389470a4205548dc894c803b03142b296d10c9e05ba00ccd7b1b5e0b9c6e64013838e00740058019002625ec0a584e32cd654d20e3c1c712d906b63af81ad03620e8c0b1834a838f251c0d581b1001600740a580032e6506de59d89e8832b06bc0d595a1275e02e20b7c2691bbe02e20b3c16f02ce05d601b8c99017105c61398dd682df07640b3c03721c202e20abc9c512390536006863b0bf246542de86f50f81035e2cf917a8197003407291b100420cc409d40c78a9a4fb2055c037118901ee006800500c200dc393835b048e547c1ef85cd0baa476c03d8b8f0cde19040638c15213e065203dc31d05f23bac0e8401f801a25d400287270f7e171c8ed8ab90a36007c56085610b0a22dc82f916f206e29ca00fc00d0f7e171c2b8852d2ec5005600a937527b22b3200acacb02b2149c384870714be2ae4002801f150a005456097b5141e04f4a10816f0fea240ca918c3106b23bb2033c4210156197434780cd1995007e3838ab92ece2fdc560401b8f1e04f400d90511509006e9ba8701072e05643a39037123a214c19582c727ce297c14a8aed215a539c1ac95d9146100560308a73072a00dc13f9322801b003400f80150aea05c44bc89ef12ba47bc4b8400d879a019c1e780d7002a3cd4033801f2bea0f2c006801b0192))) (q (ReplayFast.packedGroup 6 0x1ae498e8ec8818302e4048c1070059019600280e280ab02e454180b915161e3c03280c70172012402a83490122030408381f28123294c00a9001163629fc0998489150e52143fe814f192634e4122823d01221b6202ac0490172031c03280ed07320dcc06180670aee04cc543872500aa3ec484940ed86e6030c03381ab0f2a1e5c1fe85e71f7604cc0dd8a870f6209b421d82d10ef9019605c8a8b000a1e3c03280e380ce030c1cb80e30f7d019605c80ed150e031c2bb8049035604a40e181c5026612a407496af082a38249f584ff0a1604ac20e80648257382427f841509524fac00281ab017a04ac16a805980b23ec2099c51f1516005458d8a7f24d6122448f8921112242342c1853508d629ea095c577035612a407496af082a38249f58ba5029a13fc032c06502c904a62bb8323144a04a48008889174904a65458015163629fc9358489123e239c15a40ed800a15dc05c804903561c9c1db87c10f7e1e5c2f08129144a0ed40768c7482530d74136877e824f06ac0a7804502663d54392852b086a00343be40ef86122ada071c5570aee1ebc3998fb108a1031e02480c706e6094c9f28014818f15dc1c1800506f502e602480b90d72066400a931d1b9502e60cc8049095203a420a8e0927d613a430980a501de143471440918122238482f80b915062b1c8b58aac817323ac84688e111164d1c55f8aab15221a642c0853508d502460488aad090a2a4a048c49b09122a3a02ac01515022a0c5458a7f0ac24af2024c4b50092015413f80c3024a024402a83551f7606e47d840a385a20a0a048c2170de101de5338a8b216a294a02ac4b500aa19ec03b963b084a031c1a4407780aa06ac25a867b0292012409582a10122028c08c807701720d242f380052d16038c2ad823301be18640ed8341069e0e92071c05501720d2433d80c7856e3ec205cc4b500aa19ec024812b00ee06ac0a482a1012204642bb936b0892031c20b80b90f8a595c00281d50b3e176c35e81da817306ac1c0830d055e18641a081da80ef15dc19181d10452031caad4055809212d40d580770332184c093812900aa024625a8049025606ac05c818f0646033422b4077809205ec0a38be7014a12d40d585fd00a604ac03b93851706049404883a517d20cfc071866b019a0cf436f844503be4ffc17b8e7f03ae1c541d740e3828e2f9c071409185fa39c47548f9b012105ee0248053028e2f9c72040a5817a05f4052405580aa0b5205cc4b5024e02f405c41478092051c05e81a51b464ec20a3c4b50092049419786ee8257010401d81248173184c59f40778356012405c80bd01820a4c03b8da300a64ec203bc0b900ee06ac0608293017a1a942cc80e380a6306a03bc0c1017a012425a81ab0bc2111c066843700ee1aa490c82cf040a132c0b2855d0022060459f40778356033415084b501c601dc14286ee80ef012425a81ab02ca004403b806325ae2cfa071c4b504161bba05cc4b5017204ac19d80e282570c742b9833b089d02e625a8049024e06640298125007606ec066820900a63902024c0e1017209fc0b980490aee04ac0cc8053088e39ea095c0e1017209fc0b98049088e178425a819f025502e602485730172043c071cfb12c7502e625a80490aee02e40d286ed065a36da05cc0490ae63ec41aa40498172012400480cd01c60efc1aa80c3082e3eec0028f150375038e05c80490012033425a87eb03a103362f081d104fd012625a80b90356039416a80e1004201241aa844d0652001407081731cf502e607080e5096a06ac0a380b9004201240fd40b9828e12d406686eb0bb602e41858217042a00240ea80c3073e061c18d8037241a192c9c28e671de609e474e40b981ca03840a381bd038606ac010817b099a02e40de80050376043c6db40cd862a051c07480e101ca12d40d5824101c600140de81c503860cb401081bb019a0ddc1a086bd03fe0874102968b05ae067437f43418c32572a071c4b5028e2bec0a384b50482038c0e080e903561af437882cf2e42061c1cf431b86820c5e01b824e862b051c574430b896a0efc1a484488483038407286450c86059211ccea9198e08f4738419d862e487c09d414781c209fc0b985e101ca12d40a38165086e06740cfc03b03aa001473d419d81ca051c070827f0cd6166425a867b033e059421b819c833f038413f866b0b3212d433d8447033b04ac0cc80531cf505969e880ef8356008416a80ee82af322c13e8caa828f09fc2f084b5028e01d40ea41478aae153402080ef8092112a02cc1ab028e016409d40cd86160bcc09d40ad8b8a10040b2407b997a324c1748cda80373a0c66882411c2d005600f80150036297c566806101dd006e00d801f002a2b2c566852100c202b200dc01f002a14840308a7302b22b3403d8ac900364dfa00fca85159a0e4c00f402582ae40da00fcacd019a007c012819d2eea2b2a0cecacd003e00948338ab909c604f4584401f803e2b3407883930636219c8468314803f2b34560801f033a2b2c3c5819f20a229ca0cfc19f1592007c56080030a5215b43ab80f11dda0d5c51891612dc5067e5668ac1003e0674aa98aca833b0674066d1031591007e5608acd003e03348548a72819b03345658ab9159a0e343c7819f0fe2297a0cfd85b033d078e11c8fd081e708e40f140b98472) (q (ReplayFast.packedGroup 6 0x41320cfc4ab02d248ec2a5948323fe58ac29695270fe606bc5698a0b157a2a9c1c9819f08e611c43238a992c82142c03897d90926495c53181a598fa0bdc041419fac562a9c5c59527141612ac8ff81871532590403884930d8505a63f9952702d22b441888a0882d31fcca93885d033e554c3f9838b044a1e3487e885f10c2218c42c9045215a0dd487d8539157e409c09e826302d1067e3f99527159e2b4c8458a0a833b05cc12b419988ea11cc27f90c0831b32d411f8cd682fb05f43db81a482fb041c1a980071b4600141c08cb307765f9a0bdc1b1020d026e2f8809a82cb084c1c7414d86de2dd20a5c4652f45051e00181a0828b0464135413f9f064b6209acd1b04e63472094c1290d921b3c7a741299e861b147a2411586c2188c1b240a599ce0142043c087003a0c5a043c0870149042e0029718814b042c1308037049e01443db80b4810f042c08a826100a200140018037026a06840948387066230a40c081872d9e0aec1b086f90dfa093cb9d83a50242019c2719239002e4b6470780a5043202e409f86d115822ae48338086827f386c6b482eb1e9904a601b81290216096c13080510242031c13a81339bc604cc69c4135821604541308051025602f2099c2eb1d1d04ae8ec86f9188e30a40c841298f6e093a090cdf11a860bac765410b824204a40b18005029e00dc127852b098e001400987b70f76507c0854129824204541308005006e3dec0948051049e4e143db8eb90662049a094c121006e00147bd8015055a2a1c01b800502423dec545874500062a0c00a91f714f5049e6f88ecb05ce3a62085c29504ce0b44085877c824304540028013006e053c1b283610a560c5c3db806704ce0a54a4282d1008e4a5c3be411583d6096c1308051000a1edc5b381892b56421c2d5875b03ca01443db818916ce04d4753800513b2052c01c95e30446079c57a410ba7360c02076c43d216d038e002813905b1037637c970e81a74ae46a140b5836e37ec05a8ee6818f3cc470a82eb1ab9030602880bd83ee35ea05cce191e8e0bac6b240b585d63522052c2650249024608d805080d7004c37c8c7903fe1934b97405d8f3e093a028c0050006297402880050362294a028c3a7049e01740028a6100d6299402884e3027a0512035c05d000a2984208805080cb126c52a405d800a0174be88a6280bb00143e9851f000a01745288747219e218c43388b3211a46ac2c287010ac6295cb2b8a552196297a02ec0051ef501667bd8a6480af07041354051800a296c0d8824f14a601447d2966b14c901460028a510d66296a024c2a108be0082007c09107c2003c0de8055009247440c9916528164642024c04900b216c402a800f037a064c0df81ab0fae0e8c1cc82db00a203940708021099a04ec02e82fb09b6053a028c055001e06f40c983990e020ecc129804900b216c41d182db070e019c06180570356029405e818100a2113409282c106e204ea028c57708f25b045428a7b14a65b7c540843523de2a1a007c05700aa01240288793001e0e1c1d194c30732019425183d506c227b451883031449003e028804900b2019c02a87930aee030c00780051f7611442a8855924221d743ed400f80ce01543c98577018606ac0d3806b001d014602b8695009202e40288a89150a159415483dd14f5014602b8049017202d40288aca816b015c29080490172030412e80b48183015c29082bf0169014615f838b0762219c8468050817328c45129771146902d61c5961880af00b41278055005a00140c98003009206ac2bb80590b62459402b87530822474408382db17a6019c0618399016a029405e81850302049c09d80b901822fa41b08fb1037e1144010855100c60fc490840b9835602e2060cfb108a2154490885f10bfa27b40698a2e816b015401680050326015c083804900b216c48b282db23a21d4c00181ab01ca0384972818d024e04ec01081bf06c204fa02bc055005a00140c9916500b215dc024800315820d9402b80b504821adc2f8810700ce1b2a05ac005020e019c06181fd0d95015e02a802d000a064c8b28365000629c402480590b6215dc5608057016a041c03380c304a60e6405285e50e7a131c05e811f072a31cc0c092110bfa2b941108adc817b06ac309812101730b0425140b5a5ca045411089ed15ba042c05a400f8d76192c007800702fa1574284820280d7038435d806b021e06ea035c1ab060a06ea02cc41509524fac02a85770f260df40be816480ab012400a80550d2a382c98e40558092005462880b900aa2b1c54582ad00b212a454d849b1d81016600a82ad1429015602c8049002a314405c8055035601ac0638a83018229fc05e851d14f503066288a83002a12a407496af018229ec061849b00a63c6a05ec5650f16122405e8582818f01640248fb5002901ae0358c51002a3e3c541406b8f16005406e806b017b22dc82f93850f9d01ae2af858114f50166024801518a202e402a8ac515a62a2402c8573157a1a6c1c98f5d116e417cbdf405980aa012405c8ad3002a06ac34d80c7018602f402980e31e421ae435a84a9082a38249f58ba500d60d0c27f805881c717840f18f20818f015402480b9002a06ac0608ad315121a6c1568ec881831ae435a8bc91c1258cc1f681e305c1015662880c106e601540248015055a) (ReplayFast.packedGroup 6 0x2d1a02cc77b0a220cd4080403d8a1214142668062803b006c01b80512456007200fc5dd088a037200dc01b14a5007600d8a5313ee007401b8051003e0dec60d84d71cf5007e01b805116a600dc028816f0086047404c8326803b01446dc401b80b2297400d8a51003a268c532401d8036033c5308a510e8e019402c8a5d007a007c52f801300a25a1cb4582b314b2295cb95847d27161c043df801d067650fa067c06500b2297400f8a5f0036004c02883a710f2296ca05906680cb298c00d805914ba5d9c5284059807a007c52f801b0d2660fc8c38a5b0e76517453180f91e1500f64fb82ab00a23aca00fc01b14a2007c52e852100ca418c2c4401f807a016400f89f680b3549c52c848514a900f601e8a592a4e27dc00d82c314a229546d69815267e29941c38bc514c100f600d8a5100b2295c067869d138e00f2067c9f7046a295202cc01b14a201644fb985d14ca033c72d8a62819f064c02885710f86193c71140598d3a0ab400d8a5100b2298c32b86d92e4a238a02ccb9f007b29846198a54803f127c52a401b80b2006c028819e803729541d18a65074e1e3c1c3803d019e2964a9389f70556006c00f869b3085006e25591ff0035033e532878f074e1954a498a57123e002c448801f19ee0ab44fb87c9138e298201ec3a314ca1e3c1c3816314ba042401e8a590d46524c48f892111224234235853528e900f6532803d116e230c82f886922e600540678140807b4c3400994710f6627dc52b80e9095210540c7861327d600f4010410994ba14741d18a650f1e0e1c0098181030e042452c813f2c2251c47ae87b31bfe298c4fb8a5b14ae005462784c729021054126413f870e0e8c532878f14ba14740848a59030e22dc461905f10d21f3c8b98695002a04fc0a0d7d513ed04fe0288df30c964ec2084c4832d4a524a082cac3156e138c56240b181622a3a081c79b027d012e3aa804a81fb0f646d940ad9abe05ba014c029015903ae28d815081ab058422f40cd86de1042054c10f3041026e0d7809a813b15d40af407f848609aa038c7930536004c14694270df2486202dc793202a483c14c92d90ea61df436f87bf000a452c0ba83310229006e054809d0a5a006c00580cd01aa016c54784810d4603641c996fd25d220343a6810900fe29a202dc0f100e236b402d8aab14da0f4c3ab985324ae020c63f40d58556006a066c01b0152002c54e82ab00b62a32054c09d0a5a006c00584ab1716546c054895f154e2a7c3c5987707260aac1c88a57028229ac0c3875706a2066435382dc8153006c255809d2476152ca4180f12a3602a454c8a910f1661dc1c982ab100e0e4452a8a6902ee0d44190808318dd02a6001801b0956124c78d409d813a12ac00d800b000602a48458acf15762a9454b95b71e6d02a604e84ab0036002c05480cd1576065c54b40cdaaa6006a054c01b0016554c552409d813a002c0548aa50caa2a5a054d4e30035027600d800b151e2aac54e8ab107a6124c0388b7f123a546203fd8530641006e06689fd124a002c4ff801b000601fc50580d52b6e02a4501872707a627dc0a782bc80ff033403f89fd0956280400589ff003614b4001983d13f2614c041809d13e501fe00d923b0a9603341c9951b14161e2c00589ff13fa448c5009483100e47fc501987713ee05dc04189f308ba01cc03f89f8819b60fc00dc0032826006a058c3d31555006e005800313fe282449287450162282c2b889fd019a280cadb938d07a627dc77c82b1133a2804255816905a60a7c3e097dd061a006a066c9fd0e8a002c4ff95f5133a2802058c00b13fe1e2c6748a0323fe12ac4fe9147140102a6296800302ce1efc8978795058d02760398c7480ff0d44637404389de09c201ac56d000615146f795a71f6613bc042400b834e06e49bd80430962002c00180f101fa0ee401a407997662ed411f8bd88017002c021d0c3020a14a41e0400b81e215bc25880032fd2002c1958043285201e4078832b25ce4a6420b83210b32040a03cc323019a1132021c0f100160cac001804300f20d649d7404381e2002c1958187020a02c4258800300fe085c021809d065a0674374404381e20cac9c28238801705fc0c3800b01e213da005c4b123fe03ac2588415290602c4078856f2c5602a400181b7001605cc1bf83ab0086114c17884cb22261bf437b8297044e39f4738838b161505ce20a856f0962000c8e2844b02e63ec49d741b7882a15bc258832b25cd04160e181b726f61fccb1584b1000604145588a97090e03641c58d11030e3c3a082c1c3036e1fcc054810515322acc24380d90556118489f869502b260e453b4105838606dc25891ff0fe6000c78d81051556121c54841058f1a1fe461c8915020a44ca0e1c1a7037312c48ff962b0152000c5018a0913fa282c3c68c391156100c78d41b7a7b2069c25887f30d61018e0318020834f15bc8b441a5800631d20cbc07109260f4c9378c8082d312ac0b4927b09fe49c478a84710aae0c7414f416982d22e2c0cb8187071605020bbd85702ed067e1c98f16832f067c25581692476152ca41854f23fe58ac29695270fe606bc23984710d2a191c286850b07d2065c1c381a5141a280c3c584c50a364accc3b89f913ee0d4416e41a5a4ae069c5548abf04c62a6c9ce90330926069453241a78f16)))) (q (q (ReplayFast.packedGroup 6 0x4e4034826b028a36c2032c27704f23432031c15d16b901860d081870249017e56190671575011601785cb08523eba005cbd70016063402f8cd917a63332005c24b047a3c7c745805102fa3d440308045200e002a030c24b1e3e00141a48f3b03aa07342ed8f491e0e05941038c8500ca393a02fcbd7031a335c3628633199a0014028817d0692336c66885c9079201840f6805f03aa168c2ed954319aa32f42f481a90de63314457859d04261c3443683d71809017e028804500bd01860288005039a0d8c02fd00700f501663dc87b10c96130a021c05102461c443868ace806b08541ad40338142302a015c061141900767d488c08037158402f400b9dca0ba46b54007806a016400e800b0a5a000c00d802b0a9a15bc96c80070e361cac12380ad0ea60c343c2828101f602c40dd40078056153496c801b00b2000c0218033068e55f41ce80070d7500ce00d802b0a9a4b642b6800300c6002c01a856f00864b3c9ec8059006606ec9d38e9b0eee3e7c62c80891971018e01580430a9a4b6429690150ade00d43a9800300820954064809500c61e145f48e4080c7010c105802b0ade00d402180410192025400182551c81010e00d802b0a9a018c96c402b8036000c01580ad0036000c015816f0086026496c879b046d00ae29680590ea601e43c2830d17f60164296875300f21e1418680670b1a3e4c01580852c1500ae296875300f21e1402c830d0036000c00580350056019c041808d037617942d8873f03262c92046c7530f0a0c347c086351789020e02c852d0ea601e43c2830d0bca019c7c9801b005600740058003010606ec32385b10d6e1cfc2fd8085014502267588eaf19fa02247554085830a2f12041c059061a14b42c68f9308662f140c992d480f301642f280671f2614b42c6801b006a00740058003057201e430d82f9040a020c0dd8041012e021425e843325a90216a3480c881070a04232863480f301e402c87770a5a006c015800b0ea61f8c2d58fc680f3016400e85e50e36000c296801b1f26019c03c81ff057217c406e4079857206040814067803600ac02c801d0016000c265808d00ce175c5c3809b2e02042403c81bd07a9019e00d80590ea614b4001878500ce0c340674067811a006c031c003015900ae00193fc803700ac00d852d0016019c2c6803502d612f2015c52d0ea651dc02c801d001651a431e87170599006e296800b00b2019c01580850b1a4f6401a801b00c6162c1b0406381061ddc1a8980b116a28c451389f3046a28aa00dc52d00ce163400580590036000c031802b04a2027421880850eee0d7401a800b015650248e986bb0bbe087a055c63517f50276320863d0f260342042c00300c600ac128801b0a5a019c2c68f930ea600d400e800b0f0a09a425e84310c6a040417f402b803614b40338f930ea651dc00e802b0f0a09a4042810104090216033802b0a5a1d4c3c2800b25b240bc9c34067801615348bc92d880570164186806304ae006c296800b00061634015809d27c618f421c84310ece3e4c00e87530a5a060c0c989d9169a4b5a015c52d0b1a016418680630ea651dc01a801d0016000c015863d2daa0c642d586b705f1006e031852d0ea651dc01a8059003a002c0018549098e132c0468ba90b1a091c05b801b061a5b6c015c3b30979006e046852d00b200745d480b7006a154c80a875328ee15247c985fd2656131c266806327b2002c001812f005618f43938067043e4b2c00d406780b21c9c9ec8fa506c100ae29685490b1a019cb808153061e46fc01588b52875018e296875328ee002c00180f30f2640c48e892db2a360d340b5833b01560604076403581ae14b40058e01173e18f402c80030ada47fc3968063095a064c17a803503764b64042864703f1035e296800b1c022e7c31e80590ea6000c0cd95271f26153496c85b101ae1cfc056830d0f0a0a0407c8c1b037902b608480ac80c714b47c9811d0b19006eb99801a80b34b04862822d003a002c3a9852d000603641ae82150c3618841ab82f9021209b4265909d05b20164008801707e61aeca3480628213191c31d816e81b3431407c90c50016000c3cd80d90a5a15342c68f930f36154c862801d00061f5406e93c7020306149cd40f98016000c96c88ef1f0a0f542d080ac81bb0614056939b0bb60be206cd4091f0a0f5405640b1a49a3902031c63d02dd007600981af0356002c29680031bc206540b7816b0c79002e0058003003a00dc03189cb01f1007606c80dd003a02c42968003307e280c7bd96cd029e5c640a183071a8d037606e80b1307e249206ec0b100161fcc296822f01ba0d74c1f810105de27f44ff8a0113f227cca2d8159051d0406296822f0006431414c829d15fe0bcc35280ac81bb0d4411740b18162036400193d901ba4f644aa852d01e208bc1ae83210106069207cc3bd2fba06ea06ed3ab003902c600587f30ea614b400180d90162037206cc00b0ea615b42d791e3171a004c17740b1a4ae0aac1c58ea91d56061c67e80d901622a7206ec0031b39018603082a700a1018607c806113f60184127878f071a037450184e3027a449a06ed66b01b903e603089fb22062822030c06101bb000c50240cf8aa615242f287c32e0102ae5d98b5f047a2ed2032c0ff054600a2031c0ab006e06c473d80370362) (q (ReplayFast.packedGroup 6 0x15d42638739010e01e4034404b82f6094c01b80052e32012c1b280528037014400d8b66806b00d47a58f490d8a3b1203bc02f11823eac057407380a2001405e8c79023501be10c8080808300dc00282290082226a031c6f10dda0e6c04d4057800a2f14006405380a200140f8404b806e0144002800d03264b640f58647029a08dc0a7801705b202d2023c051197a32a41728c92806b566476386c10d9a3b22012c05117822e8c1728b8080370cc405a400d800a004c00d852b020e07ac0438d9109c61c942ba87bd00c61e54006875706ae0f8c1158046801b001400d852b03d6138c39281f5001a3dbc1c38575020e021c3de87950f2e1e243cf802500a203143a1806d0a42414c0aa8a78801b006c0f584e3001a0014295872503ea00d49ef8107010e027c1d2403583d615d43928107010e1ef43ca87970a560014a0f84e300c636440c380a903963c541b0805701490036006801a804b006c012800d83d63d542b9852b098e001400984e30e4a041c03183990f2e08cc00680a30c0217ec0254025804a27ec001801b00a207aca4287fd07a22a0c53e84971eb222ec97e8a7a804b0d1400d852b000a07ac6c884e30e4a15d4031802500ee1d5c1ab8046804b07ac08380870e4a15d43de8795000a004c0e7822b14fa29ec37886e9095e1a5447a8a7e8037000c029801b006a01bc1ab8025157e2adc4d18a6e804b000c28d8073158e009453840739626419a037c005029e014c6aa4035803600140a780531a8600d41528a2c806b014400180350f4e2b1a01acd4320ce0a940da401b80a600140a7805100062a04541903d0e0201bc5128d431aaa006c01a82011ad101be001805115063d7445d90ad01d6299c81e8d2703420d5c5fc8a7b00aa48bc53e405380a22d3c002814f000601bc0d081432cb22adc4d18a6f00a628b40288393054a45647538eb92e560cc402a80d280a70014028814300062adc5a79659134629bc03781a106ae2a441c996c122b2126cb958053157101be0288b4f000a014400181432cb236cc55b89a314de0d5c9548a2c80a7188c02a822325de014c1c2403585c62a0499287111512053c6ad80ab1a5e00d410a8fbb186a5c840438a251ac213446498d6b1a8601cc0378b788157000c5418b8105c6004c0d980b501560d5c311861b0c42038c5428a7b046648bc24d8a7d017203b489640ab944a0d84199974e814b004c16880c48143001498a81ea808f00140a784c70a565214392877d008e0de204fc757000a004c0a78739098e14aca4287250aea011c3be87bd16ae09bc9cd8232813b084403f40999bae0bac728409799ae1b3466a40959d161b34744408d9e761b3479c407d84e6393a03cc54f2809016e02d81e080eb043c05d80bf01bd01b60288003158e1e3c1c691030f4e449c09e810480cb225c55240618a42055202fc08d0b2d01260b1834b0a16012406a80e10405016e571823f1a6900860028fe0800f017c12f805101c2039403a8013037e008426681c1274e0e8c909818b030e1f541d0838701d2001c078800f03d6027c06687b907ce053c09d82db0b621afc31192bf00b6084c2898061169e35a46138d3100523582030c08700da0194030406d80ca04d2035d3391a710196028814315562adc54f8c091521018669f8d3d191a34cc31b809480bf0e8408386aa807f00141b28051000600fcb8c806106263b5201fc00506ca041c04381eb00a25c0c0a7803f150e2d94540403f800a0d94083808703d65c0c03280030712017c1c4803e80cb00140a7805114ea2d945374061800a0d940288107010e07ac3cf80132e3201840328a75129e252c7818f071daa4a1416587c714de3c2414690e314e50196713805080c30014b8c836500a2389c5334033820e1c0402880050c0a0d9400881b32e4200cc5438a67261e23e442482c905d900ce0838253000a5c641b28033020e097c12980052e32018476a8e6f06d63bd2030c003070e00fc5388db32d8211e4030403fabb60142019c00506ca01446f28a751d223984c418da904ee061c6824011801207ac03287b10f720014009806b007e08c404b8ea7054200cc0f6814f099e137426d801127363db2019c00500260024035823103d601943dc87b1012e00fc1508ea70bae053c316871d09ba136c7028033273633040f781ff200a38fa035c00900ca021c00280671d4e01ac0a784cf09ba381471f953d1df207bc145406b801207ac03280050bae004c2fb806b03da01b438e84dd03fe00cc2f7406da75201b2019c00903d6019475387b10f72021c26784c700660042035c00513b252da033c08704d501960f58009010e014400281892b561bf461087bc8023021c7028f071df20a2c210953d08463d4c5ff8eff1cde1b8c0888064801301445b380a5188e175c0028fb7010e1ee437c861505be002400b87b100d2056c13580110c5618b42f88afb086601e40644011810e02942eb80051f6e1ee437c8c470c2a0b7c09b801700d209ac004801100d6019c03e406b800a1be416f81370c2a175c39e82db1f6e1ec43dc8c470026086cacf85f7067e0a441d48191063e043c03540958b9610a4330808d9f5a0002020c0410bb60752044d5d5080d021655491f11549020e5638ac315261e3c0e44033812e00ca03cc55d0b5217d49b9841e806700cc1354067802e) (ReplayFast.packedGroup 6 0x18dc0bd8037005e017432f402f91b220a40d18170805300140bd8037004a0da4011801f1ef6021c00c80f10002097c10381bf283201547d980270d7e1bc401581171a4e07ac0a7879f099e00bc0198031180a33546688029195500ce6428f3b1e9200a47274031811605ec00c80f100ee014a017c17b010e006407880171d1600bc65a402b82f6021c00c80f1002e055c0f5879f00563a2c017ce830852017a015c27304ee33ca013c0051ef6006402a800102f6021c01b836904be06fca0c8017040e3ecc07880130006005404a8035012e023404486b901160f2401780e9083a039c0578125007a04b47b7880510022024bcc814b06720cc47d488dd030604ec29784db00c632140478d18804b008c002801f1ef605ec043801901e2005c7838e6f1aaa053c267801104be0154662808b00ee3ecc77c40118032005c737817b010e000413b8d0f006e0074008811104460274365825c8047007c192817b010e00dc00c8001002e001400980511d4e0da40f68d431cbe318c763814f13b2133c010825f01863f8413d81271be204b43f7802713ca3afc41283c9233a023c1ff8d0302223b02010c001003205ec63180171cbe021c078807f1976081c10a808b004638dc76280af0fce077200fc02102f600dc58992b1000a007a010c00502f600dc1b281eb02f600dc04380212e0600cc01f40219aaa00140a7401f806e0d9200cc019038e051c00cc0171b32006464e801f006e08f407e401f83d6005c6cc8107276e000461780171b32006464e801f1b4e03fc01588d7000230bc6d380ff010e37243cf8023002e36640018021084210a42138dc31b8a4b3c25f80712e05008631b808b0166202446e82730cca36142e08b691b8d007e00e8019803200840028019006e0d9c7ef97dd0776110400f838109ae03dc02080430071007e0288005004a2d9c6738447003d008601b8017000a326c26b804c8033005c002800303420064010825f09ae326a010c051017a36cc095811a8033000c0d0800100a2001439c814f1fc20eac7a984cf04be1084b048d7b00320a2c26e8dc2800300c40108001008a36ca000c03100023312010c0310002331401b8031002e014400280210702135c1a185a300760dfc1b3873905be016a01dc021006e001426b80170232326a01cc0171d1e3d4411f8eca804300840128036804300c401c805116ce00840c440398f6e0762018c031007600e401b83bb0099009600b8e57004a39b2023c00506c100e60288031009600e401d80470232046a026c0171b3201346bd4047808e1be4614803100960464086800500ae33ac6d38369041a596a025c047002e00140a3804b0df230a402b8369041a39146d3404d8476369a025c031028e00ec01c8090808f011c0a38051007200c401d80bc808f00c401d80390232030201dc0052c2900c601c800100a20014018803b008e012c7cf85a300f630a402b8368808f000401c80471926014465482eb19b600ec01886f91852333c00b8cb5000a0d841998ee8803b005c00e403b802e00140264039802e001401c803b00620da4026c03702ca05b201dc005007601147ef8613021a4a42022c119028d00ee0028017006e0eec0b28d992ae203f201cc00500720d7c2e84039814200e400289d9029e0034295875300de1df2018c017042600760b680668017013402840018002029c00b816d0002029c00b80668003029c002803b2e42002c043805903a655f47dd85bf003a022c03280f100d218dc02280010062334a034c0f101163d2479d949b1e8600c608f8030808b01447658ebf008a1c4403b4065814e00ec0058037028e00740029721014e00ec005808700b23eec0e985bf0061000631b8087000220144048fa911ba1984031808c8063369c6e48dc71b8618dc366802f085200c2031c0510c6e1b344658f4c803b00ec00280591f7655f4053800b010e5c8400b80511d123a2c72f80631d1e3a0c366801d002e00ec02c8e5f01e203d4ac98cf8803b000402f88050e22007202cc0a70076002c00b820900b2397c715827d19f236640898037028d018e00b80a70076002c0438e8b084210a47d98e8280b3082402c8e370512340c1438eb9030e369a005c005067a002a02cc2730412005c13b8e4519e6061c6c2405384e6391a025c2130c61009600b8e571a8234da005c01700163b1c06d8cba802f05ec0f58253006e001400b87931ef6009496c8365002200fa012c17b03d6001400b8f7b0096094c02886bb0e72009402c80b4802f05ec01b800d0006192c9c28063002e0204302805302f600dc0f5800d010e09648ac96c10ac611e45b9806480a72b0c1628ac6802f07ac031879f00da05ec0f586bb002e00dc0068063270a014c129808700064564b6080730ac611e40d0814900c9018e0bd8037270a00341128003150e2a2c541851f24a6246c49090f3211a584c049405382f6021c00281eb029e00dc00680530e3a01e41b484dd00d21ce435d82370b52026c0318479010218142ba82590ab21144380813d00064e140418521010a50f445d88b30ed22a1c1b68ad0813702040bd8037001a3db2040c17b010e1ba401a801480f305ec0028037001a1ce4129808700223b640bd8037001a094c008808700f101a600281eb029e15d4263873900d101e64c4801480a707ac002817b029e))) (q (ReplayFast.packedGroup 4 0x5ec008801d0012005400f813d010e00dc02880052d3204547bd801b270a031a00ac005002604ac5c98c4700e9002600c817b0022007405d8005002602fc150801f027a021c01b801700a2339c5b38c4702163dec0068009013a5a640c74011803e04f40bd803700a2001400a800d1ef600440d68ce6802305ec01b801500ae004400f813d00a2034c5c98120802b004400f813d02f600dc00c800500260144753836506d20c9401080d302420cc4623807502550046011801902f6007405d80c3017e007c09e8087006e00040028013004a3dec00a801106d200c419981df027609ea012c02302f6001401b83650021008e00f817b006e01440028003001a3dec0f587fd055a29cc0308ac0803f05ec01b8017000a007c006875303263dec3ec81eb019a053c69c8d4304ee3384972806a803f00940118005003e3dec0b1817b010e00dc00c800100260da4014801d017e030c05d802f002a00c419b81df0492043c1014031843e17bc0188feb025100c600280130006047408884b90c26039a017c01902f6007406180bf03da0004018821f08861afc192817b010e00640788001002e00bc7458c551bc63a0c71585cb009e04c41ff8e8d0dc63a1a017c17b010e014c017807c8063058c0438017000a004c19b81df041e0274101402f8b96) (q (ReplayFast.packedGroup 3 0x7c09e80370032001400983251ef60cdc006805506d200840df80271f661afc01580e1030e032a005c17b0012097c043803700320014009805706ca0da41928f7b040e06fc10a8055049200840138fb30d7e1bc408b802a8013007c09e817b006e006400080050026007405f8009002a04ec13d800b00ae0d941b481df0091002e00f813d002a05ec00880050026014405a8009006e07ac0058337074a483c1b2400b803e04f400a801902f600740028013027609ec072800b00a2034c00b827704fa38aa00ac009003205ec00e80bf003e04f400b80050026014400a81210266006c12492c504e60264028401b8032) (ReplayFast.packedGroup 2 0xb400b8001000607a475340038002005c7538e6f04ee343c0c38db2800305ec004825f003e00dc00c800100a20014001800b070e00440238365001a1d4c0c987d9001e07ac00380cd0ffa049423c83ad10ce42340bc80ee8023002c0bd800904be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39211 : (runProg 6 (evenMask 217) (s39211,get4 s39211 0) p39211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h28 h29 h30 h64 h76 h78 h79 h87 h88 h93 h100 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1008,(R (R Z4761 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1853,Z6714,Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7449 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3658,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u23 Z1156 23),(R (R Z5151 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2053,(R (R Z6873 u64 64) u128 128),Z2053,Z2053⟩,⟨Z2777,(R (R Z7611 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z366,Z3863,Z366,Z366⟩,⟨Z1342,Z5489,Z1342,Z1342⟩,⟨(R u107 Z2229 107),(R Z7113 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7759 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4184 u14 14) u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z6230 u64 64) u128 128),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2456 u64 64),(R Z7312 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),(R (R Z5075 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1943,(R Z6754 u28 28),Z1943,Z1943⟩,⟨Z2669,(R (R Z7488 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1204 23),(R (R Z5167 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2069,(R Z6934 u88 88),Z2069,Z2069⟩,⟨(R u23 Z2805 23),(R (R Z7647 u28 28) u88 88),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z400 u88 88),Z3885,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1358,Z5771,Z1358,Z1358⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7177 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2982,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4424,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u79 Z1608 79),Z6342,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u113 Z2507 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3163⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R (R Z5094 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1986,(R Z6794 u88 88),Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z7531 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z3763,Z286,Z286⟩,⟨Z1220,(R (R Z5183 u14 14) u78 78),Z1220,Z1220⟩,⟨(R Z2100 u100 100),(R Z6996 u28 28),(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨Z2841,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4128 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1407,Z5854,Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R Z7236 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2998,(R (R Z7836 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z922,(R Z4592 u100 100),Z922,Z922⟩,⟨(R Z1674 u128 128),(R (R Z6530 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2523 49),(R Z7380 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z5124 u14 14) u78 78),Z1139,Z1139⟩,⟨Z2021,(R Z6826 u88 88),Z2021,Z2021⟩,⟨Z2757,(R Z7578 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z328 79),Z3826,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1306 u93 93),(R Z5382 u100 100),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2203,(R (R Z7052 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2869,Z7708,Z2869,Z2869⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z4160 u14 14) u78 78),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1460 u76 76),Z6102,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2330 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z971,Z4696,Z971,Z971⟩,⟨(R Z1779 u100 100),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2555 113),Z7419,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z4765 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1861,Z6733,Z1861,Z1861⟩,⟨Z2634,(R Z7454 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1160 23),(R (R Z5155 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2057,(R Z6892 u30 30),Z2057,Z2057⟩,⟨Z2781,(R (R Z7626 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z378 u16 16),Z3873,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1346,Z5507,Z1346,Z1346⟩,⟨(R u107 Z2234 107),(R (R Z7127 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2959,(R (R (R Z7767 u28 28) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u79 Z762 79),Z4266,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R u29 Z1573 29),(R Z6266 u16 16),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7322 u16 16) u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),(R (R Z5080 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1962,(R Z6766 u16 16),Z1962,Z1962⟩,⟨(R Z2677 u100 100),(R Z7492 u30 30),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨Z257,Z3719,Z257,Z257⟩,⟨(R u23 Z1208 23),(R (R Z5171 u14 14) u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2079,(R (R Z6945 u64 64) u128 128),Z2079,Z2079⟩,⟨Z2818,(R (R Z7652 u30 30) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z404 u88 88),Z3988,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1375,Z5776,Z1375,Z1375⟩,⟨(R u107 Z2269 107),Z7189,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2986,Z7805,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z6370,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2511 113),(R (R Z7343 u16 16) u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5098 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1990,Z6801,Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z7554,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1255 29),(R (R Z5187 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7003 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z505,(R (R Z4140 u14 14) u78 78),Z505,Z505⟩,⟨Z1411,Z5970,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R (R Z7845 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z927,(R Z4612 u100 100),Z927,Z927⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6550 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3619,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1143 u88 88),(R (R (R Z5129 u14 14) u78 78) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,(R Z6841 u28 28),Z2032,Z2032⟩,⟨Z2762,(R Z7590 u28 28),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z335 79),Z3830,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,Z5404,Z1317,Z1317⟩,⟨(R u43 Z2211 43),(R Z7065 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7737 u28 28) u30 30),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4168 u14 14) u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1465 u76 76),(R Z6134 u30 30),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2335 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z986,Z4716,Z986,Z986⟩,⟨Z1784,(R (R Z6626 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R (R Z7425 u30 30) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z4806,Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R Z6738 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,(R Z7459 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z207 1),Z3684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1164 23),(R (R (R Z5159 u14 14) u78 78) u100 100),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2061,Z6910,Z2061,Z2061⟩,⟨Z2785,(R (R Z7633 u28 28) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z383,Z3877,Z383,Z383⟩,⟨Z1350,Z5642,Z1350,Z1350⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7139 u30 30),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2965,(R Z7771 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R (R u79 Z773 79) u111 111),Z4294,(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨Z1579,(R Z6310 u28 28),Z1579,Z1579⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7327 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5084 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1972,Z6779,Z1972,Z1972⟩,⟨Z2681,(R (R Z7503 u30 30) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z269 u14 14),Z3733,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1212,(R (R Z5175 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2089,(R Z6962 u30 30),Z2089,Z2089⟩,⟨Z2830,(R (R Z7656 u30 30) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),Z4012,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5784,Z1387,Z1387⟩,⟨(R u45 Z2297 45),(R (R Z7214 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R (R Z7817 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6398 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7359 u16 16) u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1119 u30 30),(R (R Z5115 u14 14) u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1994,Z6812,Z1994,Z1994⟩,⟨Z2736,(R (R Z7566 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z299 u78 78),Z3799,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1278,(R (R Z5191 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2175,(R (R Z7021 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2859,(R Z7693 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4144 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1443,Z5998,Z1443,Z1443⟩,⟨(R u109 Z2322 109),(R Z7254 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3028 107),(R (R Z7851 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z932,Z4640,Z932,Z932⟩,⟨Z1731,(R (R (R Z6566 u28 28) u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z7401 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3635,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1147 u88 88),(R (R Z5133 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2044 u111 111),(R Z6848 u30 30),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2769,(R Z7597 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z353,Z3848,Z353,Z353⟩,⟨Z1334,Z5440,Z1334,Z1334⟩,⟨(R u43 Z2217 43),(R (R Z7081 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7744 u28 28),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4172 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z6166 u64 64) u128 128),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 Z2358 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z992,Z4732,Z992,Z992⟩,⟨(R u107 Z1830 107),(R (R Z6650 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,Z4866,Z1035,Z1035⟩,⟨(R u109 Z1925 109),Z6742,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2661,(R (R Z7478 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1171 23),(R (R (R Z5163 u14 14) u78 78) u100 100),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2065,(R (R Z6920 u16 16) u88 88),Z2065,Z2065⟩,⟨Z2795,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z390,Z3881,Z390,Z390⟩,⟨Z1354,(R Z5758 u100 100),Z1354,Z1354⟩,⟨(R u43 Z2245 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2975,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u79 Z811 79),Z4354,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6326,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z5089 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1981,(R Z6784 u30 30),Z1981,Z1981⟩,⟨Z2705,(R Z7512 u28 28),Z2705,Z2705⟩⟩,⟨⟨(R Z273 u14 14),Z3759,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1216,(R (R Z5179 u14 14) u78 78),Z1216,Z1216⟩,⟨(R Z2096 u100 100),(R (R Z6973 u30 30) u88 88),(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨(R Z2837 u87 87),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4036,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z5796 u100 100),Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R (R Z7826 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z907,(R Z4556 u100 100),Z907,Z907⟩,⟨Z1657,(R Z6493 u28 28),Z1657,Z1657⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R (R Z5120 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2012,(R (R Z6820 u30 30) u88 88),Z2012,Z2012⟩,⟨Z2749,(R Z7570 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u23 Z310 23),Z3813,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1301 u93 93),Z5358,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2179,(R (R Z7035 u64 64) u128 128),Z2179,Z2179⟩,⟨(R Z2864 u64 64),(R Z7702 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4152 u14 14) u78 78),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1450,Z6018,Z1450,Z1450⟩,⟨(R u109 Z2326 109),(R Z7263 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u23 Z941 23),Z4680,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1756,(R Z6586 u30 30),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z7411 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨⟨Z179,Z3652,Z179,Z179⟩,⟨(R u23 Z1152 23),(R (R Z5137 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2049,Z6860,Z2049,Z2049⟩,⟨Z2773,(R Z7601 u30 30),Z2773,Z2773⟩⟩,⟨⟨Z359,Z3859,Z359,Z359⟩,⟨Z1338,(R Z5476 u100 100),Z1338,Z1338⟩,⟨(R u43 Z2224 43),(R (R Z7106 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7753 u28 28) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4176 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1558,Z6206,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3094⟩,⟨⟨Z999,(R (R Z4756 u14 14) u78 78),Z999,Z999⟩,⟨Z1844,(R (R Z6686 u64 64) u128 128),Z1844,Z1844⟩,⟨(R u113 Z2612 113),Z7440,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1013 u28 28),(R (R Z4762 u14 14) u78 78),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1856,(R Z6722 u30 30),Z1856,Z1856⟩,⟨Z2626,(R Z7451 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3660,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u23 Z1157 23),(R (R Z5152 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2054,(R (R Z6877 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2778,(R (R Z7617 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z369,Z3864,Z369,Z369⟩,⟨Z1343,Z5491,Z1343,Z1343⟩,⟨(R u107 Z2230 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R (R (R Z7762 u28 28) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4186 u14 14) u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6238 u16 16),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2457 u16 16),(R Z7317 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3102⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),(R (R Z5076 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1955,Z6758,Z1955,Z1955⟩,⟨Z2672,(R Z7489 u88 88),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),Z3715,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1205 23),(R (R Z5168 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2072,(R Z6936 u28 28),Z2072,Z2072⟩,⟨(R u23 Z2807 23),(R (R Z7648 u28 28) u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z401,Z3886,Z401,Z401⟩,⟨Z1359,Z5772,Z1359,Z1359⟩,⟨(R u43 Z2250 43),(R Z7181 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2983,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u79 Z1617 79),(R (R Z6346 u64 64) u128 128),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2508 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R (R Z5095 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1987,(R Z6796 u28 28),Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z289,Z3764,Z289,Z289⟩,⟨Z1221,(R (R Z5184 u14 14) u78 78),Z1221,Z1221⟩,⟨(R Z2101 u100 100),(R Z6997 u28 28),(R Z2101 u100 100),(R Z2101 u100 100)⟩,⟨Z2843,(R Z7679 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4130 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1408,Z5954,Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R (R Z7839 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z923,(R Z4600 u100 100),Z923,Z923⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z6534 u28 28) u30 30),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2524 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,⟨Z1140,(R (R Z5125 u14 14) u78 78),Z1140,Z1140⟩,⟨Z2022,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2022,Z2022⟩,⟨Z2758,Z7580,Z2758,Z2758⟩⟩,⟨⟨Z330,Z3827,Z330,Z330⟩,⟨Z1307,(R Z5383 u100 100),Z1307,Z1307⟩,⟨Z2204,(R Z7054 u16 16),Z2204,Z2204⟩,⟨Z2872,(R (R Z7711 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4162 u14 14) u78 78),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1461,Z6110,Z1461,Z1461⟩,⟨(R u45 Z2331 45),Z7281,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3052⟩,⟨⟨(R Z983 u87 87),Z4700,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1780 u100 100),(R (R (R Z6599 u30 30) u64 64) u128 128),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2556 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z4766 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1862,Z6735,Z1862,Z1862⟩,⟨Z2645,(R Z7455 u30 30),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1161 23),(R (R Z5156 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2058,(R (R Z6900 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2782,(R (R Z7629 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z379 u16 16),Z3874,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1347,Z5611,Z1347,Z1347⟩,⟨(R u107 Z2238 107),(R Z7131 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2960,(R (R (R Z7768 u28 28) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u79 Z764 79),Z4268,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z6282 u16 16),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨Z2479,(R (R Z7323 u16 16) u30 30),Z2479,Z2479⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R Z5081 u14 14) u78 78),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1964,(R (R Z6770 u16 16) u30 30),Z1964,Z1964⟩,⟨(R Z2678 u100 100),(R (R Z7500 u64 64) u128 128),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨Z263,Z3721,Z263,Z263⟩,⟨(R u23 Z1209 23),(R (R Z5172 u14 14) u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2083,(R (R Z6958 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2819,(R (R Z7653 u30 30) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R Z405 u88 88),Z3990,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1383 u28 28),Z5777,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2271 107),(R Z7192 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2987,(R (R Z7807 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4458,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6374,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z1111,(R (R Z5099 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1991,(R Z6806 u88 88),Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z296,Z3774,Z296,Z296⟩,⟨(R u29 Z1261 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7005 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4141 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1412,(R Z5982 u88 88),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R (R Z7248 u28 28) u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R (R Z7847 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z929,(R Z4616 u100 100),Z929,Z929⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6554 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3620,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1144 u88 88),(R (R Z5130 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2038,(R Z6842 u28 28),Z2038,Z2038⟩,⟨Z2763,(R Z7593 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u79 Z341 79),Z3831,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1327,Z5408,Z1327,Z1327⟩,⟨(R u43 Z2212 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),(R (R Z7739 u28 28) u30 30),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4169 u14 14) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1477 29),Z6138,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R Z988 u87 87),Z4720,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1789 43),Z6630,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z7426 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z4809,Z1029,Z1029⟩,⟨(R u45 Z1904 45),(R Z6739 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2650,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z213 1),Z3686,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1167 23),(R (R (R Z5160 u14 14) u78 78) u100 100),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2062,(R (R Z6916 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2786,(R Z7635 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z384,Z3878,Z384,Z384⟩,⟨Z1351,Z5671,Z1351,Z1351⟩,⟨Z2242,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2242,Z2242⟩,⟨Z2970,(R Z7772 u30 30),Z2970,Z2970⟩⟩,⟨⟨(R (R u79 Z774 79) u111 111),Z4296,(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u23 Z1581 23),(R Z6314 u30 30),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7328 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R (R Z5085 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1973,Z6780,Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R Z7504 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z3735,Z270,Z270⟩,⟨Z1213,(R (R Z5176 u14 14) u78 78),Z1213,Z1213⟩,⟨Z2090,Z6967,Z2090,Z2090⟩,⟨Z2834,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),(R Z4016 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,Z5785,Z1388,Z1388⟩,⟨(R u45 Z2298 45),(R Z7215 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,Z7818,Z2991,Z2991⟩⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1126,(R (R Z5117 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1995,Z6815,Z1995,Z1995⟩,⟨Z2738,(R Z7567 u88 88),Z2738,Z2738⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1283,(R (R Z5192 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2176,(R (R Z7026 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2861 u64 64),(R Z7695 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4149 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1444,Z6002,Z1444,Z1444⟩,⟨(R u109 Z2323 109),(R Z7255 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z933,Z4648,Z933,Z933⟩,⟨Z1742,(R Z6570 u30 30),Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z7402 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3637,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1149 23),(R (R Z5134 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2046 u111 111),(R Z6850 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2770,(R Z7598 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z354,Z3849,Z354,Z354⟩,⟨Z1335,Z5442,Z1335,Z1335⟩,⟨(R u43 Z2221 43),(R (R Z7094 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R Z7745 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4173 u14 14) u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R u29 Z1489 29) u30 30),Z6174,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2360 109),(R (R Z7297 u16 16) u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3080⟩,⟨⟨Z993,(R (R Z4752 u14 14) u78 78),Z993,Z993⟩,⟨(R Z1833 u100 100),Z6678,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u113 Z2603 113),(R Z7434 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3433,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z4867,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1930 109),Z6746,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2663,(R (R Z7482 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1172 23),(R (R (R Z5164 u14 14) u78 78) u100 100),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2066,(R Z6928 u16 16),Z2066,Z2066⟩,⟨(R u23 Z2796 23),(R (R (R Z7643 u28 28) u30 30) u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z392,Z3882,Z392,Z392⟩,⟨Z1355,(R Z5759 u100 100),Z1355,Z1355⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7174 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2976,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z812 79),Z4360,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u23 Z1590 23),Z6330,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2495 49),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,(R (R Z5090 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1982,Z6788,Z1982,Z1982⟩,⟨(R u113 Z2708 113),Z7514,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z3760,Z276,Z276⟩,⟨Z1217,(R (R Z5180 u14 14) u78 78),Z1217,Z1217⟩,⟨(R Z2097 u100 100),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z2097 u100 100),(R Z2097 u100 100)⟩,⟨(R Z2838 u87 87),(R Z7667 u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1394,(R Z5802 u100 100),Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R (R Z7228 u28 28) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2995,(R (R Z7829 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z908,Z4568,Z908,Z908⟩,⟨Z1663,(R Z6498 u30 30),Z1663,Z1663⟩,⟨(R u113 Z2520 113),(R Z7374 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R (R Z5121 u14 14) u78 78),Z1130,Z1130⟩,⟨Z2017,(R Z6821 u88 88),Z2017,Z2017⟩,⟨Z2750,(R Z7573 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u23 Z316 23),Z3816,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R Z1302 u93 93),Z5362,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2197,(R (R Z7036 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2865 u64 64),(R Z7703 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4154 u14 14) u78 78) u100 100),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1452,Z6022,Z1452,Z1452⟩,⟨(R u109 Z2327 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u23 Z953 23),Z4684,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1774,(R Z6590 u30 30),Z1774,Z1774⟩,⟨(R u113 Z2552 113),Z7412,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3653,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1153 23),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2050,(R (R Z6862 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2774,(R Z7602 u30 30),Z2774,Z2774⟩⟩,⟨⟨Z360,Z3860,Z360,Z360⟩,⟨Z1339,Z5481,Z1339,Z1339⟩,⟨(R u43 Z2225 43),(R (R Z7108 u28 28) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7754 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R Z4178 u14 14) u78 78),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1560,Z6214,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3098⟩,⟨⟨Z1001,(R (R Z4758 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1847,Z6694,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u28 28),(R (R Z4763 u14 14) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1858,(R (R Z6730 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2628,(R (R (R Z7452 u28 28) u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3671,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u23 Z1158 23),(R (R Z5153 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2055,(R (R Z6880 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2779,Z7620,Z2779,Z2779⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨Z1344,Z5494,Z1344,Z1344⟩,⟨(R u107 Z2232 107),(R Z7118 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,(R Z7764 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4188 u14 14) u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z6246 u16 16) u88 88),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R (R Z5078 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1956,Z6759,Z1956,Z1956⟩,⟨(R Z2675 u100 100),Z7490,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨Z244,Z3716,Z244,Z244⟩,⟨(R u23 Z1206 23),(R (R Z5169 u14 14) u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2077,(R Z6937 u30 30),Z2077,Z2077⟩,⟨Z2815,(R (R Z7650 u28 28) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z3978 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1360,Z5773,Z1360,Z1360⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7186 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2984,Z7797,Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4432,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6362 u28 28),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z5096 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1988,Z6798,Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3765,Z292,Z292⟩,⟨Z1227,(R (R Z5185 u14 14) u78 78),Z1227,Z1227⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4132 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1409,Z5958,Z1409,Z1409⟩,⟨(R u45 Z2311 45),(R Z7238 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3005 43),(R (R Z7841 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z924,(R Z4604 u100 100),Z924,Z924⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z6538 u28 28),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2525 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3209⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z1141,(R (R Z5126 u14 14) u78 78),Z1141,Z1141⟩,⟨Z2025,(R (R Z6838 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2759,Z7584,Z2759,Z2759⟩⟩,⟨⟨(R u79 Z331 79),Z3828,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1315,(R Z5385 u100 100),Z1315,Z1315⟩,⟨Z2205,(R Z7055 u16 16),Z2205,Z2205⟩,⟨Z2878,(R (R Z7729 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4164 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1462 u76 76),Z6114,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2332 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3054⟩,⟨⟨(R Z984 u87 87),Z4704,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1781 u100 100),Z6618,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2557 113),(R Z7423 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4767 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1863,(R Z6736 u88 88),Z1863,Z1863⟩,⟨Z2646,(R Z7456 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z205 1),Z3682,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u23 Z1162 23),(R (R (R Z5157 u14 14) u78 78) u100 100),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2059,(R Z6905 u88 88),Z2059,Z2059⟩,⟨Z2783,(R (R Z7631 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨Z1348,Z5614,Z1348,Z1348⟩,⟨(R u107 Z2239 107),(R Z7134 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2962,(R Z7769 u30 30),Z2962,Z2962⟩⟩,⟨⟨(R u79 Z767 79),(R Z4280 u100 100),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1576 29),Z6294,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7324 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R (R Z5082 u14 14) u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1965,(R Z6772 u16 16),Z1965,Z1965⟩,⟨(R Z2679 u100 100),(R Z7501 u88 88),(R Z2679 u100 100),(R Z2679 u100 100)⟩⟩,⟨⟨Z266,Z3722,Z266,Z266⟩,⟨(R u23 Z1210 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2084,(R Z6959 u88 88),Z2084,Z2084⟩,⟨Z2821,(R (R Z7654 u30 30) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z406,Z4000,Z406,Z406⟩,⟨(R Z1384 u28 28),Z5779,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2274 107),(R Z7193 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2988,(R (R Z7811 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4460,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6386,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7345 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3569,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R (R Z5100 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1992,(R Z6809 u30 30),Z1992,Z1992⟩,⟨Z2731,(R (R Z7560 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u78 78),Z3794,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1266 29),(R (R Z5189 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R (R Z7688 u28 28) u30 30),Z2853,Z2853⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4142 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1440,(R Z5990 u28 28),Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R Z7251 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3018 43),(R (R Z7848 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z930,(R Z4620 u100 100),Z930,Z930⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6558 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3632,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1145 u88 88),(R (R Z5131 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,(R Z6843 u28 28),Z2041,Z2041⟩,⟨Z2764,(R Z7595 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1329 u28 28) u30 30),Z5414,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u43 Z2213 43),Z7069,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4170 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1484 29),Z6142,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 Z2356 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3076 u28 28)⟩,⟨⟨Z989,Z4724,Z989,Z989⟩,⟨(R u107 Z1827 107),Z6638,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z7427 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,Z4810,Z1030,Z1030⟩,⟨(R u109 Z1918 109),Z6740,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R (R Z7467 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1168 23),(R (R (R Z5161 u14 14) u78 78) u100 100),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2063,(R Z6917 u16 16),Z2063,Z2063⟩,⟨Z2787,(R Z7638 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,⟨Z1352,Z5697,Z1352,Z1352⟩,⟨(R u43 Z2243 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2971,(R Z7774 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),Z4318,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z6318,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7329 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1093 u93 93),(R (R Z5086 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1975,(R Z6781 u88 88),Z1975,Z1975⟩,⟨(R u49 Z2686 49),(R Z7507 u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3756,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1214,(R (R Z5177 u14 14) u78 78),Z1214,Z1214⟩,⟨Z2091,(R (R Z6970 u64 64) u128 128),Z2091,Z2091⟩,⟨(R Z2835 u87 87),(R Z7661 u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4020,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5786,Z1389,Z1389⟩,⟨(R u45 Z2299 45),(R Z7217 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,Z7821,Z2992,Z2992⟩⟩,⟨⟨Z904,Z4492,Z904,Z904⟩,⟨Z1652,(R (R Z6458 u30 30) u88 88),Z1652,Z1652⟩,⟨(R u113 Z2517 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R (R (R Z5118 u14 14) u78 78) u100 100),Z1127,Z1127⟩,⟨Z1996,(R (R Z6817 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2745,(R (R Z7568 u28 28) u88 88),Z2745,Z2745⟩⟩,⟨⟨(R u23 Z303 23),Z3803,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1284,Z5347,Z1284,Z1284⟩,⟨Z2177,(R (R Z7030 u64 64) u128 128),Z2177,Z2177⟩,⟨(R Z2862 u64 64),(R (R (R Z7696 u28 28) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4150 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1446,Z6010,Z1446,Z1446⟩,⟨(R u109 Z2324 109),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z934,Z4656,Z934,Z934⟩,⟨Z1754,(R Z6574 u30 30),Z1754,Z1754⟩,⟨(R u113 Z2549 113),Z7406,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3252⟩⟩,⟨⟨⟨Z164,Z3639,Z164,Z164⟩,⟨(R u23 Z1150 23),(R (R Z5135 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2047 u111 111),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2771,(R Z7599 u30 30),Z2771,Z2771⟩⟩,⟨⟨Z356,Z3854,Z356,Z356⟩,⟨Z1336,(R Z5473 u100 100),Z1336,Z1336⟩,⟨(R u43 Z2222 43),(R Z7097 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,(R (R Z4174 u14 14) u78 78),Z618,Z618⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z6194 u28 28),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2361 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3082⟩,⟨⟨Z995,(R (R Z4753 u14 14) u78 78),Z995,Z995⟩,⟨Z1840,Z6682,Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z7435 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R Z4872 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1931 109),(R (R Z6747 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,(R (R Z7485 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1202 23),(R (R Z5165 u14 14) u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2067,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2067,Z2067⟩,⟨(R u23 Z2797 23),(R (R Z7644 u28 28) u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z394,Z3883,Z394,Z394⟩,⟨Z1356,(R Z5760 u100 100),Z1356,Z1356⟩,⟨(R u43 Z2247 43),(R Z7175 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z813 79),Z4366,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u79 Z1604 79),Z6334,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2505 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,(R (R Z5092 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1983,(R (R Z6792 u64 64) u128 128),Z1983,Z1983⟩,⟨(R u113 Z2712 113),(R Z7526 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z277,Z3761,Z277,Z277⟩,⟨Z1218,(R (R Z5181 u14 14) u78 78),Z1218,Z1218⟩,⟨(R Z2098 u100 100),(R (R Z6991 u64 64) u128 128),(R Z2098 u100 100),(R Z2098 u100 100)⟩,⟨(R Z2839 u87 87),(R Z7669 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,⟨Z1395,(R Z5803 u100 100),Z1395,Z1395⟩,⟨(R u45 Z2307 45),(R Z7231 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2996,(R (R Z7832 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z920,Z4576,Z920,Z920⟩,⟨(R Z1672 u88 88),Z6514,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2521 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R (R Z5122 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2018,(R Z6824 u88 88),Z2018,Z2018⟩,⟨Z2754,(R Z7575 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u23 Z319 23),Z3817,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1304,Z5377,Z1304,Z1304⟩,⟨Z2201,Z7042,Z2201,Z2201⟩,⟨(R Z2866 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R (R Z4156 u14 14) u78 78) u100 100),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1454,(R (R Z6026 u64 64) u128 128),Z1454,Z1454⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7271 u64 64) u128 128),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u107 Z3042 107)⟩,⟨⟨Z960,Z4688,Z960,Z960⟩,⟨Z1775,(R Z6594 u30 30),Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R Z7413 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3654,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u23 Z1154 23),(R (R Z5149 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2051,Z6863,Z2051,Z2051⟩,⟨Z2775,(R Z7603 u30 30),Z2775,Z2775⟩⟩,⟨⟨Z363,Z3861,Z363,Z363⟩,⟨Z1340,Z5482,Z1340,Z1340⟩,⟨(R u107 Z2226 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R Z7755 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z4180 u14 14) u78 78),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1563,Z6218,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1002,(R (R (R Z4759 u14 14) u78 78) u100 100),Z1002,Z1002⟩,⟨Z1849,(R (R Z6698 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z7444 u28 28) u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R (R Z4764 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1859,Z6731,Z1859,Z1859⟩,⟨Z2633,(R Z7453 u30 30),Z2633,Z2633⟩⟩,⟨⟨Z194,Z3672,Z194,Z194⟩,⟨(R u23 Z1159 23),(R (R Z5154 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2056,(R (R Z6883 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2780,(R (R Z7622 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R Z377 u16 16),Z3868,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1345,Z5503,Z1345,Z1345⟩,⟨(R u107 Z2233 107),(R Z7119 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2958,(R (R (R Z7765 u28 28) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u79 Z758 79),Z4264,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1572,(R (R Z6254 u16 16) u28 28),Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7320 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R (R Z5079 u14 14) u78 78) u100 100),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1959,(R (R Z6763 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2676,(R Z7491 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨(R u23 Z1207 23),(R (R Z5170 u14 14) u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2078,Z6942,Z2078,Z2078⟩,⟨Z2816,(R (R (R (R Z7651 u28 28) u64 64) u88 88) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z3980 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1371,Z5775,Z1371,Z1371⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2985,(R (R Z7802 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4448,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R Z6366 u30 30),Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5097 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1989,Z6800,Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3767,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R (R Z5186 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7001 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z495,(R (R Z4138 u14 14) u78 78),Z495,Z495⟩,⟨Z1410,Z5962,Z1410,Z1410⟩,⟨(R u45 Z2312 45),(R Z7239 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3009 43),(R (R Z7842 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z926,(R Z4608 u100 100),Z926,Z926⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z6542 u28 28),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u49 Z2526 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3618,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1142 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2028,(R (R Z6839 u28 28) u30 30),Z2028,Z2028⟩,⟨Z2760,(R Z7589 u28 28),Z2760,Z2760⟩⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,⟨Z1316,(R Z5389 u100 100),Z1316,Z1316⟩,⟨Z2206,(R (R Z7056 u16 16) u88 88),Z2206,Z2206⟩,⟨(R Z2887 u128 128),(R (R Z7732 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4166 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1463 u76 76),(R Z6130 u28 28),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2334 45),Z7285,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z985 u87 87),Z4712,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1782,Z6622,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R Z7424 u28 28) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,(R Z4804 u100 100),Z1024,Z1024⟩,⟨Z1890,Z6737,Z1890,Z1890⟩,⟨Z2647,(R Z7457 u30 30),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1163 23),(R (R (R Z5158 u14 14) u78 78) u100 100),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2060,Z6906,Z2060,Z2060⟩,⟨Z2784,(R (R Z7632 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z381,Z3876,Z381,Z381⟩,⟨Z1349,Z5615,Z1349,Z1349⟩,⟨(R u107 Z2240 107),(R (R (R Z7136 u28 28) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2963,(R Z7770 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R (R u79 Z772 79) u111 111),Z4292,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R u23 Z1577 23),Z6306,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2483 u111 111),(R Z7325 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5083 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1967,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1967,Z1967⟩,⟨(R Z2680 u100 100),(R (R Z7502 u28 28) u88 88),(R Z2680 u100 100),(R Z2680 u100 100)⟩⟩,⟨⟨(R Z268 u14 14),Z3724,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1211 23),(R (R Z5174 u14 14) u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2085,(R Z6961 u28 28),Z2085,Z2085⟩,⟨Z2827,(R (R Z7655 u30 30) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),Z4004,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),Z5783,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7201 u64 64) u128 128),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z2989,(R (R Z7816 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4464,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6394,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1117 u30 30),(R (R Z5101 u14 14) u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1993,Z6810,Z1993,Z1993⟩,⟨Z2734,(R (R Z7563 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),Z3795,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1267 29),(R (R Z5190 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2155,(R (R Z7015 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2856,(R Z7689 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4143 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1441,(R Z5994 u30 30),Z1441,Z1441⟩,⟨(R u109 Z2317 109),(R Z7253 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3019 43),(R (R Z7850 u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z931,Z4636,Z931,Z931⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6562 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7399 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3633,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1146,(R (R Z5132 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z2043 u111 111),(R (R (R Z6847 u28 28) u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2768,(R (R (R Z7596 u28 28) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z349 u87 87),Z3847,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5438,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2214 43),(R Z7070 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7743 u28 28),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z4171 u14 14) u78 78),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R (R u29 Z1487 29) u30 30),Z6158,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2357 109),(R Z7294 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z990,Z4728,Z990,Z990⟩,⟨(R u107 Z1828 107),Z6642,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),(R Z7429 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,Z4865,Z1031,Z1031⟩,⟨(R u109 Z1924 109),Z6741,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2659,(R (R Z7473 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z225 65),Z3694,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1170 23),(R (R (R Z5162 u14 14) u78 78) u100 100),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2064,(R Z6919 u16 16),Z2064,Z2064⟩,⟨Z2790,(R Z7639 u88 88),Z2790,Z2790⟩⟩,⟨⟨Z388,Z3880,Z388,Z388⟩,⟨Z1353,(R Z5757 u100 100),Z1353,Z1353⟩,⟨(R u43 Z2244 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2973,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R u79 Z776 79) u111 111),Z4342,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R u29 Z1585 29),Z6322,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2490 49),(R Z7330 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5087 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1979,(R Z6783 u28 28),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3758,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1215,(R (R Z5178 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2095,(R (R Z6972 u28 28) u88 88),Z2095,Z2095⟩,⟨(R Z2836 u87 87),(R Z7664 u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5787,Z1391,Z1391⟩,⟨(R u45 Z2300 45),Z7223,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R (R Z7822 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z906,Z4496,Z906,Z906⟩,⟨Z1654,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1654,Z1654⟩,⟨(R u113 Z2518 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R (R Z5119 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2006,(R (R Z6819 u28 28) u88 88),Z2006,Z2006⟩,⟨Z2748,(R (R Z7569 u30 30) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u23 Z306 23),Z3810,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1290,(R Z5354 u100 100),Z1290,Z1290⟩,⟨Z2178,(R (R Z7033 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2863,(R Z7697 u30 30),Z2863,Z2863⟩⟩,⟨⟨Z512,(R (R Z4151 u14 14) u78 78),Z512,Z512⟩,⟨Z1448,Z6014,Z1448,Z1448⟩,⟨(R u109 Z2325 109),(R Z7257 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z936,Z4676,Z936,Z936⟩,⟨Z1755,(R Z6582 u30 30),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3255⟩⟩,⟨⟨⟨Z173,Z3641,Z173,Z173⟩,⟨(R u23 Z1151 23),(R (R Z5136 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2048 u111 111),Z6857,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2772,(R Z7600 u30 30),Z2772,Z2772⟩⟩,⟨⟨Z357,Z3858,Z357,Z357⟩,⟨Z1337,(R Z5474 u100 100),Z1337,Z1337⟩,⟨(R u43 Z2223 43),(R Z7098 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R Z7749 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4175 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1556,(R Z6198 u30 30),Z1556,Z1556⟩,⟨(R u109 Z2363 109),(R Z7303 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3093⟩,⟨⟨Z996,(R (R Z4755 u14 14) u78 78),Z996,Z996⟩,⟨Z1841,(R (R Z6685 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u113 Z2605 113),Z7436,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),(R (R Z5073 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1939,(R Z6748 u16 16),Z1939,Z1939⟩,⟨Z2667,(R (R Z7487 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1203 23),(R (R Z5166 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2068,Z6933,Z2068,Z2068⟩,⟨(R u23 Z2802 23),(R (R Z7646 u28 28) u88 88),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z397,Z3884,Z397,Z397⟩,⟨Z1357,Z5764,Z1357,Z1357⟩,⟨(R u43 Z2248 43),(R (R Z7176 u16 16) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2979,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z823,Z4422,Z823,Z823⟩,⟨Z1605,Z6338,Z1605,Z1605⟩,⟨(R u113 Z2506 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,(R (R (R Z5093 u14 14) u78 78) u100 100),Z1099,Z1099⟩,⟨Z1985,Z6793,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z3762,Z285,Z285⟩,⟨Z1219,(R (R Z5182 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2099,(R (R Z6992 u28 28) u30 30),Z2099,Z2099⟩,⟨Z2840,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4126 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1397,Z5839,Z1397,Z1397⟩,⟨(R u45 Z2308 45),(R Z7234 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2997,Z7834,Z2997,Z2997⟩⟩,⟨⟨Z921,Z4584,Z921,Z921⟩,⟨(R (R Z1673 u88 88) u128 128),Z6518,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨Z2522,(R Z7379 u16 16),Z2522,Z2522⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R (R Z5123 u14 14) u78 78),Z1138,Z1138⟩,⟨Z2020,(R Z6825 u88 88),Z2020,Z2020⟩,⟨Z2756,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R Z322 u15 15),Z3823,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨(R Z1305 u93 93),Z5378,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2202,(R Z7043 u28 28),Z2202,Z2202⟩,⟨Z2867,Z7705,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4158 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1457,(R Z6066 u30 30),Z1457,Z1457⟩,⟨Z2329,Z7276,Z2329,Z2329⟩,(R u107 Z3044 107)⟩,⟨⟨Z970,Z4692,Z970,Z970⟩,⟨(R Z1778 u100 100),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2554 113),(R Z7414 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3656,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u23 Z1155 23),(R (R Z5150 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2052,(R (R Z6868 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2776,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z365,Z3862,Z365,Z365⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z7110 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R (R (R Z7758 u28 28) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4182 u14 14) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1566 u78 78) u93 93),Z6222,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2435,(R (R Z7308 u16 16) u88 88),Z2435,Z2435⟩,(R Z3100 u128 128)⟩,⟨⟨Z1005,(R (R Z4760 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1850,(R (R Z6706 u64 64) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z7448 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39211 ok39211)
