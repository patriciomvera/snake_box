import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30763 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203051) (lf 9023168513626180) (lf 3589)) (node (lf 8139281) (lf 17062862796824) (lf 8139281) (lf 8139281)) (node (lf 13576213061) (lf 26888683592) (lf 13576213061) (lf 13576213061)) (node (lf 30722629) (lf 28369779768) (lf 30722629) (lf 30722629))) (node (node (lf 4758337233296296964) (lf 200035) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 7663276553) (lf 12529507520540) (lf 7663276553) (lf 7663276553)) (node (lf 11687544482993220) (lf 33873262688) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 33884326092) (lf 15961199501320) (lf 33884326092) (lf 33884326092))) (node (node (lf 23526186635) (lf 28505319452) (lf 23526186635) (lf 23526186635)) (node (lf 63792787) (lf 27413485596) (lf 63792787) (lf 63792787)) (node (lf 108227) (lf 16795909023756) (lf 108227) (lf 108227)) (node (lf 32943483573) (lf 6625951826855956) (lf 32943483573) (lf 32943483573))) (node (node (lf 4974933052512019460) (lf 23123212304) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 10985778093516840) (lf 25811271710) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 6237280849675981850) (lf 14522670142502) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6886012573489609790) (lf 17614499770406) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 75403) (lf 198969) (lf 75403) (lf 75403)) (node (lf 10280715586651140) (lf 6344752262828056) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 101959) (lf 28504579156) (lf 101959) (lf 101959)) (node (lf 31252071) (lf 16383604743228) (lf 31252071) (lf 31252071))) (node (node (lf 27022144137) (lf 215971) (lf 27022144137) (lf 27022144137)) (node (lf 20492642436106) (lf 27693980700) (lf 20492642436106) (lf 20492642436106)) (node (lf 58038925) (lf 33319088224) (lf 58038925) (lf 58038925)) (node (lf 32138435758) (lf 8599298724896776) (lf 32138435758) (lf 32138435758))) (node (node (lf 7258857692533894) (lf 14594742986782) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 7664323093) (lf 13216729550878) (lf 7664323093) (lf 7664323093)) (node (lf 32939281045) (lf 15352397864974) (lf 32939281045) (lf 32939281045)) (node (lf 17345866345) (lf 9021512803721236) (lf 17345866345) (lf 17345866345))) (node (node (lf 77335) (lf 8877338803584016) (lf 77335) (lf 77335)) (node (lf 13081980261530) (lf 8881051534403614) (lf 13081980261530) (lf 13081980261530)) (node (lf 113245) (lf 17620549566502) (lf 113245) (lf 113245)) (node (lf 67498176) (lf 17616110380080) (lf 67498176) (lf 67498176)))) (node (node (node (lf 43324037) (lf 209221) (lf 43324037) (lf 43324037)) (node (lf 5299825683971458054) (lf 13218338596888) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132489) (lf 17068247281716) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 17623383081064) (lf 16267907625) (lf 16267907625))) (node (node (lf 44899979) (lf 219519) (lf 44899979) (lf 44899979)) (node (lf 49633957) (lf 25817016348) (lf 49633957) (lf 49633957)) (node (lf 8389164252630158) (lf 28355620872) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64875251) (lf 6696319497816076) (lf 64875251) (lf 64875251))) (node (node (lf 6581131785) (lf 26219692084) (lf 6581131785) (lf 6581131785)) (node (lf 32930876053) (lf 12392901142558) (lf 32930876053) (lf 32930876053)) (node (lf 111255) (lf 14526155098132) (lf 111255) (lf 111255)) (node (lf 17625670871256) (lf 17614231330852) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 14955017) (lf 13218604936208) (lf 14955017) (lf 14955017)) (node (lf 66419381) (lf 14179610172456) (lf 66419381) (lf 66419381)) (node (lf 48719) (lf 16795916888106) (lf 48719) (lf 48719)) (node (lf 204045) (lf 16791473516594) (lf 204045) (lf 204045)))) (node (node (node (lf 43848327) (lf 217429) (lf 43848327) (lf 43848327)) (node (lf 6587436581) (lf 17337741787160) (lf 6587436581) (lf 6587436581)) (node (lf 8177644761352328) (lf 24460705846) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152811) (lf 11288260397064) (lf 29152811) (lf 29152811))) (node (node (lf 27560057483) (lf 26212352024) (lf 27560057483) (lf 27560057483)) (node (lf 16378768215182) (lf 27430787100) (lf 16378768215182) (lf 16378768215182)) (node (lf 25469513) (lf 14522126453772) (lf 25469513) (lf 25469513)) (node (lf 6705727163172169780) (lf 9023160997433356) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 27955370120) (lf 17070935568468) (lf 27955370120) (lf 27955370120)) (node (lf 13081309170838) (lf 8738115021727774) (lf 13081309170838) (lf 13081309170838)) (node (lf 31769177) (lf 29973573668) (lf 31769177) (lf 31769177)) (node (lf 16807934525) (lf 8598065532402724) (lf 16807934525) (lf 16807934525))) (node (node (lf 7612941) (lf 14587881629712) (lf 7612941) (lf 7612941)) (node (lf 50163359) (lf 13766469128232) (lf 50163359) (lf 50163359)) (node (lf 6381115388755739682) (lf 32804497456) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 217375) (lf 17623358165048) (lf 217375) (lf 217375))))) (node (node (node (node (lf 9735) (lf 198961) (lf 9023170124238928) (lf 9735)) (node (lf 25442841) (lf 11840996260888) (lf 25442841) (lf 25442841)) (node (lf 5840189336935760900) (lf 28499296340) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 29985120312) (lf 64344805) (lf 64344805))) (node (node (lf 22720877191) (lf 205711) (lf 22720877191) (lf 22720877191)) (node (lf 22726658697) (lf 14178781253660) (lf 22726658697) (lf 22726658697)) (node (lf 11687544482990092) (lf 33873263740) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 17348774959276) (lf 14311925772296) (lf 17348774959276) (lf 17348774959276))) (node (node (lf 27821153927) (lf 51182620) (lf 27821153927) (lf 27821153927)) (node (lf 7664330277) (lf 17344989535260) (lf 7664330277) (lf 7664330277)) (node (lf 15726848581) (lf 14519711049742) (lf 15726848581) (lf 15726848581)) (node (lf 8742593090398388) (lf 6626089265810452) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 28628560531) (lf 14038120544272) (lf 28628560531) (lf 28628560531)) (node (lf 50166443) (lf 13765126950942) (lf 50166443) (lf 50166443)) (node (lf 128733) (lf 14523743888422) (lf 128733) (lf 128733)) (node (lf 17347443297) (lf 8177090283216934) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 68101) (lf 203069) (lf 68101) (lf 68101)) (node (lf 24337795717) (lf 8737289582694424) (lf 24337795717) (lf 24337795717)) (node (lf 54366919) (lf 26889207880) (lf 54366919) (lf 54366919)) (node (lf 64869095) (lf 15352410447934) (lf 64869095) (lf 64869095))) (node (node (lf 7048439726935172) (lf 201607) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31587130027) (lf 33868019740) (lf 31587130027) (lf 31587130027)) (node (lf 6020685853485732934) (lf 55361072) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29151793) (lf 9023985094289416) (lf 29151793) (lf 29151793))) (node (node (lf 7259959083209862) (lf 26213940254) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15719492133) (lf 11566111543326) (lf 15719492133) (lf 15719492133)) (node (lf 8599858840176788) (lf 14521860114452) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770117435480) (lf 9023986704902164) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 40185479) (lf 7259544870211600) (lf 40185479) (lf 40185479)) (node (lf 17205148865690) (lf 8883525435584542) (lf 17205148865690) (lf 17205148865690)) (node (lf 25475613) (lf 14523744937002) (lf 25475613) (lf 25475613)) (node (lf 201987) (lf 32779563056) (lf 201987) (lf 201987)))) (node (node (node (lf 51714693) (lf 216393) (lf 51714693) (lf 51714693)) (node (lf 24606232199) (lf 8738114216421400) (lf 24606232199) (lf 24606232199)) (node (lf 31325523653) (lf 14042957649972) (lf 31325523653) (lf 31325523653)) (node (lf 31333388969) (lf 17624993693812) (lf 31333388969) (lf 31333388969))) (node (node (lf 7118946179815563) (lf 13421542128656) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25681548967) (lf 17341499861020) (lf 25681548967) (lf 25681548967)) (node (lf 13040393805) (lf 14527762571272) (lf 13040393805) (lf 13040393805)) (node (lf 65922739) (lf 13075507339276) (lf 65922739) (lf 65922739))) (node (node (lf 12853769) (lf 50380835) (lf 12853769) (lf 12853769)) (node (lf 16791892478100) (lf 14042168596510) (lf 16791892478100) (lf 16791892478100)) (node (lf 114375) (lf 15972888006676) (lf 114375) (lf 114375)) (node (lf 128635) (lf 9019453366887460) (lf 128635) (lf 128635))) (node (node (lf 14863981684872) (lf 14044580845584) (lf 14863981684872) (lf 14863981684872)) (node (lf 34007775917) (lf 7471478959269928) (lf 34007775917) (lf 34007775917)) (node (lf 114335) (lf 28366627888) (lf 114335) (lf 114335)) (node (lf 203023) (lf 9023166097707058) (lf 203023) (lf 203023)))) (node (node (node (lf 52240007) (lf 214359) (lf 52240007) (lf 52240007)) (node (lf 7663276583) (lf 23395318812) (lf 7663276583) (lf 7663276583)) (node (lf 20748875) (lf 17069324169288) (lf 20748875) (lf 20748875)) (node (lf 120523) (lf 8174062599686152) (lf 120523) (lf 120523))) (node (node (lf 27560057477) (lf 26216517660) (lf 27560057477) (lf 27560057477)) (node (lf 91699) (lf 33336389660) (lf 91699) (lf 91699)) (node (lf 28105874121) (lf 28356665356) (lf 28105874121) (lf 28105874121)) (node (lf 33484564149) (lf 19073622030) (lf 33484564149) (lf 33484564149))) (node (node (lf 39660179) (lf 51182688) (lf 39660179) (lf 39660179)) (node (lf 16930540702870) (lf 7049402587835422) (lf 16930540702870) (lf 16930540702870)) (node (lf 65385173) (lf 15349987703844) (lf 65385173) (lf 65385173)) (node (lf 13378874296023100) (lf 9023164218658852) (lf 13378874296023100) (lf 13378874296023100))) (node (node (lf 5119330265992800268) (lf 17336668583952) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 50691260) (lf 24204892212) (lf 50691260) (lf 50691260)) (node (lf 117443) (lf 28366630962) (lf 117443) (lf 117443)) (node (lf 199973) (lf 8176268602279996) (lf 199973) (lf 199973))))) (node (node (node (node (lf 4650039322884967428) (lf 197939) (lf 9023997979191400) (lf 4650039322884967428)) (node (lf 20003) (lf 13215385795608) (lf 20003) (lf 20003)) (node (lf 28641168005) (lf 45153376) (lf 28641168005) (lf 28641168005)) (node (lf 117445) (lf 32804497464) (lf 117445) (lf 117445))) (node (node (lf 20573393541) (lf 199029) (lf 20573393541) (lf 20573393541)) (node (lf 22726396040) (lf 17339889242140) (lf 22726396040) (lf 22726396040)) (node (lf 53843597) (lf 14595397822536) (lf 53843597) (lf 53843597)) (node (lf 33349223) (lf 6909074462504968) (lf 33349223) (lf 33349223))) (node (node (lf 23529856651) (lf 13424498599966) (lf 23529856651) (lf 23529856651)) (node (lf 8201201173) (lf 33317503004) (lf 8201201173) (lf 8201201173)) (node (lf 6128983214411523092) (lf 15346760698894) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31780407) (lf 8597238751192084) (lf 31780407) (lf 31780407))) (node (node (lf 28635902613) (lf 11840994163728) (lf 28635902613) (lf 28635902613)) (node (lf 65895091) (lf 8739764289181726) (lf 65895091) (lf 65895091)) (node (lf 114331) (lf 15349719791654) (lf 114331) (lf 114331)) (node (lf 33880697) (lf 17615036637226) (lf 33880697) (lf 33880697)))) (node (node (node (lf 5511685) (lf 197951) (lf 5511685) (lf 5511685)) (node (lf 15692245061797) (lf 25814970392) (lf 15692245061797) (lf 15692245061797)) (node (lf 54365831) (lf 33868544096) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 15971293122640) (lf 62770855) (lf 62770855))) (node (node (lf 3938827) (lf 215421) (lf 3938827) (lf 3938827)) (node (lf 61693611) (lf 50420764) (lf 61693611) (lf 61693611)) (node (lf 28105873039) (lf 15346490689544) (lf 28105873039) (lf 28105873039)) (node (lf 33870417) (lf 6694807669316620) (lf 33870417) (lf 33870417))) (node (node (lf 6581132813) (lf 26219732020) (lf 6581132813) (lf 6581132813)) (node (lf 25414690453) (lf 25814973470) (lf 25414690453) (lf 25414690453)) (node (lf 61017) (lf 15347299144724) (lf 61017) (lf 61017)) (node (lf 6777925769845846072) (lf 7329778860313636) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 41758343) (lf 12392629037072) (lf 41758343) (lf 41758343)) (node (lf 42428819484) (lf 25814978600) (lf 42428819484) (lf 42428819484)) (node (lf 32815693) (lf 14526160865322) (lf 32815693) (lf 32815693)) (node (lf 209815) (lf 16380497262640) (lf 209815) (lf 209815)))) (node (node (node (lf 6907426824589445) (lf 216397) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31050256007) (lf 14594338760728) (lf 31050256007) (lf 31050256007)) (node (lf 28104297097) (lf 25817563190) (lf 28104297097) (lf 28104297097)) (node (lf 33481396905) (lf 6694669693491208) (lf 33481396905) (lf 33481396905))) (node (node (lf 9431338016052228) (lf 26212317208) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 32128196267) (lf 14043220831260) (lf 32128196267) (lf 32128196267)) (node (lf 10892382737) (lf 16383591111688) (lf 10892382737) (lf 10892382737)) (node (lf 16808995429) (lf 15961736376332) (lf 16808995429) (lf 16808995429))) (node (node (lf 28089589389) (lf 51216510) (lf 28089589389) (lf 28089589389)) (node (lf 8470687283) (lf 17065825595422) (lf 8470687283) (lf 8470687283)) (node (lf 102039) (lf 17622155460628) (lf 102039) (lf 102039)) (node (lf 66451187) (lf 15964957601828) (lf 66451187) (lf 66451187))) (node (node (lf 29031213192) (lf 17068237844496) (lf 29031213192) (lf 29031213192)) (node (lf 17062194719) (lf 12529518537768) (lf 17062194719) (lf 17062194719)) (node (lf 54885) (lf 29979867184) (lf 54885) (lf 54885)) (node (lf 202005) (lf 16792815695928) (lf 202005) (lf 202005)))) (node (node (node (lf 70153) (lf 207763) (lf 70153) (lf 70153)) (node (lf 14107824679) (lf 14589757504540) (lf 14107824679) (lf 14107824679)) (node (lf 53843595) (lf 14596228294734) (lf 53843595) (lf 53843595)) (node (lf 62772907) (lf 7329775102217224) (lf 62772907) (lf 62772907))) (node (node (lf 14041896524426) (lf 26219669532) (lf 14041896524426) (lf 14041896524426)) (node (lf 10774258872239122) (lf 14183076237340) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 28105611464) (lf 15349712975884) (lf 28105611464) (lf 28105611464)) (node (lf 34022484709) (lf 14312731078670) (lf 34022484709) (lf 34022484709))) (node (node (lf 7400970914441363) (lf 5569595485728784) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664849433) (lf 12528176360478) (lf 7664849433) (lf 7664849433)) (node (lf 65385113) (lf 15352403632164) (lf 65385113) (lf 65385113)) (node (lf 67500789) (lf 12941557522470) (lf 67500789) (lf 67500789))) (node (node (lf 15277104901262) (lf 23393744920) (lf 15277104901262) (lf 15277104901262)) (node (lf 67207870) (lf 33331697784) (lf 67207870) (lf 67207870)) (node (lf 124651) (lf 14527773581362) (lf 124651) (lf 124651)) (node (lf 208165) (lf 9021518172430396) (lf 208165) (lf 208165))))) (node (node (node (node (lf 99973) (lf 207155) (lf 99973) (lf 99973)) (node (lf 10277415441155076) (lf 8877339877325848) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 7473132551373956) (lf 24204853300) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60132005) (lf 14526165583932) (lf 60132005) (lf 60132005))) (node (node (lf 27017941637) (lf 203659) (lf 27017941637) (lf 27017941637)) (node (lf 31182899336) (lf 24472742940) (lf 31182899336) (lf 31182899336)) (node (lf 58041037) (lf 17344721109068) (lf 58041037) (lf 58041037)) (node (lf 32139496654) (lf 7331424369671176) (lf 32139496654) (lf 32139496654))) (node (node (lf 27824823943) (lf 26222869534) (lf 27824823943) (lf 27824823943)) (node (lf 15717393941) (lf 33319088156) (lf 15717393941) (lf 15717393941)) (node (lf 32940337813) (lf 14523737596942) (lf 32940337813) (lf 32940337813)) (node (lf 65400503) (lf 17612083851284) (lf 65400503) (lf 65400503))) (node (node (lf 14592728181394) (lf 13215383698448) (lf 14592728181394) (lf 14592728181394)) (node (lf 50157211) (lf 8880639217540126) (lf 50157211) (lf 50157211)) (node (lf 128715) (lf 15971282112550) (lf 128715) (lf 128715)) (node (lf 34560406209) (lf 9020141366966314) (lf 34560406209) (lf 34560406209)))) (node (node (node (lf 18098693) (lf 200005) (lf 18098693) (lf 18098693)) (node (lf 85543) (lf 17340433496088) (lf 85543) (lf 85543)) (node (lf 10890808901) (lf 12531129150516) (lf 10890808901) (lf 10890808901)) (node (lf 119401) (lf 16386429344872) (lf 119401) (lf 119401))) (node (node (lf 40704651) (lf 211867) (lf 40704651) (lf 40704651)) (node (lf 45438629) (lf 33331671068) (lf 45438629) (lf 45438629)) (node (lf 32132404879) (lf 15347295998984) (lf 32132404879) (lf 32132404879)) (node (lf 25305976197200) (lf 10189285632012) (lf 25305976197200) (lf 25305976197200))) (node (node (lf 10876100105) (lf 51207264) (lf 10876100105) (lf 10876100105)) (node (lf 32930883221) (lf 23126917150) (lf 32930883221) (lf 32930883221)) (node (lf 111315) (lf 28358766612) (lf 111315) (lf 111315)) (node (lf 33484559065) (lf 22026412068) (lf 33484559065) (lf 33484559065))) (node (node (lf 78361) (lf 25815490576) (lf 78361) (lf 78361)) (node (lf 50690741) (lf 12392903764008) (lf 50690741) (lf 50690741)) (node (lf 66435797) (lf 15971283161130) (lf 66435797) (lf 66435797)) (node (lf 206089) (lf 17623358165040) (lf 206089) (lf 206089)))) (node (node (node (lf 10231303) (lf 216399) (lf 10231303) (lf 10231303)) (node (lf 15828877659782) (lf 8740313239693336) (lf 15828877659782) (lf 15828877659782)) (node (lf 31327621769) (lf 13768348176438) (lf 31327621769) (lf 31327621769)) (node (lf 17073763356840) (lf 6694807132445704) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 9434638161548292) (lf 26222866456) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 32123997839) (lf 17066889341980) (lf 32123997839) (lf 32123997839)) (node (lf 13040392777) (lf 17622152314888) (lf 13040392777) (lf 13040392777)) (node (lf 16271059509) (lf 8597924872222732) (lf 16271059509) (lf 16271059509))) (node (node (lf 14313150027912) (lf 14183643782220) (lf 14313150027912) (lf 14313150027912)) (node (lf 5588619561984091158) (lf 13218340169758) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374409) (lf 15347303339044) (lf 23374409) (lf 23374409)) (node (lf 128747) (lf 8175715625236516) (lf 128747) (lf 128747))) (node (node (lf 81563) (lf 13763247902736) (lf 81563) (lf 81563)) (node (lf 50691743) (lf 25813893160) (lf 50691743) (lf 50691743)) (node (lf 58983) (lf 28374507568) (lf 58983) (lf 58983)) (node (lf 212253) (lf 15970863194168) (lf 212253) (lf 212253)))) (node (node (node (lf 9808654857) (lf 217441) (lf 9808654857) (lf 9808654857)) (node (lf 14105727525) (lf 21239446556) (lf 14105727525) (lf 14105727525)) (node (lf 105037) (lf 17070934782036) (lf 105037) (lf 105037)) (node (lf 66439885) (lf 18268315656) (lf 66439885) (lf 66439885))) (node (node (lf 9505142734590982) (lf 51216412) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 63793843) (lf 26876612636) (lf 63793843) (lf 63793843)) (node (lf 28105085072) (lf 15971275296780) (lf 28105085072) (lf 28105085072)) (node (lf 33484556981) (lf 9021511998414862) (lf 33484556981) (lf 33484556981))) (node (node (lf 11416121877) (lf 7469551592681488) (lf 11416121877) (lf 11416121877)) (node (lf 16255314473) (lf 13769706606622) (lf 16255314473) (lf 16255314473)) (node (lf 42523) (lf 16385209064484) (lf 42523) (lf 42523)) (node (lf 9024618900863164) (lf 12941557526566) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 7824008685366414) (lf 13764315330584) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 102083) (lf 24472764470) (lf 102083) (lf 102083)) (node (lf 117349) (lf 17620552712242) (lf 117349) (lf 117349)) (node (lf 204071) (lf 9023579756747836) (lf 204071) (lf 204071)))))) (node (node (node (node (node (lf 5637) (lf 204075) (lf 9023580830489668) (lf 5637)) (node (lf 25443865) (lf 17337741752344) (lf 25443865) (lf 25443865)) (node (lf 5839625836689654788) (lf 17069318926408) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 30722597) (lf 28371355704) (lf 30722597) (lf 30722597))) (node (node (lf 4758337233298133510) (lf 202083) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14107828777) (lf 25813864476) (lf 14107828777) (lf 14107828777)) (node (lf 5984022775292528652) (lf 50396256) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33884326060) (lf 17610473234440) (lf 33884326060) (lf 33884326060))) (node (node (lf 27821153931) (lf 51167260) (lf 27821153931) (lf 27821153931)) (node (lf 16654588274322) (lf 14596199980060) (lf 16654588274322) (lf 16654588274322)) (node (lf 124627) (lf 16797519636492) (lf 124627) (lf 124627)) (node (lf 8883537143515348) (lf 8174064210298900) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 4974933053048890372) (lf 23391647760) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 10985778093510680) (lf 17068241514526) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 114397) (lf 15347303863334) (lf 114397) (lf 114397)) (node (lf 131713) (lf 7331290957248550) (lf 131713) (lf 131713)))) (node (node (node (lf 99979) (lf 201017) (lf 99979) (lf 99979)) (node (lf 24338846373) (lf 13216727978008) (lf 24338846373) (lf 24338846373)) (node (lf 20746823) (lf 50420832) (lf 20746823) (lf 20746823)) (node (lf 29150791) (lf 16795921606716) (lf 29150791) (lf 29150791))) (node (node (lf 5921439234722948) (lf 217465) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 20492642436106) (lf 28499290140) (lf 20492642436106) (lf 20492642436106)) (node (lf 7754883078391948) (lf 33855961184) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 16455422287022) (lf 9021511193108488) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 7259957204161670) (lf 26213924894) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15718443557) (lf 7470652983365662) (lf 15718443557) (lf 15718443557)) (node (lf 8600134121530564) (lf 15972886433806) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17345866297) (lf 8600949602963476) (lf 17345866297) (lf 17345866297))) (node (node (lf 14433815) (lf 10877037722640) (lf 14433815) (lf 14433815)) (node (lf 17205419926698) (lf 17063668138014) (lf 17205419926698) (lf 17205419926698)) (node (lf 25475669) (lf 17622160179238) (lf 25475669) (lf 25475669)) (node (lf 34560143552) (lf 25248690224) (lf 34560143552) (lf 34560143552)))) (node (node (node (lf 51712645) (lf 211273) (lf 51712645) (lf 51712645)) (node (lf 24607806119) (lf 7049264343574552) (lf 24607806119) (lf 24607806119)) (node (lf 5912387943877872708) (lf 17343125190708) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489412817325690920) (lf 16799551514734) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 53288587) (lf 221567) (lf 53288587) (lf 53288587)) (node (lf 45435533) (lf 13768073439260) (lf 45435533) (lf 45435533)) (node (lf 8389164117101710) (lf 29966233608) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65923827) (lf 6626088192068620) (lf 65923827) (lf 65923827))) (node (node (lf 10876099081) (lf 17343527843892) (lf 10876099081) (lf 10876099081)) (node (lf 12943601780884) (lf 12530340097054) (lf 12943601780884) (lf 12943601780884)) (node (lf 108231) (lf 15350788818964) (lf 108231) (lf 108231)) (node (lf 17144231350488) (lf 12254093272100) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 20574972553) (lf 12526297312272) (lf 20574972553) (lf 20574972553)) (node (lf 66419373) (lf 23397974056) (lf 66419373) (lf 66419373)) (node (lf 65119) (lf 16797527500842) (lf 65119) (lf 65119)) (node (lf 206093) (lf 17616110383154) (lf 206093) (lf 206093)))) (node (node (node (lf 52236935) (lf 218453) (lf 52236935) (lf 52236935)) (node (lf 7661178405) (lf 20434173976) (lf 7661178405) (lf 7661178405)) (node (lf 8177645701663880) (lf 14183106124872) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28087851) (lf 11288262494216) (lf 28087851) (lf 28087851))) (node (node (lf 23257750149) (lf 17068642594840) (lf 23257750149) (lf 23257750149)) (node (lf 16380782793870) (lf 27699223580) (lf 16380782793870) (lf 16380782793870)) (node (lf 13040390673) (lf 15346760174604) (lf 13040390673) (lf 13040390673)) (node (lf 6705727369733253172) (lf 9023573314296844) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 13380115) (lf 17345813477460) (lf 13380115) (lf 13380115)) (node (lf 16930540709030) (lf 8878852511131678) (lf 16930540709030) (lf 16930540709030)) (node (lf 25473561) (lf 14525085546532) (lf 25473561) (lf 25473561)) (node (lf 13378874296035420) (lf 8599302482993188) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 16005653) (lf 17061789089808) (lf 16005653) (lf 16005653)) (node (lf 50159263) (lf 8740315387177000) (lf 50159263) (lf 50159263)) (node (lf 118501) (lf 32807643184) (lf 118501) (lf 118501)) (node (lf 218399) (lf 17624163474488) (lf 218399) (lf 218399))))) (node (node (node (node (lf 34311) (lf 201009) (lf 9023582441102416) (lf 34311)) (node (lf 25442833) (lf 11978435214360) (lf 25442833) (lf 25442833)) (node (lf 28642218693) (lf 17070929539156) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 31193878584) (lf 61196997) (lf 61196997))) (node (node (lf 27015844487) (lf 211313) (lf 27015844487) (lf 27015844487)) (node (lf 31317118629) (lf 14591099686940) (lf 31317118629) (lf 31317118629)) (node (lf 28105348805) (lf 7262026287585352) (lf 28105348805) (lf 28105348805)) (node (lf 33882740908) (lf 15961199505416) (lf 33882740908) (lf 33882740908))) (node (node (lf 23529857679) (lf 13422887981086) (lf 23529857679) (lf 23529857679)) (node (lf 7664330261) (lf 28479367196) (lf 7664330261) (lf 7664330261)) (node (lf 15725791765) (lf 14521858541582) (lf 15725791765) (lf 15725791765)) (node (lf 8883330578753716) (lf 12939141603348) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 28635900563) (lf 14587878455312) (lf 28635900563) (lf 28635900563)) (node (lf 50166427) (lf 8880226900676638) (lf 50166427) (lf 50166427)) (node (lf 113307) (lf 28363485222) (lf 113307) (lf 113307)) (node (lf 33881721) (lf 9021515219640358) (lf 33881721) (lf 33881721)))) (node (node (node (lf 3412485) (lf 205117) (lf 3412485) (lf 3412485)) (node (lf 30783394469) (lf 23399051288) (lf 30783394469) (lf 30783394469)) (node (lf 60658375) (lf 27426078796) (lf 60658375) (lf 60658375)) (node (lf 61198023) (lf 15971289976900) (lf 61198023) (lf 61198023))) (node (node (lf 7048439728771718) (lf 211325) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 45438603) (lf 45153308) (lf 45438603) (lf 45438603)) (node (lf 6020121941324106766) (lf 15343537888264) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33873489) (lf 9776968768524) (lf 33873489) (lf 33873489))) (node (node (lf 74257) (lf 26216546344) (lf 74257) (lf 74257)) (node (lf 15719492117) (lf 23399054366) (lf 15719492117) (lf 15719492117)) (node (lf 8600133718083732) (lf 14522128550932) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777925770117435448) (lf 11429457447972) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 48050839) (lf 11564224630800) (lf 48050839) (lf 48050839)) (node (lf 17205417301146) (lf 17063669723166) (lf 17205417301146) (lf 17205417301146)) (node (lf 24422989) (lf 28364533802) (lf 24422989) (lf 24422989)) (node (lf 203659) (lf 34393321520) (lf 203659) (lf 203659)))) (node (node (node (lf 43330181) (lf 211277) (lf 43330181) (lf 43330181)) (node (lf 31052354215) (lf 13218607033368) (lf 31052354215) (lf 31052354215)) (node (lf 27030030985) (lf 8740316997789748) (lf 27030030985) (lf 27030030985)) (node (lf 33481411273) (lf 5005819820644360) (lf 33481411273) (lf 33481411273))) (node (node (lf 72205) (lf 26218143760) (lf 72205) (lf 72205)) (node (lf 23533014671) (lf 24192247836) (lf 23533014671) (lf 23533014671)) (node (lf 21274189) (lf 15352396292104) (lf 21274189) (lf 21274189)) (node (lf 8813030826419378) (lf 14312462639116) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10884489737) (lf 50380867) (lf 10884489737) (lf 10884489737)) (node (lf 8597930391455892) (lf 14179607551006) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 126687) (lf 16383594257428) (lf 126687) (lf 126687)) (node (lf 33356411) (lf 12941289091108) (lf 33356411) (lf 33356411))) (node (node (lf 29031214228) (lf 14182019800080) (lf 29031214228) (lf 29031214228)) (node (lf 34006723245) (lf 12392079583272) (lf 34006723245) (lf 34006723245)) (node (lf 25473617) (lf 55341104) (lf 25473617) (lf 25473617)) (node (lf 206095) (lf 9023578414570546) (lf 206095) (lf 206095)))) (node (node (node (lf 43855495) (lf 218455) (lf 43855495) (lf 43855495)) (node (lf 6587436553) (lf 12528165338140) (lf 6587436553) (lf 6587436553)) (node (lf 20223499) (lf 14183642995788) (lf 20223499) (lf 20223499)) (node (lf 120491) (lf 9018487536109576) (lf 120491) (lf 120491))) (node (node (lf 11839114384516) (lf 45123100) (lf 11839114384516) (lf 11839114384516)) (node (lf 10770135703634962) (lf 33873262620) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 28105874065) (lf 29967278092) (lf 28105874065) (lf 28105874065)) (node (lf 34021435093) (lf 12938336296974) (lf 34021435093) (lf 34021435093))) (node (node (lf 40708755) (lf 33337179256) (lf 40708755) (lf 40708755)) (node (lf 7664855593) (lf 7190140077239326) (lf 7664855593) (lf 7664855593)) (node (lf 56994457) (lf 14526159292452) (lf 56994457) (lf 56994457)) (node (lf 13378874294450236) (lf 9023576535522340) (lf 13378874294450236) (lf 13378874294450236))) (node (node (lf 81439) (lf 10878086297624) (lf 81439) (lf 81439)) (node (lf 34410429628) (lf 24473327670) (lf 34410429628) (lf 34410429628)) (node (lf 120551) (lf 14525089216562) (lf 120551) (lf 120551)) (node (lf 202021) (lf 9020693538703420) (lf 202021) (lf 202021))))) (node (node (node (node (lf 69253) (lf 199987) (lf 69253) (lf 69253)) (node (lf 22051) (lf 7469964983286808) (lf 22051) (lf 22051)) (node (lf 30791801541) (lf 33868020860) (lf 30791801541) (lf 30791801541)) (node (lf 117413) (lf 34415116344) (lf 117413) (lf 117413))) (node (node (lf 22720877189) (lf 202101) (lf 22720877189) (lf 22720877189)) (node (lf 31182900388) (lf 22581628956) (lf 31182900388) (lf 31182900388)) (node (lf 29717011141) (lf 17344184238152) (lf 29717011141) (lf 29717011141)) (node (lf 33349199) (lf 7331286930716680) (lf 33349199) (lf 33349199))) (node (node (lf 27824823947) (lf 13424767036446) (lf 27824823947) (lf 27824823947)) (node (lf 15719492147) (lf 33855422492) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214008076308) (lf 14522663851022) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33353271) (lf 9019451219403796) (lf 33353271) (lf 33353271))) (node (node (lf 28635900549) (lf 11978433117200) (lf 28635900549) (lf 28635900549)) (node (lf 50161323) (lf 8880501778585630) (lf 50161323) (lf 50161323)) (node (lf 108235) (lf 14526159816742) (lf 108235) (lf 108235)) (node (lf 17346916961) (lf 9019454172193834) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 9705989) (lf 209815) (lf 9705989) (lf 9705989)) (node (lf 15691170269828) (lf 14591654406168) (lf 15691170269828) (lf 15691170269828)) (node (lf 60657287) (lf 45677664) (lf 60657287) (lf 60657287)) (node (lf 64868007) (lf 16385220598864) (lf 64868007) (lf 64868007))) (node (node (lf 11278859) (lf 217469) (lf 11278859) (lf 11278859)) (node (lf 16103756617354) (lf 26889195548) (lf 16103756617354) (lf 16103756617354)) (node (lf 32132931215) (lf 14522125405192) (lf 32132931215) (lf 32132931215)) (node (lf 33870385) (lf 7328126371634188) (lf 33870385) (lf 33870385))) (node (node (lf 10876100109) (lf 26220256310) (lf 10876100109) (lf 10876100109)) (node (lf 32932981427) (lf 13767022252062) (lf 32932981427) (lf 32932981427)) (node (lf 42567) (lf 28358762516) (lf 42567) (lf 42567)) (node (lf 33485089513) (lf 8174203796737060) (lf 33485089513) (lf 33485089513))) (node (node (lf 48053911) (lf 13767018582032) (lf 48053911) (lf 48053911)) (node (lf 42445339188) (lf 14591658600488) (lf 42445339188) (lf 42445339188)) (node (lf 24418845) (lf 15350794586154) (lf 24418845) (lf 24418845)) (node (lf 198921) (lf 17617452562480) (lf 198921) (lf 198921)))) (node (node (node (lf 69127) (lf 218445) (lf 69127) (lf 69127)) (node (lf 31052353159) (lf 25809698840) (lf 31052353159) (lf 31052353159)) (node (lf 31329718981) (lf 17068247806006) (lf 31329718981) (lf 31329718981)) (node (lf 17073763371208) (lf 7327988395808776) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 4830534739116168196) (lf 13421544225816) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 32123999887) (lf 14180660309020) (lf 32123999887) (lf 32123999887)) (node (lf 25469519) (lf 16385201724424) (lf 25469519) (lf 25469519)) (node (lf 16808995413) (lf 17611010109452) (lf 16808995413) (lf 16808995413))) (node (node (lf 28089589385) (lf 14045667956808) (lf 28089589385) (lf 28089589385)) (node (lf 7664854567) (lf 17340703504414) (lf 7664854567) (lf 7664854567)) (node (lf 126615) (lf 14522132745252) (lf 126615) (lf 126615)) (node (lf 66451179) (lf 16789594468388) (lf 66451179) (lf 66451179))) (node (node (lf 8141339) (lf 17343115753488) (lf 8141339) (lf 8141339)) (node (lf 42697780254) (lf 8738253802859560) (lf 42697780254) (lf 42697780254)) (node (lf 58981) (lf 29980392496) (lf 58981) (lf 58981)) (node (lf 205077) (lf 17617452562488) (lf 205077) (lf 205077)))) (node (node (node (lf 5509485063) (lf 211297) (lf 5509485063) (lf 5509485063)) (node (lf 14103629321) (lf 21231582236) (lf 14103629321) (lf 14103629321)) (node (lf 54367883) (lf 27699232846) (lf 54367883) (lf 54367883)) (node (lf 61707947) (lf 8174200038640648) (lf 61707947) (lf 61707947))) (node (node (lf 14041895736452) (lf 26220194844) (lf 14041895736452) (lf 14041895736452)) (node (lf 48065203) (lf 14595394670620) (lf 48065203) (lf 48065203)) (node (lf 14390073069712) (lf 14526153000972) (lf 14390073069712) (lf 14390073069712)) (node (lf 34022484693) (lf 17611278544910) (lf 34022484693) (lf 34022484693))) (node (node (lf 76309) (lf 11840188854288) (lf 76309) (lf 76309)) (node (lf 16255315497) (lf 8738252460682270) (lf 16255315497) (lf 16255315497)) (node (lf 47691) (lf 15971281588260) (lf 47691) (lf 47691)) (node (lf 34560404157) (lf 14315952300070) (lf 34560404157) (lf 34560404157))) (node (node (lf 15281266963606) (lf 12389920552984) (lf 15281266963606) (lf 15281266963606)) (node (lf 67207868) (lf 12531149073460) (lf 67207868) (lf 67207868)) (node (lf 120515) (lf 15971285258290) (lf 120515) (lf 120515)) (node (lf 197927) (lf 8389848737566780) (lf 197927) (lf 197927))))) (node (node (node (node (lf 71303) (lf 210231) (lf 71303) (lf 71303)) (node (lf 10280715587439138) (lf 10878111464472) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 8036082504795268) (lf 25817603126) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118375) (lf 14527776202812) (lf 118375) (lf 118375))) (node (node (lf 22722978441) (lf 211321) (lf 22722978441) (lf 22722978441)) (node (lf 87595) (lf 50419740) (lf 87595) (lf 87595)) (node (lf 54893197) (lf 17344989544526) (lf 54893197) (lf 54893197)) (node (lf 32139496622) (lf 7331836686534664) (lf 32139496622) (lf 32139496622))) (node (node (lf 27829018247) (lf 13770109259806) (lf 27829018247) (lf 27829018247)) (node (lf 8202250789) (lf 11842340016158) (lf 8202250789) (lf 8202250789)) (node (lf 32941386437) (lf 28357193742) (lf 32941386437) (lf 32941386437)) (node (lf 64874167) (lf 8175713477752852) (lf 64874167) (lf 64874167))) (node (node (lf 7471476828873860) (lf 7469963909544976) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 65896107) (lf 14177451678750) (lf 65896107) (lf 65896107)) (node (lf 104091) (lf 15972892725286) (lf 104091) (lf 104091)) (node (lf 67500280) (lf 9021515756511274) (lf 67500280) (lf 67500280)))) (node (node (node (lf 18106885) (lf 202053) (lf 18106885) (lf 18106885)) (node (lf 10347921624810502) (lf 25815494680) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 14114132549) (lf 14044590282804) (lf 14114132549) (lf 14114132549)) (node (lf 31773257) (lf 16386432490600) (lf 31773257) (lf 31773257))) (node (node (lf 44898955) (lf 213375) (lf 44898955) (lf 44898955)) (node (lf 49633963) (lf 33868544028) (lf 49633963) (lf 49633963)) (node (lf 8389164252632262) (lf 28355616776) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 25305974612016) (lf 6624851241478156) (lf 25305974612016) (lf 25305974612016))) (node (node (lf 12853775) (lf 33337203832) (lf 12853775) (lf 12853775)) (node (lf 25414683285) (lf 17065557159966) (lf 25414683285) (lf 25414683285)) (node (lf 114393) (lf 29969379348) (lf 114393) (lf 114393)) (node (lf 34559349465) (lf 12941289087012) (lf 34559349465) (lf 34559349465))) (node (node (lf 6564361) (lf 23391682576) (lf 6564361) (lf 6564361)) (node (lf 50690733) (lf 12530342718504) (lf 50690733) (lf 50690733)) (node (lf 66435789) (lf 15972893773866) (lf 66435789) (lf 66435789)) (node (lf 198925) (lf 17624163474480) (lf 198925) (lf 198925)))) (node (node (node (lf 18632199) (lf 211285) (lf 18632199) (lf 18632199)) (node (lf 15829951401606) (lf 8881050729097240) (lf 15829951401606) (lf 15829951401606)) (node (lf 8177645701663940) (lf 14043226085430) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17073762832552) (lf 7328125834763272) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 9434638162336260) (lf 14044985595928) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 32128196239) (lf 17341768297500) (lf 32128196239) (lf 32128196239)) (node (lf 21273161) (lf 15343538936844) (lf 21273161) (lf 21273161)) (node (lf 16807930421) (lf 9020137340434444) (lf 16807930421) (lf 16807930421))) (node (node (lf 14313150027912) (lf 27431583820) (lf 14313150027912) (lf 14313150027912)) (node (lf 5588619561984085014) (lf 7049265148880926) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765077) (lf 29973569572) (lf 31765077) (lf 31765077)) (node (lf 129661) (lf 8597928093448228) (lf 129661) (lf 129661))) (node (node (lf 79507) (lf 7262018771392528) (lf 79507) (lf 79507)) (node (lf 25954184879) (lf 17068244135976) (lf 25954184879) (lf 25954184879)) (node (lf 52803) (lf 31197024304) (lf 52803) (lf 52803)) (node (lf 210207) (lf 16383181627448) (lf 210207) (lf 210207)))) (node (node (node (lf 4757210232804084740) (lf 218465) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 7661177353) (lf 23129509916) (lf 7661177353) (lf 7661177353)) (node (lf 10354461197) (lf 17345812691028) (lf 10354461197) (lf 10354461197)) (node (lf 66439853) (lf 12937530990600) (lf 66439853) (lf 66439853))) (node (node (lf 9505144613903882) (lf 26894700572) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 32662447763) (lf 14595931543580) (lf 32662447763) (lf 32662447763)) (node (lf 108115) (lf 15972885909516) (lf 108115) (lf 108115)) (node (lf 33484548789) (lf 9023573582732302) (lf 33484548789) (lf 33484548789))) (node (node (lf 11422413333) (lf 10464712994832) (lf 11422413333) (lf 11422413333)) (node (lf 16255314457) (lf 14044584515614) (lf 16255314457) (lf 16255314457)) (node (lf 63051) (lf 16795915315236) (lf 63051) (lf 63051)) (node (lf 6886012574028586078) (lf 14315952304166) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 8141337) (lf 14039194286104) (lf 8141337) (lf 8141337)) (node (lf 104131) (lf 17066903007286) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 17622163324978) (lf 30724709) (lf 30724709)) (node (lf 207143) (lf 9023992073611324) (lf 207143) (lf 207143)))))) (node (node (node (node (node (lf 9733) (lf 207147) (lf 9023993147353156) (lf 9733)) (node (lf 25443857) (lf 20434139160) (lf 25443857) (lf 25443857)) (node (lf 5840188786643076100) (lf 27425554508) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 29981968440) (lf 26511909) (lf 26511909))) (node (node (lf 4758337233298133508) (lf 209251) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14105727497) (lf 13766462820380) (lf 14105727497) (lf 14105727497)) (node (lf 11686719445829644) (lf 17350644529272) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 31466821804) (lf 7330599735944200) (lf 31466821804) (lf 31466821804))) (node (node (lf 21378702983) (lf 33337176092) (lf 21378702983) (lf 21378702983)) (node (lf 92725) (lf 27674057756) (lf 92725) (lf 92725)) (node (lf 108179) (lf 17620542750732) (lf 108179) (lf 108179)) (node (lf 8883537143515316) (lf 8596276678510612) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 4974933053049678340) (lf 25807566864) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 10985778092986392) (lf 17343119423518) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 113363) (lf 28363481126) (lf 113363) (lf 113363)) (node (lf 17347443321) (lf 8175715893671974) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 99987) (lf 205113) (lf 99987) (lf 99987)) (node (lf 23264053893) (lf 7470652178059288) (lf 23264053893) (lf 23264053893)) (node (lf 27038279) (lf 33873288316) (lf 27038279) (lf 27038279)) (node (lf 29150759) (lf 17620555333692) (lf 29150759) (lf 29150759))) (node (node (lf 7047339141565572) (lf 219513) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 45963947) (lf 45137948) (lf 45963947) (lf 45963947)) (node (lf 106063) (lf 17350627227768) (lf 106063) (lf 106063)) (node (lf 33873513) (lf 9023160460562440) (lf 33873513) (lf 33873513))) (node (node (lf 7259959083474570) (lf 17068644167710) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15718443541) (lf 11566103679006) (lf 15718443541) (lf 15718443541)) (node (lf 7755433910044820) (lf 16385203297294) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16271069753) (lf 9023162071175188) (lf 16271069753) (lf 16271069753))) (node (node (lf 40185491) (lf 11979775299600) (lf 40185491) (lf 40185491)) (node (lf 17205419926682) (lf 17338547093534) (lf 17205419926682) (lf 17205419926682)) (node (lf 25475661) (lf 28364529706) (lf 25475661) (lf 25475661)) (node (lf 199555) (lf 27938287664) (lf 199555) (lf 199555)))) (node (node (node (lf 39131781) (lf 213321) (lf 39131781) (lf 39131781)) (node (lf 23532490375) (lf 7471476811786264) (lf 23532490375) (lf 23532490375)) (node (lf 5912387943877872648) (lf 25817054260) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481412297) (lf 17624188387438) (lf 33481412297) (lf 33481412297))) (node (node (lf 44906123) (lf 13420736819216) (lf 44906123) (lf 44906123)) (node (lf 49633933) (lf 24184383516) (lf 49633933) (lf 49633933)) (node (lf 107089) (lf 14525078206472) (lf 107089) (lf 107089)) (node (lf 64349875) (lf 18805186572) (lf 64349875) (lf 64349875))) (node (node (lf 12853773) (lf 26220216374) (lf 12853773) (lf 12853773)) (node (lf 16792832795812) (lf 25815497758) (lf 16792832795812) (lf 16792832795812)) (node (lf 126675) (lf 14527765717012) (lf 126675) (lf 126675)) (node (lf 17625670865112) (lf 6626916047021092) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 29165431433) (lf 8738250581634064) (lf 29165431433) (lf 29165431433)) (node (lf 25953659565) (lf 23397989416) (lf 25953659565) (lf 25953659565)) (node (lf 48671) (lf 17620550615082) (lf 48671) (lf 48671)) (node (lf 208141) (lf 8597929972496434) (lf 208141) (lf 208141)))) (node (node (node (lf 39657095) (lf 210263) (lf 39657095) (lf 39657095)) (node (lf 5513169417) (lf 11566088993820) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701662856) (lf 14595422988360) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 122603) (lf 6625950216243208) (lf 122603) (lf 122603))) (node (node (lf 27552717445) (lf 26212367384) (lf 27552717445) (lf 27552717445)) (node (lf 12866065) (lf 28504533020) (lf 12866065) (lf 12866065)) (node (lf 21271057) (lf 14522663326732) (lf 21271057) (lf 21271057)) (node (lf 34022484723) (lf 9023985631160332) (lf 34022484723) (lf 34022484723))) (node (node (lf 13381139) (lf 33337176160) (lf 13381139) (lf 13381139)) (node (lf 16930540709014) (lf 12390745270302) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765065) (lf 15349719267364) (lf 31765065) (lf 31765065)) (node (lf 13378874296035388) (lf 9021514951204900) (lf 13378874296035388) (lf 13378874296035388))) (node (node (lf 16005645) (lf 17336668045328) (lf 16005645) (lf 16005645)) (node (lf 13219822918814) (lf 17065010315304) (lf 13219822918814) (lf 13219822918814)) (node (lf 120549) (lf 34415116336) (lf 120549) (lf 120549)) (node (lf 220447) (lf 17624968783928) (lf 220447) (lf 220447))))) (node (node (node (node (lf 34315) (lf 203057) (lf 9023994757965904) (lf 34315)) (node (lf 25440785) (lf 6344065068055576) (lf 25440785) (lf 25440785)) (node (lf 27567426181) (lf 33331146848) (lf 27567426181) (lf 27567426181)) (node (lf 61196965) (lf 31197024312) (lf 61196965) (lf 61196965))) (node (node (lf 22722974343) (lf 216433) (lf 22722974343) (lf 22722974343)) (node (lf 31317118601) (lf 22573764636) (lf 31317118601) (lf 31317118601)) (node (lf 54893259) (lf 14045642004552) (lf 54893259) (lf 54893259)) (node (lf 122479) (lf 16785836371976) (lf 122479) (lf 122479))) (node (node (lf 27824824975) (lf 26217626654) (lf 27824824975) (lf 27824824975)) (node (lf 15718443571) (lf 17345794844700) (lf 15718443571) (lf 15718443571)) (node (lf 6128983214411523140) (lf 15346492262414) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8883537139837108) (lf 12251945788436) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 24333593221) (lf 19352533008) (lf 24333593221) (lf 24333593221)) (node (lf 49637035) (lf 13765134815262) (lf 49637035) (lf 49637035)) (node (lf 114379) (lf 29974097958) (lf 114379) (lf 114379)) (node (lf 17347441249) (lf 9023576803957798) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 9703941) (lf 207165) (lf 9703941) (lf 9703941)) (node (lf 24338844293) (lf 12392631134232) (lf 24338844293) (lf 24338844293)) (node (lf 52792967) (lf 28499820628) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 16797534316612) (lf 61197991) (lf 61197991))) (node (node (lf 7048439728771716) (lf 212349) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 61692587) (lf 24204830748) (lf 61692587) (lf 61692587)) (node (lf 6020685853485732878) (lf 14519709476872) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33873457) (lf 9776970865676) (lf 33873457) (lf 33873457))) (node (node (lf 2285640201) (lf 51216556) (lf 2285640201) (lf 2285640201)) (node (lf 15717386773) (lf 12392632707102) (lf 15717386773) (lf 15717386773)) (node (lf 45651) (lf 15346762271764) (lf 45651) (lf 45651)) (node (lf 6777925770117427256) (lf 11429459545124) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 41758355) (lf 11564232495120) (lf 41758355) (lf 41758355)) (node (lf 96829) (lf 17338547632158) (lf 96829) (lf 96829)) (node (lf 32815701) (lf 14525087119402) (lf 32815701) (lf 32815701)) (node (lf 205711) (lf 14318905096240) (lf 205711) (lf 205711)))) (node (node (node (lf 51718789) (lf 212301) (lf 51718789) (lf 51718789)) (node (lf 24607805063) (lf 7471614250740760) (lf 24607805063) (lf 24607805063)) (node (lf 31325523593) (lf 17066620928052) (lf 31325523593) (lf 31325523593)) (node (lf 33481411241) (lf 9638992943112) (lf 33481411241) (lf 33481411241))) (node (node (lf 3896777221) (lf 26222862352) (lf 3896777221) (lf 3896777221)) (node (lf 32123999911) (lf 25817541660) (lf 32123999911) (lf 32123999911)) (node (lf 13040393801) (lf 15971274248200) (lf 13040393801) (lf 13040393801)) (node (lf 125557) (lf 17611010105356) (lf 125557) (lf 125557))) (node (node (lf 21258769) (lf 51216480) (lf 21258769) (lf 21258769)) (node (lf 16792832788628) (lf 14591924414494) (lf 16792832788628) (lf 16792832788628)) (node (lf 114327) (lf 16795911120916) (lf 114327) (lf 114327)) (node (lf 33355379) (lf 13078728568868) (lf 33355379) (lf 33355379))) (node (node (lf 14863981684872) (lf 14594336663568) (lf 14863981684872) (lf 14863981684872)) (node (lf 17343127578796) (lf 8738116363905064) (lf 17343127578796) (lf 17343127578796)) (node (lf 6345578553394901072) (lf 58486832) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 198933) (lf 9023990731434034) (lf 198933) (lf 198933)))) (node (node (node (lf 52252295) (lf 212315) (lf 52252295) (lf 52252295)) (node (lf 14105727527) (lf 25811237916) (lf 14105727527) (lf 14105727527)) (node (lf 54368971) (lf 27430797388) (lf 54368971) (lf 54368971)) (node (lf 65920747) (lf 11425699351560) (lf 65920747) (lf 65920747))) (node (node (lf 14038137640068) (lf 51206172) (lf 14038137640068) (lf 14038137640068)) (node (lf 10774259140945442) (lf 50396188) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 28105872017) (lf 28356669452) (lf 28105872017) (lf 28105872017)) (node (lf 34021435061) (lf 13075775774734) (lf 34021435061) (lf 34021435061))) (node (node (lf 47000211) (lf 33874050172) (lf 47000211) (lf 47000211)) (node (lf 7664855577) (lf 7260508821941278) (lf 7664855577) (lf 7664855577)) (node (lf 65385161) (lf 15350793013284) (lf 65385161) (lf 65385161)) (node (lf 67500795) (lf 9023988852385828) (lf 67500795) (lf 67500795))) (node (node (lf 16530959) (lf 11565283686424) (lf 16530959) (lf 16530959)) (node (lf 34410429628) (lf 50420908) (lf 34410429628) (lf 34410429628)) (node (lf 124647) (lf 14526162962482) (lf 124647) (lf 124647)) (node (lf 204069) (lf 8177093236006972) (lf 204069) (lf 204069))))) (node (node (node (node (lf 71301) (lf 202035) (lf 71301) (lf 71301)) (node (lf 26147) (lf 10878103600152) (lf 26147) (lf 26147)) (node (lf 28642216581) (lf 12531149597748) (lf 28642216581) (lf 28642216581)) (node (lf 64342725) (lf 34418262072) (lf 64342725) (lf 64342725))) (node (node (lf 27015844485) (lf 205173) (lf 27015844485) (lf 27015844485)) (node (lf 15965644998792) (lf 45701148) (lf 15965644998792) (lf 15965644998792)) (node (lf 54893253) (lf 26876624968) (lf 54893253) (lf 54893253)) (node (lf 32139746991) (lf 8175711867140104) (lf 32139746991) (lf 32139746991))) (node (node (lf 27829018251) (lf 25811240478) (lf 27829018251) (lf 27829018251)) (node (lf 7126927893) (lf 33079324) (lf 7126927893) (lf 7126927893)) (node (lf 32940337861) (lf 15347297571854) (lf 32940337861) (lf 32940337861)) (node (lf 65400563) (lf 12939141607444) (lf 65400563) (lf 65400563))) (node (node (lf 12389946041476) (lf 6344063994313744) (lf 12389946041476) (lf 12389946041476)) (node (lf 50161307) (lf 14040012724254) (lf 50161307) (lf 50161307)) (node (lf 128723) (lf 14527770435622) (lf 128723) (lf 128723)) (node (lf 33880673) (lf 17615036641322) (lf 33880673) (lf 33880673)))) (node (node (node (lf 18094597) (lf 222127) (lf 18094597) (lf 18094597)) (node (lf 15692244011652) (lf 23125344280) (lf 15692244011652) (lf 15692244011652)) (node (lf 8106588688450694) (lf 33868545148) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60657319) (lf 16795926849616) (lf 60657319) (lf 60657319))) (node (node (lf 11279883) (lf 219517) (lf 11279883) (lf 11279883)) (node (lf 25412589221) (lf 28499814428) (lf 25412589221) (lf 25412589221)) (node (lf 32132404935) (lf 15346759126024) (lf 32132404935) (lf 32132404935)) (node (lf 27566641) (lf 5780426305054732) (lf 27566641) (lf 27566641))) (node (node (lf 4464137) (lf 51216558) (lf 4464137) (lf 4464137)) (node (lf 24340417173) (lf 14041900161054) (lf 24340417173) (lf 24340417173)) (node (lf 60999) (lf 29969375252) (lf 60999) (lf 60999)) (node (lf 34559356649) (lf 9018628733160484) (lf 34559356649) (lf 34559356649))) (node (node (lf 48049799) (lf 14179335445520) (lf 48049799) (lf 48049799)) (node (lf 42445339164) (lf 23129538600) (lf 42445339164) (lf 42445339164)) (node (lf 32815645) (lf 14527771484202) (lf 32815645) (lf 32815645)) (node (lf 200969) (lf 15970863194160) (lf 200969) (lf 200969)))) (node (node (node (lf 3936775) (lf 210255) (lf 3936775) (lf 3936775)) (node (lf 12530342776454) (lf 17068239941656) (lf 12530342776454) (lf 12530342776454)) (node (lf 29178038921) (lf 17343125714998) (lf 29178038921) (lf 29178038921)) (node (lf 17073763371176) (lf 9776431897608) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 9434636550935556) (lf 26218147864) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 25681546895) (lf 14592978742300) (lf 25681546895) (lf 25681546895)) (node (lf 13040393745) (lf 16797518587912) (lf 13040393745) (lf 13040393745)) (node (lf 16808995381) (lf 6909074999375884) (lf 16808995381) (lf 16808995381))) (node (node (lf 28089588361) (lf 14183106911304) (lf 28089588361) (lf 28089588361)) (node (lf 8470687271) (lf 23395367966) (lf 8470687271) (lf 8470687271)) (node (lf 8670640303869078) (lf 15346766466084) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 129787) (lf 17614231334948) (lf 129787) (lf 129787))) (node (node (lf 41760403) (lf 25807617040) (lf 41760403) (lf 41760403)) (node (lf 50691767) (lf 14182026091560) (lf 50691767) (lf 50691767)) (node (lf 51747) (lf 28371355696) (lf 51747) (lf 51747)) (node (lf 208149) (lf 16793084132408) (lf 208149) (lf 208149)))) (node (node (node (lf 9808646661) (lf 213345) (lf 9808646661) (lf 9808646661)) (node (lf 7663276581) (lf 17063668104220) (lf 7663276581) (lf 7663276581)) (node (lf 61707915) (lf 17070129475662) (lf 61707915) (lf 61707915)) (node (lf 66442925) (lf 9018624975064072) (lf 66442925) (lf 66442925))) (node (node (lf 14041896524420) (lf 50349596) (lf 14041896524420) (lf 14041896524420)) (node (lf 32662973107) (lf 26868748316) (lf 32662973107) (lf 32662973107)) (node (lf 28105611408) (lf 15350786721804) (lf 28105611408) (lf 28105611408)) (node (lf 34022484661) (lf 7331287736023054) (lf 34022484661) (lf 34022484661))) (node (node (lf 11415071251) (lf 11977627807760) (lf 11415071251) (lf 11415071251)) (node (lf 16255315481) (lf 8878989950086174) (lf 16255315481) (lf 16255315481)) (node (lf 63069) (lf 15972892200996) (lf 63069) (lf 63069)) (node (lf 67500733) (lf 15965226033190) (lf 67500733) (lf 67500733))) (node (node (lf 15281266963598) (lf 12527360030744) (lf 15281266963598) (lf 15281266963598)) (node (lf 35395) (lf 25817077812) (lf 35395) (lf 35395)) (node (lf 124611) (lf 16383602121778) (lf 124611) (lf 124611)) (node (lf 200999) (lf 8600954971672636) (lf 200999) (lf 200999))))) (node (node (node (node (lf 75399) (lf 214327) (lf 75399) (lf 75399)) (node (lf 10280713976038404) (lf 11842338443288) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8036632260609156) (lf 24473288758) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29151847) (lf 15971287879740) (lf 29151847) (lf 29151847))) (node (node (lf 27017945737) (lf 213369) (lf 27017945737) (lf 27017945737)) (node (lf 40008172554) (lf 26888671260) (lf 40008172554) (lf 40008172554)) (node (lf 58038981) (lf 27681931342) (lf 58038981) (lf 58038981)) (node (lf 16455422287022) (lf 8177086256685064) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 27829026447) (lf 14044987168798) (lf 27829026447) (lf 27829026447)) (node (lf 8202250773) (lf 11979778969630) (lf 8202250773) (lf 8202250773)) (node (lf 29718055573) (lf 14525079779342) (lf 29718055573) (lf 29718055573)) (node (lf 64868023) (lf 8597925945964564) (lf 64868023) (lf 64868023))) (node (node (lf 14592727393412) (lf 10877029858320) (lf 14592727393412) (lf 14592727393412)) (node (lf 47011483) (lf 14589760677918) (lf 47011483) (lf 47011483)) (node (lf 128667) (lf 16385209588774) (lf 128667) (lf 128667)) (node (lf 34560143552) (lf 9023577340828714) (lf 34560143552) (lf 34560143552)))) (node (node (node (lf 37032581) (lf 204101) (lf 37032581) (lf 37032581)) (node (lf 10351222039006754) (lf 14591922841624) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 10890807817) (lf 14594346100788) (lf 10890807817) (lf 10890807817)) (node (lf 31773225) (lf 16798746208360) (lf 31773225) (lf 31773225))) (node (node (lf 53287563) (lf 215423) (lf 53287563) (lf 53287563)) (node (lf 45438605) (lf 45677596) (lf 45438605) (lf 45438605)) (node (lf 7825252091006094) (lf 29966229512) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 124531) (lf 9017388561344524) (lf 124531) (lf 124531))) (node (node (lf 10884489743) (lf 51207294) (lf 10884489743) (lf 10884489743)) (node (lf 32932981413) (lf 17340435068958) (lf 32932981413) (lf 32932981413)) (node (lf 111303) (lf 14525081352212) (lf 111303) (lf 111303)) (node (lf 9024343486091480) (lf 14315683864612) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 14955029) (lf 13218336499728) (lf 14955029) (lf 14955029)) (node (lf 66421437) (lf 25815502888) (lf 66421437) (lf 66421437)) (node (lf 33880910028) (lf 16383600024618) (lf 33880910028) (lf 33880910028)) (node (lf 199949) (lf 17624968783920) (lf 199949) (lf 199949)))) (node (node (node (lf 37556871) (lf 212309) (lf 37556871) (lf 37556871)) (node (lf 15829952974470) (lf 14588963235864) (lf 15829952974470) (lf 15829952974470)) (node (lf 7614145052117128) (lf 17066889363510) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120427) (lf 7328538151626760) (lf 120427) (lf 120427))) (node (node (lf 23257750155) (lf 14182424550424) (lf 23257750155) (lf 23257750155)) (node (lf 13080233331854) (lf 24460684316) (lf 13080233331854) (lf 13080233331854)) (node (lf 25469517) (lf 14519710525452) (lf 25469517) (lf 25469517)) (node (lf 6705727369736931380) (lf 9021511729979404) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 27955371148) (lf 27700019278) (lf 27955371148) (lf 27955371148)) (node (lf 25683650215) (lf 7471477617092638) (lf 25683650215) (lf 25683650215)) (node (lf 23374361) (lf 14523743364132) (lf 23374361) (lf 23374361)) (node (lf 16809519677) (lf 9020140561659940) (lf 16809519677) (lf 16809519677))) (node (node (lf 79499) (lf 14038125811728) (lf 79499) (lf 79499)) (node (lf 25954180767) (lf 17343122044968) (lf 25954180767) (lf 25954180767)) (node (lf 58987) (lf 31999188016) (lf 58987) (lf 58987)) (node (lf 213279) (lf 17620136927288) (lf 213279) (lf 213279)))) (node (node (node (lf 4758336132710927364) (lf 220075) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14107824677) (lf 23397945372) (lf 14107824677) (lf 14107824677)) (node (lf 10891856397) (lf 28504554580) (lf 10891856397) (lf 10891856397)) (node (lf 60136109) (lf 13074970468360) (lf 60136109) (lf 60136109))) (node (node (lf 9505144613903878) (lf 27431573532) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 48064147) (lf 17069842143260) (lf 48064147) (lf 48064147)) (node (lf 43603) (lf 16383592160268) (lf 43603) (lf 43603)) (node (lf 34021427925) (lf 6274108103346196) (lf 34021427925) (lf 34021427925))) (node (node (lf 11422415381) (lf 10877012555792) (lf 11422415381) (lf 11422415381)) (node (lf 16255308313) (lf 14182023470110) (lf 16255308313) (lf 16255308313)) (node (lf 38427) (lf 17620549042212) (lf 38427) (lf 38427)) (node (lf 6886012574028577854) (lf 15965226037286) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 8141329) (lf 14588952197144) (lf 8141329) (lf 8141329)) (node (lf 100933) (lf 50419808) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 28369254456) (lf 27576901) (lf 27576901)) (node (lf 197931) (lf 9021518440865854) (lf 197931) (lf 197931)))))) (node (node (node (node (node (lf 5639) (lf 208171) (lf 8600957656027216) (lf 5639)) (node (lf 7614993) (lf 5921852599843864) (lf 7614993) (lf 7614993)) (node (lf 5840189336398889988) (lf 27693989966) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 119525) (lf 28374507576) (lf 119525) (lf 119525))) (node (node (lf 20573393543) (lf 199017) (lf 20573393543) (lf 20573393543)) (node (lf 14107824649) (lf 14041341775900) (lf 14107824649) (lf 14107824649)) (node (lf 11687544482993164) (lf 33336392824) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 33884313772) (lf 12937530994696) (lf 33884313772) (lf 33884313772))) (node (node (lf 23526186631) (lf 33874049052) (lf 23526186631) (lf 23526186631)) (node (lf 8202250803) (lf 17070110579740) (lf 8202250803) (lf 8202250803)) (node (lf 109141) (lf 17622153363468) (lf 109141) (lf 109141)) (node (lf 8883537143507124) (lf 9018489146722324) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 24333593235) (lf 13763241588752) (lf 24333593235) (lf 24333593235)) (node (lf 50166451) (lf 25811287070) (lf 50166451) (lf 50166451)) (node (lf 113355) (lf 29974093862) (lf 113355) (lf 113355)) (node (lf 33881725) (lf 9020140830095398) (lf 33881725) (lf 33881725)))) (node (node (node (lf 13351210519684) (lf 198973) (lf 13351210519684) (lf 13351210519684)) (node (lf 30781297317) (lf 11565298372632) (lf 30781297317) (lf 30781297317)) (node (lf 19172871) (lf 50420862) (lf 19172871) (lf 19172871)) (node (lf 62771943) (lf 17622165946428) (lf 62771943) (lf 62771943))) (node (node (lf 7048438653193348) (lf 199555) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 23533541003) (lf 33331146780) (lf 23533541003) (lf 23533541003)) (node (lf 14919441935) (lf 28355640840) (lf 14919441935) (lf 14919441935)) (node (lf 29151825) (lf 9023572777425928) (lf 29151825) (lf 29151825))) (node (node (lf 7259959083474566) (lf 17343522076702) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8201194005) (lf 8737290388000798) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530516) (lf 17622153887758) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17345860153) (lf 9023574388038676) (lf 17345860153) (lf 17345860153))) (node (node (lf 41759383) (lf 13216725880848) (lf 41759383) (lf 41759383)) (node (lf 17205419922586) (lf 21239480350) (lf 17205419922586) (lf 17205419922586)) (node (lf 32817757) (lf 29975142442) (lf 32817757) (lf 32817757)) (node (lf 201607) (lf 31165804592) (lf 201607) (lf 201607)))) (node (node (node (lf 43326085) (lf 214345) (lf 43326085) (lf 43326085)) (node (lf 31050257063) (lf 12389932099608) (lf 31050257063) (lf 31050257063)) (node (lf 5912387943877871624) (lf 13768079740980) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33481412265) (lf 17624990548084) (lf 33481412265) (lf 33481412265))) (node (node (lf 53302923) (lf 26210220048) (lf 53302923) (lf 53302923)) (node (lf 12942525941900) (lf 17066620905500) (lf 12942525941900) (lf 12942525941900)) (node (lf 10892384841) (lf 15349711927304) (lf 10892384841) (lf 10892384841)) (node (lf 64874163) (lf 12938067861516) (lf 64874163) (lf 64874163))) (node (node (lf 10884489741) (lf 27700068430) (lf 10884489741) (lf 10884489741)) (node (lf 16792832795796) (lf 13767290687518) (lf 16792832795796) (lf 16792832795796)) (node (lf 108183) (lf 15971277393940) (lf 108183) (lf 108183)) (node (lf 17625670340824) (lf 8597240898675748) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 20574709896) (lf 13769702936592) (lf 20574709896) (lf 20574709896)) (node (lf 34007775925) (lf 13218342791208) (lf 34007775925) (lf 34007775925)) (node (lf 114383) (lf 17622161227818) (lf 114383) (lf 114383)) (node (lf 197903) (lf 9020142440708146) (lf 197903) (lf 197903)))) (node (node (node (lf 43851399) (lf 213335) (lf 43851399) (lf 43851399)) (node (lf 14103629349) (lf 23126883356) (lf 14103629349) (lf 14103629349)) (node (lf 104011) (lf 26893926472) (lf 104011) (lf 104011)) (node (lf 128747) (lf 7329637663262728) (lf 128747) (lf 128747))) (node (node (lf 27560059533) (lf 26213891100) (lf 27560059533) (lf 27560059533)) (node (lf 40815054864) (lf 50380828) (lf 40815054864) (lf 40815054864)) (node (lf 25469457) (lf 15347297047564) (lf 25469457) (lf 25469457)) (node (lf 33484564181) (lf 8174475721856014) (lf 33484564181) (lf 33484564181))) (node (node (lf 13383187) (lf 33874049120) (lf 13383187) (lf 13383187)) (node (lf 16929599868054) (lf 13218608606238) (lf 16929599868054) (lf 16929599868054)) (node (lf 56994505) (lf 14525353983012) (lf 56994505) (lf 56994505)) (node (lf 6849983639570135100) (lf 8600951750447140) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 8194894349) (lf 19360432144) (lf 8194894349) (lf 8194894349)) (node (lf 34544647869) (lf 22581657640) (lf 34544647869) (lf 34544647869)) (node (lf 124645) (lf 34418262064) (lf 124645) (lf 124645)) (node (lf 198949) (lf 7331843665856572) (lf 198949) (lf 198949))))) (node (node (node (node (lf 34323) (lf 207153) (lf 9023585662327912) (lf 34323)) (node (lf 18979) (lf 6414433812757528) (lf 18979) (lf 18979)) (node (lf 30791799493) (lf 33868019808) (lf 30791799493) (lf 30791799493)) (node (lf 125669) (lf 31999188024) (lf 125669) (lf 125669))) (node (node (lf 27017941639) (lf 218023) (lf 27017941639) (lf 27017941639)) (node (lf 31317117577) (lf 17065010286620) (lf 31317117577) (lf 31317117577)) (node (lf 53843653) (lf 14183080959048) (lf 53843653) (lf 53843653)) (node (lf 33349227) (lf 17610473238536) (lf 33349227) (lf 33349227))) (node (node (lf 27829019279) (lf 26218150942) (lf 27829019279) (lf 27829019279)) (node (lf 8201201189) (lf 28487231516) (lf 8201201189) (lf 8201201189)) (node (lf 6128138514200037396) (lf 14522126978062) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33354359) (lf 6626913899537428) (lf 33354359) (lf 33354359))) (node (node (lf 28628560517) (lf 5921851526102032) (lf 28628560517) (lf 28628560517)) (node (lf 49637019) (lf 14040004859934) (lf 49637019) (lf 49637019)) (node (lf 128735) (lf 14525086070822) (lf 128735) (lf 128735)) (node (lf 33881697) (lf 9023989120821286) (lf 33881697) (lf 33881697)))) (node (node (node (lf 18092549) (lf 208189) (lf 18092549) (lf 18092549)) (node (lf 30783396517) (lf 12530070088728) (lf 30783396517) (lf 30783396517)) (node (lf 60661447) (lf 33331671136) (lf 60661447) (lf 60661447)) (node (lf 64872167) (lf 17622168043588) (lf 64872167) (lf 64872167))) (node (node (lf 71179) (lf 213919) (lf 71179) (lf 71179)) (node (lf 45962891) (lf 24473267228) (lf 45962891) (lf 45962891)) (node (lf 6020685853485730830) (lf 15344343197704) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29139505) (lf 6624438924614668) (lf 29139505) (lf 29139505))) (node (node (lf 4464141) (lf 51206240) (lf 4464141) (lf 4464141)) (node (lf 25414690469) (lf 12530071661598) (lf 25414690469) (lf 25414690469)) (node (lf 45639) (lf 14522665423892) (lf 45639) (lf 45639)) (node (lf 6777925770114281528) (lf 6626091413294116) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 48049811) (lf 23399047184) (lf 48049811) (lf 48049811)) (node (lf 16793233949) (lf 23399059496) (lf 16793233949) (lf 16793233949)) (node (lf 24422941) (lf 14525355555882) (lf 24422941) (lf 24422941)) (node (lf 206083) (lf 15968178829360) (lf 206083) (lf 206083)))) (node (node (node (lf 51726981) (lf 215373) (lf 51726981) (lf 51726981)) (node (lf 31052357287) (lf 12527371054104) (lf 31052357287) (lf 31052357287)) (node (lf 31327621829) (lf 24192270388) (lf 31327621829) (lf 31327621829)) (node (lf 31332864681) (lf 6624300948789256) (lf 31332864681) (lf 31332864681))) (node (node (lf 10342375949) (lf 26210254864) (lf 10342375949) (lf 10342375949)) (node (lf 25681548943) (lf 13768341875740) (lf 25681548943) (lf 25681548943)) (node (lf 21274185) (lf 15972884860936) (lf 21274185) (lf 21274185)) (node (lf 16808995443) (lf 14312462643212) (lf 16808995443) (lf 16808995443))) (node (node (lf 19499129481) (lf 33337213048) (lf 19499129481) (lf 19499129481)) (node (lf 93751) (lf 23395352606) (lf 93751) (lf 93751)) (node (lf 126663) (lf 17620544847892) (lf 126663) (lf 126663)) (node (lf 33355371) (lf 14315683868708) (lf 33355371) (lf 33355371))) (node (node (lf 29031214216) (lf 25807601680) (lf 29031214216) (lf 29031214216)) (node (lf 97855) (lf 13218611227688) (lf 97855) (lf 97855)) (node (lf 52837) (lf 28369254448) (lf 52837) (lf 52837)) (node (lf 199957) (lf 15968178829368) (lf 199957) (lf 199957)))) (node (node (node (lf 6977933276680327) (lf 215387) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7661178377) (lf 13765120637980) (lf 7661178377) (lf 7661178377)) (node (lf 61709003) (lf 27430812748) (lf 61709003) (lf 61709003)) (node (lf 62772939) (lf 6626087655197704) (lf 62772939) (lf 62772939))) (node (node (lf 7189451020506244) (lf 51207196) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 5516420680164066322) (lf 14045636759580) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105347729) (lf 14525079255052) (lf 28105347729) (lf 28105347729)) (node (lf 32947153589) (lf 14312731074574) (lf 32947153589) (lf 32947153589))) (node (node (lf 47001235) (lf 10464695169040) (lf 47001235) (lf 47001235)) (node (lf 16255315509) (lf 7471615056047134) (lf 16255315509) (lf 16255315509)) (node (lf 56988313) (lf 14527769911332) (lf 56988313) (lf 56988313)) (node (lf 66451189) (lf 22294847526) (lf 66451189) (lf 66451189))) (node (node (lf 5155429569463331854) (lf 23125309464) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34410429628) (lf 45701216) (lf 34410429628) (lf 34410429628)) (node (lf 118467) (lf 15350796683314) (lf 118467) (lf 118467)) (node (lf 207141) (lf 8388199470112828) (lf 207141) (lf 207141))))) (node (node (node (node (lf 75397) (lf 205107) (lf 75397) (lf 75397)) (node (lf 84517) (lf 8736602387921944) (lf 84517) (lf 84517)) (node (lf 8036632798268098) (lf 25817078836) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342693) (lf 14525360274492) (lf 64342693) (lf 64342693))) (node (node (lf 22722974341) (lf 209269) (lf 22722974341) (lf 22722974341)) (node (lf 31182900360) (lf 24204306460) (lf 31182900360) (lf 31182900360)) (node (lf 28105345677) (lf 14183617829964) (lf 28105345677) (lf 28105345677)) (node (lf 32138698415) (lf 9020136803563528) (lf 32138698415) (lf 32138698415))) (node (node (lf 23529856647) (lf 25811256862) (lf 23529856647) (lf 23529856647)) (node (lf 15717393957) (lf 17350626701340) (lf 15717393957) (lf 15717393957)) (node (lf 29181184661) (lf 29967802382) (lf 29181184661) (lf 29181184661)) (node (lf 65400551) (lf 16787446984724) (lf 65400551) (lf 65400551))) (node (node (lf 14588969297028) (lf 6414432739015696) (lf 14588969297028) (lf 14588969297028)) (node (lf 65896115) (lf 8739901728136222) (lf 65896115) (lf 65896115)) (node (lf 108187) (lf 15352404156454) (lf 108187) (lf 108187)) (node (lf 33878625) (lf 8597928898754602) (lf 33878625) (lf 33878625)))) (node (node (node (lf 9710085) (lf 198981) (lf 9710085) (lf 9710085)) (node (lf 15692245060228) (lf 17065555587096) (lf 15692245060228) (lf 15692245060228)) (node (lf 102985) (lf 13218614373428) (lf 102985) (lf 102985)) (node (lf 8671741968485542) (lf 17622171189328) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 37558923) (lf 210303) (lf 37558923) (lf 37558923)) (node (lf 23264578189) (lf 45662236) (lf 23264578189) (lf 23264578189)) (node (lf 27836386959) (lf 14522662278152) (lf 27836386959) (lf 27836386959)) (node (lf 33858097) (lf 5850795049756684) (lf 33858097) (lf 33858097))) (node (node (lf 6581132809) (lf 27431623756) (lf 6581132809) (lf 6581132809)) (node (lf 32930883237) (lf 14591655979038) (lf 32930883237) (lf 32930883237)) (node (lf 6165082517612825622) (lf 14523739169812) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34559355625) (lf 9018903611069476) (lf 34559355625) (lf 34559355625))) (node (node (lf 6414433838244998) (lf 23123247120) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 21732013664284) (lf 17065559781416) (lf 21732013664284) (lf 21732013664284)) (node (lf 58043085) (lf 15352405205034) (lf 58043085) (lf 58043085)) (node (lf 201993) (lf 17620136927280) (lf 201993) (lf 201993)))) (node (node (node (lf 10228231) (lf 215375) (lf 10228231) (lf 10228231)) (node (lf 15829952975015) (lf 14588955371544) (lf 15829952975015) (lf 15829952975015)) (node (lf 31325522569) (lf 25817578550) (lf 31325522569) (lf 31325522569)) (node (lf 16042568028328) (lf 6624438387743752) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9434638162336266) (lf 13424497027096) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 32128196263) (lf 24452819996) (lf 32128196263) (lf 32128196263)) (node (lf 21274129) (lf 17620541702152) (lf 21274129) (lf 21274129)) (node (lf 16271067701) (lf 7331287467587596) (lf 16271067701) (lf 16271067701))) (node (node (lf 19498866824) (lf 26894712904) (lf 19498866824) (lf 19498866824)) (node (lf 8470160935) (lf 6415946446563358) (lf 8470160935) (lf 8470160935)) (node (lf 25473621) (lf 14522669618212) (lf 25473621) (lf 25473621)) (node (lf 128755) (lf 7331290688813092) (lf 128755) (lf 128755))) (node (node (lf 41760395) (lf 7191375148781584) (lf 41760395) (lf 41760395)) (node (lf 50691759) (lf 14594342955048) (lf 50691759) (lf 50691759)) (node (lf 54887) (lf 29981968432) (lf 54887) (lf 54887)) (node (lf 211229) (lf 17618526308408) (lf 211229) (lf 211229)))) (node (node (node (lf 9808650761) (lf 215393) (lf 9808650761) (lf 9808650761)) (node (lf 6587435529) (lf 17338547059740) (lf 6587435529) (lf 6587435529)) (node (lf 8247326714725514) (lf 28504539220) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61708973) (lf 7330049980126216) (lf 61708973) (lf 61708973))) (node (node (lf 73231) (lf 50365980) (lf 73231) (lf 73231)) (node (lf 47539859) (lf 17344184225820) (lf 47539859) (lf 47539859)) (node (lf 28105609360) (lf 15352397340684) (lf 28105609360) (lf 28105609360)) (node (lf 33484557013) (lf 9020137608869902) (lf 33484557013) (lf 33484557013))) (node (node (lf 7121154581) (lf 13214578389008) (lf 7121154581) (lf 7121154581)) (node (lf 7664325145) (lf 12528184224798) (lf 7664325145) (lf 7664325145)) (node (lf 63059) (lf 16383598451748) (lf 63059) (lf 63059)) (node (lf 66448061) (lf 17614499766310) (lf 66448061) (lf 66448061))) (node (node (lf 15281266961550) (lf 25809664024) (lf 15281266961550) (lf 15281266961550)) (node (lf 101059) (lf 24204329012) (lf 101059) (lf 101059)) (node (lf 16661580728514) (lf 16795918985266) (lf 16661580728514) (lf 16661580728514)) (node (lf 202023) (lf 9023167439884348) (lf 202023) (lf 202023))))) (node (node (node (node (lf 99975) (lf 219447) (lf 99975) (lf 99975)) (node (lf 5263726380768838660) (lf 11979777396760) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8036632797480068) (lf 27699272782) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577895) (lf 15972898492476) (lf 27577895) (lf 27577895))) (node (node (lf 27022140041) (lf 214393) (lf 27022140041) (lf 27022140041)) (node (lf 40024692258) (lf 27425544220) (lf 40024692258) (lf 40024692258)) (node (lf 53840525) (lf 17350626701408) (lf 53840525) (lf 53840525)) (node (lf 32139484334) (lf 8388192490790920) (lf 32139484334) (lf 32139484334))) (node (node (lf 6132957785691270) (lf 14182426123294) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 15719494197) (lf 6344753068134430) (lf 15719494197) (lf 15719494197)) (node (lf 32941386389) (lf 14525348215822) (lf 32941386389) (lf 32941386389)) (node (lf 127609) (lf 9020138414176276) (lf 127609) (lf 127609))) (node (node (lf 14592728181380) (lf 8736601314180112) (lf 14592728181380) (lf 14592728181380)) (node (lf 65889963) (lf 8740314044999710) (lf 65889963) (lf 65889963)) (node (lf 8811378329097370) (lf 16795915839526) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 67500224) (lf 9023989657692202) (lf 67500224) (lf 67500224)))) (node (node (node (lf 39129733) (lf 206149) (lf 39129733) (lf 39129733)) (node (lf 10351220159693830) (lf 23393779736) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14112033289) (lf 25817038900) (lf 14112033289) (lf 14112033289)) (node (lf 27562537) (lf 16798749354088) (lf 27562537) (lf 27562537))) (node (node (lf 40705675) (lf 217471) (lf 40705675) (lf 40705675)) (node (lf 25412586125) (lf 12531118139420) (lf 25412586125) (lf 25412586125)) (node (lf 8389164252632206) (lf 14523736024072) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 30729779) (lf 6625950753114124) (lf 30729779) (lf 30729779))) (node (node (lf 4463113) (lf 14594748753972) (lf 4463113) (lf 4463113)) (node (lf 32932981397) (lf 23126932510) (lf 32932981397) (lf 32932981397)) (node (lf 126681) (lf 14525349788692) (lf 126681) (lf 126681)) (node (lf 17625670871272) (lf 15964957597732) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 7656974857) (lf 12388858357776) (lf 7656974857) (lf 7656974857)) (node (lf 49638061) (lf 13767293308968) (lf 49638061) (lf 49638061)) (node (lf 49759) (lf 16385210637354) (lf 49759) (lf 49759)) (node (lf 203021) (lf 12943168139314) (lf 203021) (lf 203021)))) (node (node (node (lf 39654023) (lf 214357) (lf 39654023) (lf 39654023)) (node (lf 86569) (lf 17062862831640) (lf 86569) (lf 86569)) (node (lf 8177095005538440) (lf 17341768319030) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32300651) (lf 5851894024521736) (lf 32300651) (lf 32300651))) (node (node (lf 27552717451) (lf 14594741413912) (lf 27552717451) (lf 27552717451)) (node (lf 16380782793894) (lf 26893914140) (lf 16380782793894) (lf 16380782793894)) (node (lf 21273105) (lf 15346491738124) (lf 21273105) (lf 21273105)) (node (lf 6705586425683814452) (lf 8600948529221644) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 27955371144) (lf 28505325652) (lf 27955371144) (lf 27955371144)) (node (lf 33199842983) (lf 12390737405982) (lf 33199842983) (lf 33199842983)) (node (lf 25473609) (lf 28362960932) (lf 25473609) (lf 25473609)) (node (lf 17346914877) (lf 8175853064191012) (lf 17346914877) (lf 17346914877))) (node (node (lf 8194897421) (lf 14175564766224) (lf 8194897421) (lf 8194897421)) (node (lf 50163375) (lf 25813908520) (lf 50163375) (lf 50163375)) (node (lf 58947) (lf 32002333744) (lf 58947) (lf 58947)) (node (lf 215327) (lf 16798721298488) (lf 215327) (lf 215327)))) (node (node (node (lf 4758337232222555140) (lf 197987) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14103628297) (lf 12392068042780) (lf 14103628297) (lf 14103628297)) (node (lf 12502469133) (lf 33336389728) (lf 12502469133) (lf 12502469133)) (node (lf 66427565) (lf 14311925768200) (lf 66427565) (lf 66427565))) (node (node (lf 21378702987) (lf 27700010012) (lf 21378702987) (lf 21378702987)) (node (lf 63794867) (lf 17344721098780) (lf 63794867) (lf 63794867)) (node (lf 109267) (lf 16385202773004) (lf 109267) (lf 109267)) (node (lf 34021419701) (lf 11289873106964) (lf 34021419701) (lf 34021419701))) (node (node (lf 4973805503337735172) (lf 11564209944592) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 10981448363298840) (lf 14594340333598) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 63003) (lf 17622159654948) (lf 63003) (lf 63003)) (node (lf 6886012574026480702) (lf 16789862903846) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 25443869) (lf 20426274840) (lf 25443869) (lf 25443869)) (node (lf 11428729413) (lf 14183100881992) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 29979867192) (lf 27576869) (lf 27576869)) (node (lf 199979) (lf 9021519246172228) (lf 199979) (lf 199979)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db8eb630997661349ce23168cae21b880e41d8f5641487615d9c096027976611694fd5d9d7663438b6e2954307025809e1418e4a5e4845a0c157935e4a0ea5e661670c09d2682d9ca60668f9a15c9cee109a1263fe8f4a413a15f0f287613e0cc5a12d8caa03580da39d8e6a2aa4f5b0a281a11dbcc2682d9ca60c09d265d79d42066976e8578f9a11a857219a9cee72e842605983ce018876e41390524158f4a3d58f5a3fe91263e0854206c8bba23c8dc22838a1674da1631fb883d857e0b67298302749975e750819a014809e0259d3672e87ea0f38a161db90523d59076449880e371886e38f8e4a32c9d395dbcc260c0975e742976e3e68462025868d5dbc42a0c09d2606685725db9ced840c0da2aa512b3138ca941ed07a444912982dc08e1618f995dbe12684087653e6cc2611943035d79d4273f999282d867672e9d120c0808e15f84668318c1a74d9d3a285850639283075d9a0ea5db430382d9d121979d0a19d9cba5d79d420669ca601885828319d361fa8c02285a15e20488f20c08c263358782344430372985828319d365d79d42300a0b619d9cba01887ea285819a1979d0a744a15e20482c635f9cfe73ba1623d28f9a40491220c0830636f819e1be85cd858e0b61979d0a10a8ffa844615f0b18d7e10a906e41e8f4a3d690223e9912a1778dbe1ba830182dcc2616084615d7cc2e82d975e749867a15a84615d7e0b615c975d856c0ce12c61573dea15345490155d7cc2e0668462119868219b80520239cba7449d0a72983ce10a82c61d8904e4148f4a3d590223e885d60bf86a21b89d325d787ae5d860b730b819a73b842682d8462119868219e808e72e9d268419ca582dc58672985827499cee109819a854868282d61531619ca61609d2673b842630b819a11a809682de10672e419b82d8199853cbc23fa915244061334538fe582dc60a109842a73b9d0a8539d1282d844e15a9d2618e863e72e9d42362855615687261cf873a84c60b7744842a742842673b860a82d9cba025846e30b9d421c6863e749614f1099cee182a11f3098572118419b182819a309846211a85820259d268479cb9852c09e30c84693fbcf563fb6137403910b2f08f62442419b0669d0a1829d1218386161869d2672e9d420258c2e82bc58211b609f025870730b846d066c60a82b9cba025a0b2744a0ae72e860a066a02e3629d4218fa119066e13673b844e82b9cba0b6809612f860a73f869e17fa1263fe8f4a4049042413906e16085867499ca618f9d42173819a38f87060dc8329201cd021daccce3348b3d066dcfe8258e0a2838a423b8876a74d9d46067819a1fa8d66356880674e9d3e21ba09d851c80e74d61433549d3e84eccca34d613782b9cba15a9d2611387261cf873a155855a84e8d8a84d613f3f9914e404613b749860a84ca137750863e744613380b82da0259992665a12e1fd8b3e28f833984bcbee01384a62fb804e38e836a1b460af82ba0b673b611f18e9d1182bc60a82b869e847a12a750864a744612b30b8d8a11b802e181476b3ad876982be0ae847e11e7446127844a1231619ca5847c63a846c58274961173b98e6e38260af744863a1929d2682b9d41844c16614e60af12f860a30b8d8a11b802e00c8052023809e1819ca674d81661fa853a3fe8ffe3d28f4e3faa11273885161219d3a2fe97da82b877a23c8d0d844c47a30d8c4a2fb8cca74f610f3faa10b4548ffd175c2c6175502f3d6902d841c3ce059876214ea103839904d83fd14e41060fb8398f7583dc7ee0278c3220d60f32838a1674da0ef1fb809e30c883983acad229460e74538ff9838cfea4549025837c42a00480a6177869e12d60db00485dd835c03615960d32a086d13e1d0e23e160cf3dfa0cb44c9075831c09e30c8465830ca1651960bf1a99d1182ed1323f560b7744863a1859d261c69d0982ccc2611b60af3dd906e06c82fa20460ab3d591062f060a772d9d3e0608ce21594d171628d0f3438bca34560a310980b211f4fb745c8fb5827cc4e811609b3058ca5093ca6e3ef9142434424b09280360936097362866e3845e371b986fa5255e0778d9e061959eb178dc6521969e35824c0ae30f847d601d76e31f9805823c52e1488c1a329608b0618b3d424cc623328d4532dd11e4244cb332d8bc632c4d3f2e38d3d821c59a82048a722988922aa60833388d396ebdbae6ea8aa981fc75281eceb23ab8bed81dc3ae01348cb215885a12e48bf2328a7a22f4cdf1fb8a4230a883d336ccde3368b3d81ccade0e6606f2b7839d81ad0ea819d15e42e606345790e9817c8e6261605b0c88399815cb8e21488da2748979814c54a1714d433aa854a1e1874d34fc85226047473508bd634f43a32b8839d0e3c3a22a0838d1d0c7462ce8741813c35a0ea83f1812c5b212e60473048ca5810ccea33d8bed80fc3b20f9603b52a98a61b6988180ddcba0de9d1105ec17205e8b3d80cc42614f602f0b6860580ac41e10e602702281d9) (ReplayFast.packedGroup 6 0x370d1523de4d7b0c0852e31384462ed80164d79ce273b84be0669cfe3fe8ffe3d28f4e4048fea8289cb617382563d54bb73708d7a3fe8f4a4049d127388bb61aa9d321a99d0a1a7830237084463129d3e30d801612f819a73f85ce095976e3d5c5b660ba18a00e87b208f4bb70c08dc2738935e73b842612f8bb6003a19611d4bb70c08dc2111844a7388c362ed8bae2e79d12005935e73b842612f819a3d585427428ffa3ff8f4a3d3904241b8fea11d800202997d61c086fe72e8e3e0dc82da0cda08e0138a0e21b87ee85157d70b9935e73b84260c084be2eb85423fe8f4a4109d12066a19d370dce23129d3e30d8bb62eb8b9e0c0852e3069d124d79cee10984be0668dc2014808e02780961149ca64d89d3672e97d205985b63d5854274c9d0a3fe86aa3d2904241b870238fa08e21b880e2838a168259d41370cbae4d79cee1098dc214f576710086fd370dd12370830214b8c1a11b9ce24d79cee10984be0668ffa3ff8f4a3d390423fa86fe11d800e3d59d0a19aa035370c30214b8c1a11b9ce23129d3e2ec8bae2e79d121a9a1667429cba197866e7498dc275051072dd8ef1370d35e73b8426066a10614f9ca63fe8f4a4488dc1005d7d62ec9106742801600a9ce20c084be73f852e306846e19a865e19b9cba7499d428368ffa3d29012413912217397d62e78c4a74fa19a72d82627298dc30668cca5d99792370619b066816e729a11b0f387615f5d106742802a005830214b8c1a11b865e4d784be8368ffa3d28f7619a9cba5f59ce273ba0a272d816e1db60db057935e73ba0bf10985395f5d1067428016057802a4d79cee109819a3f98fea3d28f4e3dd91223ff85422e88bba32e8c2611b866a197866e72e9d425e4876e5d98dc1441c15e4d79cee10991063fa8f4e3ff8539441c15e3d5935e4414f574d79ce273b84260c084be0668bae2ec85423ff90023d38f567448fea40aa0bd005d35e7389cee109830212f819a0059d0a35e8ffe4008f4e3d58fea40a97d62ec9d1282fc6a683684755f5d35e0059d0a35e8ffe3d38fea441dce273b84260c084be82f847935ed35e73b8426849483f4008fee828401784685820c0844611397d60578046010802a4d79ce273b842612f9992665a19a11e847e828869e0059cb6181818605f8eae1d38be235e8d8a2cf853a16d9d424009d3e3d58cc24418bc23009d363af883e2dc8d01866d35e73b8426865cfea3d38ffe849611b5f5815e4d79ce273b84260c084be73f8bae30d8c4a1509d3e3fe8f4a40485ce1618cca729826272d822a34c582b0a285cd5f5dd120c097d6111935e738819a8659d0a1a9982a846875a60b87aa1d061970c097d6111819a866858260b9d260c08446113815e010802a4d79ce273b842612f819a66499960ee853a3fe8ffe3d28f4e4138fea865847a828869e72d860605b81862f88eae7298b3e8418d0272e8b6e0ce619b0c097d6111844e738819a30d8c4a74fa19a749877660b619f80d86fd866d35e066875a60b804601083ba81e874e1eaa18b181a1732f88d355f5c15e011935e7389cee109830206697d2115853a4008f5640a97d62ec8c363129d3e744a17e74285f2829ccca2fb57d7057935e73b842614e8ffe3d38fea06697d2738830212f847a8289cb605ba16672e97d6749865e829616719aa0a782f9d095f5dca64d79cee109819a841535f15c9cfe8299d325f59ce2164a16605d818272982b672d82624d761675f5a19a73857d78299d3274497d61a9872674257d7108a0a674c9d120c084be5f5859e72da1663f98f4a85c57d78299d3215c97da1ea97d5829c572744830212fa1723d28fe68629ce210886aa83a847a11d8c4a02ca0a5862e19a05d8182862619b0c0851674e857273f8d5274fa193335859a159618b72983021459d3a15c9cfe72d82b6098a18a4d76173413830285c845615c819a3358d063ad8782864618f09885cd85cc572744830212f819a85ca18e1458c1a738846e02393621679d3283a97ea3f98f4a335904e341a1973ad819a1dea1931d99d254d8dca60669cfe72d82b60989361863e1720c09cfe74e852e862c59a5e6617315ca172861ccd6159617315ca171860cc4e34d617f10886a6176616783a80b274ca16611f617b3f9914e85dd012173617300aa0b185bcc26341616b108847a11f86ae02c9d321679cb5859cc4a1689d3d83ac4221aa847a11d8c4a02c9d3e1699cb55e6cd5274f57933ad8d055dbc27672d57672838a1674d975f1fb907724f883d204c7ea3008a162045023025867611b4f832b38a4d3afc93a2478b3d2eacf4a40885dd0c1d14e40843037448302749975e750819a664999682d9ca630983062e88ba62ea8bf63009d3a74da0c6852857273b81661508ffa4008f4a3d58f7640a876e72e866a742976e3af85da751869e1a98f82738476f72981667499cfe0f380623d643076649cfe066975e750a1660259cba0279d36285830674ea0b6729830274983ce1fa8052)) (q (ReplayFast.packedGroup 6 0x41f90463f3914e3f9873e1ce99926659d3e3548cd674e8c0e3408d0623c976e3af854a7299d3601982621fa8c0a2029cb621b853e7388c5a14e8ca61a78e3e1c0453f1aa8c4a5fa453b316a0f1006dd1273f801673384ea107801a1989d261cb8fce4538ffa409853a14f9ce205a8cba3189cb616c8d35198dcfe0059cce74484ea107999266587221c790761988fce3f4914e4548ffa405a1121739ca6095976e16281e141ddcfe0059cce74484ea1079992665860a190864672e9d42443907610e8fce4538ffa844853e7298cba5db858a3bb8c1e34450770059cce6649996841401b73f80167339d121079d3e330853e40091323f58d523569d3a7518c0e1cb9d26198860a191801a75085fe84546631cb9d2674480167339cfe13a866283f472f74480167339cfe13a863641d41eb74480167339cfe13a841e1c9870e1cb872a73b9d2618d90763f3914e3fe81ea74f8cc214f41eb74480167339cfe13a9d2618d9cee41d8fce453841e07a85ae4099ce107add120059cce749863673f84ea41d8fd644c90521d98eb63f3914e3fe9992665979a32e97d207a976e163579b0059cce73b841e14f41eb32e979a34141e3078802a07a401b74480160069ccd849cada2aa61232b88399841cc0a74d809a3af8cdd83fc016733841e10d8432301910e750401b190864672e801a75060d73188ce283584b9198c016733841e19986627509cba301806e10f60f303384b9836cfd644c90528574f7b3308f7982cccc215050770059cce1079075825c0b2107a09611f8b9e2eb84365f88541825c41e3f98fea45391523f38ffe10d8ba21505077417843241d9d415dcd7761799771812c0ca2aa5057444905580dc4164fb454305a85413decc4a3de582f2b68ca23a157eb10784c611e57e723c81a95f8e0e63f357d7438907d5f4ceb6340979b2f18d355e4e1323f3576f24889422cf53630b6808a0ca535f216804d496c7ea285880d3d8c16a3d8512f330a031443c016733805201d806e74d9cba29082da0ce50773078016733805201d806e0199d3672e9ca61fb8a4241d505f1078c061948435413c16209881a1409cffa3f9853e14e8bae003847d3d8c41e14e4f572b38aa93d2dcfe13a9d113a3cc1232b4d7b0268a420ce4c3b0059cce2eac612744430303684b5066c09a337401b362a02d005dcfe0c084be4d79cee10980161459d3a006a1263fe8f4a40485ce3549d3e3188586729826272d85b2850401b005935e73b819a0068cc274f8c262ea846e023936216c97d12eac0164d79cee0068cc274f8c6232e8bae7448c3a749865e7428baa1a89d32321c5ae34d4c3b0068c2632e8bba2e88302005851674e9d120669cfe3598d067518eb63b88766750905e3928dba3d8912d006c01a35e9d25006c302005851674e801a30e9d3e0668c865f485b24d8808e82c4c870c08016744851674e867a7508e4a1979d0a0068c3a74f8c8674c85ae5f88e7e1f397d939fce7e29f8e8d321c302744935e73b842612f819a1a8853e1c0a0fe3fe401b35e9d26321865e0069d09321c3020059d1273f8f5674c935e73b851674e842612f819a5f484865f986a2742a12a750853e54b8e4a3fe8f4a4049042173840e1c24bab4d79cee109819a19d867a72e9d420b18d7e2ea8c853d5c01635e9d261c39d0a0c0851674e819a73f801a5f485ae5e6401b0c080161459d3a4d79cee109867619e9cba7508d7e2fd8c863d28ffa43f85420068bc1321c3020059d121459d3a3928bf612f819a44391223218dbe21ba0f13d3c3ba0ed804d35edcfe0c080161459d3a4d79cee109819a14f8ffa3d2904e1d98d5274f8c2633297912edcc62033a0491dbc42684141d7029804d005d35e7389cee109830212f819a7448bb60059d0a1a9847a3fa8f4e3ff902685f8bba14f40172ed9d124d79ce273b84260c084be0059d321aa847a3fa8f4e3ffa1260c084be4d79cee1099ce22ed9d120059d321aa847a3fa8f4e3ff8fe63d2904e14b8c1a06681d61979d2614f876632e9791075c30212f9d12738801674c86aa4d79cee1098bb611e8fea3d38ffe14b8c1a11b808e8449ca5005cd7a06681d619b8015075cf565fa4017665830214b8c1a0058c4e3328d7a341925a3428b761c381d61db8ef1496cb323a88bee34d8d321fc85b625e476f14b8c4e8608f3234c85b6815a08d075cd7a0c0852e0058c1a332819a31397ea49685f22fb401735e8bb60c080164d79ce273b84be0669cfe74f8cc21c38f7a3d28f7640485ce095876e07597e91dbdd3e73f935e0c08d7a12f9cee7388bb63308f7a3d2901217382563dd819a1c380163d581d7114866a72e81d61db4f7b1098fe63fe847e00385413d5c7ae5f44d7b2ed935e7389cee109830212f8d7a74f8cc23d5847e00385423fe8f4a404830212f9cfe17385860a29ca53d5d35e73b9d3e33084263fa8f4e3ff8542059a12135ec3022ed935e7389cee10984be35e869e865847935ed35e73b842635ea125) (ReplayFast.packedGroup 6 0x29bd14229b50d3450913d426d15e43450834579099419d0664204f974388f953dcd0e23dc504b44490493e9d1123e94bc34538bc13e3d14e3e34bc343f8bc1435d1022f04b034378b01434d0da2c04a6f4348a6d433d0d629b4f534338a6d008cf52008627f30f84831088481850cb7e8506117304a1155f6cace2db97d989ec34e0f94f032e18f01879cb7287962772b8a215889cade889481301c881182cc42682c6087318a085817cb8e817482f1fb882d20ec7ee20e4d972818d950b8ca0a0b84a5727f8a55292c9fe2924a5327f8a5123bc7f623b48331fb883120dc7ee20d497b2e3897921ac7f221a497f2e3897d25dcb8e25d49832e38981261cb8e26162730d583a10fbcb920fb43e32e483e10f9cb920f961cf1f0a1cd813cb92813626f0d283910fccb920fc626b2158aa9899c85227688c5898c8d2240625f50e804d896c216895c3b21f183eb2e483e9869e1a6396625301e8145893cbda32a61e727f8dfa879624b2a98395891cb8e2148aa9890c64a1969e9588fc3960e7831286b543b2e4943988ec7fa22e57672268aa945aca166f050c736d976542fc13a429c34e81b4a1f2ac89fa2da87fe4298a1e43190be43e914245a909e3b483ca24450a72da83c60f08ed2244916a43e90a55d9c9fa2da875e5d961ef87b916988dcc1a32b57673b382fa5d962333878f0a3a58b6a1d78daa4568ecd871c322871622f266a1fd3a9cea63a88bed423d142423622b2fb8de238a8e79889c34e04e839145cce5e44d916f45c8b8645b8ef940ad13240a62233f58e5d887ce32886cdea3a0621738c8e89884cdea39f620f1b98e22397618b2b5a189882c1962436207072804d291c9fa287481f29197da2078d09880cc7a7dc60031ffa00187fc8462225d432b49d4187ece8a3158aa93d7c0224388f5d862cdfe86261f73038bed293c9fe2dc8a4d5fec3ba2388b3d518d7fa0ff946187ccaa20e461ef43e90c542ad17242a56633aa878237a8ef1518d4625985d4327f9d4173fc9fa2ad82fa36c8b5e28857db27f9cfd1cbc9fe1cb511b4479119518d7fa5f68c3a51861eb2a08aa63a057db1f197d9879c81e2914f8327f8b7237f8f81750cde67504c3b2e48c3980fcb9280f618b27f8b7286261e30d38b920f8839e0e581fe0c3a1ad518c41251861df14d8751876c9fe862515b39686c71b19159875e1b239661d30c9831601361cf2e483660ec83f1872c8da2cf61b70c4804d854cb5a85446c745791391b0c6c22a986c5854ce9627e8ab6369a1b583fe0fe3944fff3ffa15217361c70d5a1c32b5839586fc9fa3698a2186ec13a81b61b728890c643e916a3b161b3819913986bc122043804d443cb9244361ab3a597d140dd17240d61a76649135432d1724328a6d293cad629361a345f90b344790b1867c78e1f9619b2ad8b6a27e8da63b383c628861970d3a061862c322293616b2b2a16731d8e5d851c5e61a361432af89c22e6612b2818b3d844cc5a32b610705e804d83fca6a22260f338c8e8174cc77a74c60eb3068461818cb921eca03d750cb722935d3f087a05541acd1a1714fcb41a8fc974ecb3a3bc503b450903974dce2e38a8bed74cceaa3bc512744c9125744c9fe2db8a4d742c9fe2935cff2058a4573bc9d62368945738c1960ab5ccf27f8a4543dd0fa43d415b3328ba9055c156009815972ecc4e72dcc0e32b4dd33748df22fb576b179874158dc5e61d254f72b883953f9cae23f9543b0eb81fe0f850bb50e94f541dd07642e543b5da943a58d5ca7439999345c916d5fac5e61b257630ec8b9280f874a0d68366181543b5da943a1ec976150ecb9230e943a10494f55f4cb8638987a23be579b3228c6d5dcd15e45657674589766288576f223908b42e915e42256370ff9635418cae2418576745090bd443c7c20d9a03d41fd15a41dd15e45d50630d38395409e0624564fe70d58395378cdca3788bed3f1d0fa3f14fb34578fb13f5d0f643e91493dece963b34c3b0d3a03d1e9cad23a0443b01d84391cbcb6e2058a49198cc6a3198aa90c0cc6a0c041eb03084b1006cc3a07a9cfe1cb9d320069d0a0059cce74486a213a86623f38fd2453915241890465d987a530ec01a30e9d0907ac1ea7444f4b3038ca907adcfe0069d0a0059cce18484ea17381ea1984cdf3048ca92eacc0e342472f1cb80163d29ccd1cbc01a7428016733841e2ea9ce216485ae16a9cee74f9cb682c900244c8fd61cb4bab0069d0a0059cce2ea8cde73b801673386628258fce72d914e16d8f7a74f4cdf0069d0a1689d3e312a16a3f9914e3f3801a7428016733872f2ea86630059cce107843210d805201d806e0198c0674d9cba7299d4224f8cdd07ae1523f4401b0059cce73f801a73b871a749872e3f3914e3f99d1218d81ea74c84ea1989ce214886aa83a9771198c01a73b86623fecce2318859a34d46630059cce73f801a73b871a749872e3f491524059d1207a9d3213a85ce18d8fd644c90521d98eb63f790e2))) (q (q (ReplayFast.packedGroup 6 0x588540350094ea104942d93bdce67a89e661379cd1739e4ee13184f673964ef74584ca7be64c72dc8b768585cdb21b8ca572fdcda13c84da1429cbd736e4c613f84ce73664c79319cc1601d0ba31e980593ac07e05464e728597c5934cac226ea4d1938c4ce1369e75937c04600c81e5936d2ca31d92ad3e6c0823e664d712d803e81064d33cba3e9933c59a12b446330b8461932cb7237e8c2273363e78f98e5d931c4e679554030ff840650064c30108339515d52a104945592fdcce0ce5e2392f9e227a3864a77e5e23191864278864bf7e09e1a1969e8592ec3fe59d64b7309846192cc08a0ce64af90ba02992ac09a01364a72d28b9908ccb4a26e8b99089c232089804d928c16e076649f0258a55926d6c238896ad925c0960278a49924c412478648f2bd8951922cd8a921cc1e382647f733a47e74264837429cce0b6a47f026832991ecb122c5874d91dc8e6013472f2b3872d91cc08a0248a4981de45e0fb83ea0d8a07591bc202083804d044c126044804d900c08e900487321c958591ac77a1ec87dd919c3b20fa64632a08aa223052df10292dd917c3aa0d683e5916c6261ac64573f888098a2c3aa8a24e5b0d6a0611b1ce5a1b18ed552fc3f652f64530ea8b3d913c96627a644b2348959911c4124f06443152874190fc3b6181643b36486058aac3628aa515f26d88d2211915d90dc2160fa4a1f26d8a1d90ccbe23424fc33f083dd90be0ba3df642b0b4836d909c09a858642308782bd907cf027298b99906cc563148aa9903e40e25e64172d18a21904c9b65db640f16d8975902cb56243a2b2288640710984390cfc33e2e66403309858611b63ff08683e18fecb4687563f736c8b5687563f31ff8a458fbe1ee3de61a736a8e968698ef98face5a8f9cfd62e658c33878e2263063e305aa0bd861c57a86163df1eba3db152874d8f5e10a40563d3050916f0d5a06d0cfd16e43943330cf802e0cc63cf31684b98f2c7b61f563c725989ed8f0ce9643163b31ea87728ec616f335a16d8ecce328ec85e63a186c21a3868a0258c1a14584653f0cfc225763bf1fd8b3d8eecc2e38163b73138c122fb63b32a08a7e1ea97e98ebc08e11b4c9f3248c9e2fb63ab307a0a534ec5b234e63a73a58ec58e8e0ce202639f3288e898e6c5621d3639713b9f553f8d0663f863937429cce0c7a373308883542bcc762b28e1e2e188d22118d2625490ae42ca37245f8aee3bd638f21a8aa943fd0fe243638b286a1b386c8e518dcd08e29b888a0d0a3718e1cdb60be875e78e50cf39490ce45263830d1a1aa3898a6e45e637f2f68e098decd8638263771b78e598dcc0e20e7636f21489758dac3560e7636750e90f98d8cb6e7448a4a36687fa88f6083169a0818d7c11a0d4a1218d6c13a0e3635702488318d4c846824634f2d18aae26c87fe8ab634b0b082be06fa347084804d0fccc2220e422f0fc8223088822e0136343320a20d8cfc34e50e804e082a29d8cec1360e3633783fa3330b9a32f038838d8cac1360e7632717f8d9587cca7a87c6323389a2a1326cc9a2fb60ff42390d283f631f30ca1618c6caa60e7631742c90f18c4c34e0e7630f22e87fa291630b66490aa3a58d263bd8a6a25763073328d098c0c7fa3669ccd8bfd0b245f8f015dbc7fe2d5976e29161d78758a218becd1a3bd62f702488358bcc9528688ef58bbc49638e8c6d8bacca232688358b7cf223a58e1e8b762e700e83293f0d0b23f062e33a58ef58b7cd263bd62db38d85ea36562d72bd8ef58b4c55e1d362cf3a58e1e3bd62cb1cf8b3d3d4c9fa23188be21087fa3d4a066286508b0108329336c88e4228a1925cccda25c88ed8b1c85225e62c33a98ef18afc8e225162bb21189558adc08620c60ff3698c7683f48df2378b3d440c16e079436b0da910181ae06a28662b342890c18a3cb4636ca28d8abca4681990ea2e662ab0d6804d8a9ce1e8a8ce963be629f0ec83e18a6c192013629730a8835386c8da25d4e0f3868bce38362932d18f26369a28f2e6a06a288628b0d682e1859cf2e8596287305883588fe23e394628331d888d890c09e30c846d88fca6a221615331d8f2e3986093234895154dc5e61b054630268835457cd2625451533f78f8606d514f38c8e85450c85222d513f518953544cc07e0218a49447c36a444c0c62aa48272099ccd440c35e01350ff42a909543ecad688f481f27f881d438cf1685450df195a24110ecc0a10e45431088541175c42a17550db139a09111dc42211d45df10a85dd176c42a17645e310a85e111fc42211f447b1088479151c426151480b1fa8809203c7ea20344371078435110c41e11049572e08955288c9fa2884a1b27e8a19289c9fa2894b9b2df8b993becb863be43df2e283dd3bfcb863bf4ef72e18ef5257cb8225749532e08951256cb82256443f107843d10cc41e10c50cf43e90cd008d1320084fa344c8fa13dbd1323db50d745490d541cd15241c4f9f4548f9d3f4d1523f450a344790a1) (ReplayFast.packedGroup 6 0x82599aa6cd59bf8398f6166dcbfe10d8fce83999b665c99be3d8995566fcb8e35a874600689360a8a44d66dcb8e2e499aa66f99b6671c16e67b59bf2e389360aa89e966dcd6a6db9a428259b2d66accca2e38c6234c5997002824a182857a67f9ae267d8bfe10d8fce84c97d75f599c6351c59a35157d72e38b9230f847e02980b266d8182169825150fcb8e2e480ba0944bf322c89ed002d9be15e860a092905e66f99ea0028fce3f7a13283997d63dc99d62fc8c0a01d943e6659a6221e9a8624d99a96a1d12e6db5a632e38b9220288f266a9a62095826e0a59a4205b824202980ce9649b2d698c0fe357800e6db9a07330854566acb8e27859970388b8e2a48a7622e893696789e950fd43e35499a950fcd5e68189360738b8e2e49b6e6658cc282c8546690815e50f5a072e38b9235789e26db9996330a0b21519a4205799ef0a7943d66ad12e65c9b7622c99a9675c00a35499d5002c60a10c800a10d59d7308809224f88366758cc23f3a0e6151815e96781d9675db7622799ab3579b6d657c2560764bf344b9b65002cc062ff8c0a2e98ba22fc860a0148006002805a01b99d6151900240a995e6a19c5a19c85e26f7595f24f8836657819a71fa4f266a595f65788ae6a459eb107901a404a0ba839843a10c8436001806e2fc8ba2301857a15199d76d99a626e1893e290a42566fd05e092860a66f84363f78fd25f590162e385ce357825667b89ee27a892a21b88f267a807620259bf2ff8c0667d9a063569a0e39b8ee23cd505f6bc824a1828b8e2e499d66e89ba666f9b4e4178fce84ca0e6965977e6efa0b268b816e09480ce029a13d965e5966ef85ae16d9b0e8259a2d965ccc282c854668b800e16aa13f9649b0d007c5e200791096f1c40655b5af32c88b1e1e7874e66fc57a675564b3518525417c41e2a48a962a68a7610e84324179bae01b9bc624f819a69a49e782e8435092d31e66f964a279824a6bc9ae33138b8e6acccca34c424b0929ab22e38cc26ada5a66b4a13e686816a8f582566b8613f3308b8e2e4816e16a9aaa312a5968f585ce003a13d969cd1a2e38b921e7912e17185be839816e0339012968c242967c256173659b0e080f5965c25609080ba0a49961092dab22e38b926ad977e6bc8cc2965824a686816a8f59ae309e9ae224d89e9965ccc22e38b9209581ba8f585ce003816a4069a1a3fb82520339aaa964cc4a11f577f2e38745503d9064d2c3fe57649e74c79aea59299be279940e5df9ab22e48b8e0929a1a05a934a1499ab642482766bca58f330a3d54d2cb922e3824a6869ab609d93495dfca9a29d81ce86e839e0e581360aa83226b8a3566b688765df540f6ba8b8e50385266ad90923549af1279d31e66f89e6162a571678ccee2fb49e74c799be5929ab26ad9aea95f852614c848a27999e2095829e1739a1a8f89011962e0e682f59e32e48b8e6738276686816e09059cf4bb93320fd9309279dab62a68a7604d81420e58322279893635a9ae1279c07a2e3a4a227988326869ae26b6827621d938d592d31e15e99bd1d9ceb61d94d472e38ce23188d454d4cb8e4d489a64d5544f2c88b1e179875150fc0ba090531f111940e50f8a9a29d83964c78572673543f1118a9a29d943e5928396503d40e513a58a546540f2e4940e532564b19d99e24c7e592111931e503944f0fd944d503cb925928412503531f1118a9a2e48a760e7830e96592165928416963931d965c3fe0fe92569639355964c4462a68b9229d951a53291d2101840a4f692fe0e7830e963c1ba86b544f0ff944d50fc5361118b222c78a9a2e48a761d6875295f866a8f7839658e94fa0fd943d962c4064f665870de93d98f8e0e68f8658305aa3d78f585cd95fcb9295ed7b2590a5770ff950595ccb222c7a3dd95bcc62856656b0198431959cb8e2e481820338251956e55a7069b9a13c9ac1958cae23a2655f18e86427ad655b9569bb613e9ab5956c4ea1419ae973cc4f213f9cf1955cada2b88151954c38690a654f060859615941a701a880a83381a5952c05a80a4d3b3328c622598d39951c06680a6543228a0f58f5e3d6151619331887ee8648ea600a818a063a4c62cf653f169856584fe13e11f64370598545786e436786864e7a16437188861e77f47bb1eea43594ecf328864957211899a2556537269895994cce1e3c58ef594bcd8a18164a301e829e9285473554841251c591726e991594ac9962679919645c9a62709915949ccca34065230a989f1790de427b286427ee651f02f838693a651b2b48b723799ccd8a9cf0a8a9651722b8c160218839944cabe2668b99943c2d605f804d942cabe941cb4e2e665032698d2693f8ef62988a6a2e6a31625464ff45f918242c90f62548a5e2e6515f349915e389a2fd93ecad6048831e0e464f72af89c20cf617f35fa17d93cc08630588ae20d57c33358c2615c8d095d1cc7a31d97c1588c56e02381e552fcc7647d543753c942f1049435500d4025d194be)) (q (ReplayFast.packedGroup 6 0x10183fe46865ab1e487e5969c7322cf52b33aa8b3d4aad2b226489b24aa52b34ac899a4a965a342890f1967c7ee1fc813a2b788b993bd29e3c692a1472cf062fba4ee3ca8f1e47292da86792a1965c3fe48251cb93b8bee93591c995fcad229252d72b88a021fc8e320d58aa9472cf1e3ca92da3c787ee00c804a4b59212946833a0ff8412494906247265731118531959cada8e764ef2fba4ee4a6653f47083f648164ef2fb8f061f9877a4b38f0e4b464d73cb8f164b4642f26192b9124c6c212484963d3a07a1d2629b11186898a4c2062398979861caae2e65cbf72fa4ed84fc4861ef86d13b5ca4220e4c9b3238c993b2ceca2ba8ed55ffcac28a453670608ce294f49ab2e3936626a980e268980126ac9aa27197fd4d9cb8e4db936a2669365825c3fe4c85c7f3c187e571dd672719d46a0fd9549716c41259c5c1b10193dd5d7c092308975d702c00a44f5bdf10292ed2c6cb1a2c188b222b89456f1c02600a82514f5c37a4f752e34b884164f552df0ff84064b75bbf05da1856edc48a0375baf03081456e9cdd23a15ba3306808e1195b9b31684ad6e1cd7e1785ac313c90b95e4d79211d5a87306851e0208465667c51a6a1598766799866b05b7f3f78f7203d598766184fe7065b773dc8fdd6dbcbd63425b673e381f16d3c3ce28595456cecb222c7a3d96cdc40a5735b2f0af81d96c8cc5a3d25ab731884b5663c3f6530400b2c78b221df998e8f7800965ec8b232b59636c899626ad84f665e596314084ea6585b236e69ac213b99856c6c8b20535aeb0de93ed698d232688c3fe47c400b1df998e2c88b1e1528752002866a2a68a760e59aea65cd44e57384064fb544f0fd83fe529400b2c7877e2c8998e152875217c944e00284be1828a9629da55a1639a923039b1a316a4d612d802600f8bee32e8f3e32a8e8237d975e6989a2230280761108fce839a0326d384ee65c5b1b6719b19688da226bf44a32f784a20135b1b6b89b061709b0f31684b56c1c0c202e85c16bcc3fe6415aeb2e49adb5c094da10494216b2d6fe1ff96f1698ca922a58a9a29d9ada6eb84ea7025a236889a616aacfce839a0b16a4da926e69ab61319b0d6a4da926aa84ea6c65a9313484c26b05a873169a7703084b5663c77e6635a6b611968b0ff9689698cb92640970a696c3fe5755a4b1ea87d1691cc6212b5a2b03384a965ad96a6c3997a1329ab565ad96a13084d6658596b65a84ee6aa5a233c39a21663d98e2c88b1e68a874d58dcb222c7963568bdaca6e884c26c85a2b002857267a599f667850e13d9ae9667d99e13e9961688cf2a641598f6639bfe00299ea688866a6915a232a68b9229d9a760e583c64f89bc6534598f0029a2e1349a226639b21688c00a68b850614084d267a84be2a68a76691866a0e59a2268a9a59688c6ba6885a472c88b1e6915a2f00299ea2c88b1e6e89a2e19a9a4715c875168bca9a29d839669a9a2b0de83c64f859eb95699ea68b9a2a6e659eb95684be6ad9ac213485026aa99ea6585a2f12f84c213a84ee6c699ea6615a2b13184f612fa55a6c399ea65e5a2312b84aa31680c26675a1b03084a967fc66e1d4598f12f9ba26ff8502141998e70f99eb03099ab31684b1655d95666a9aaa13c9b3566ac4da1309ae9655dab66ed84ce6c3400b66a800a53e8b9258e83fe5e1582b19a87515e0c77e1f9564b5e28b8e3499781424e56a2fccfd24059829002d9aa1df800a065860a111858e592909267aa56a3f4901667f9a4a68b8d5269185ce2e382560a0828e6558bf269059ff05899ea95a8fd24058fde3e180668639ba20f2825e06859eb67a9a19424d092060943e14859eb6ada18e4058dc20989aca0f299ea4c159ab1dfa57266a52ff474a1ae4bf59f71a9950167bc8f227859eb058826241381ae014805601a88f26589ada04fa371675ce6e38159bf21b89e166dc54a163564b6b89649632cabe63259ab2a68a7695f99aa66d95ce101840a4fba32a4c259b72a68a760ff83fa0fd939e8ca94a566aca9a2e48a7653697021048416508a32a4cc59a790b81a1665c4b200f8bed5f5cf8606853530ff96414c7c49a8a65093165a565417c0ae9644f631a885d9279c6aa11e400b1df8009092c4165c0400b092931e182905e00289e601684323f38fd284ca0e64058f6242499fe6b897d667d50db02b8481424d05e00289e6182824a01684323f3a1323f490164c7a0e615e8f63107858e4248f624d49ae266585ce09b9a464369a21665c5ce09582962e48b8e05b82420298cca34c8c3611f9b2e24da44d4d4db3a02b847e2eba0313d8cb8e2e48f6205b80ce9684f6366a8f6269250932e39b7e6b89b764369b0642485b268a826e17349e7002905e092931e182999616399b66df99a66719a4a05a935209585ce8f5901a2e889e54d4d9c6692a0966ce807a4d49c762ff843666f8fcd4d4c0c2146814e22c9c6609e9351671cb8e2e499c566dcb8e2e49ae266d9b7666799d66719a45675dae2) (ReplayFast.packedGroup 6 0x9abcbde12c64db2f787f22f987f693666ab1b99871875cab6875423f05b823d241caf6241423f02e823d8c7c09e8c7600331da0019a9c83220ba0f60218c1614c4b0329b8b019a8cc2220b669f0258469908c8b232c4ae7276a421244ce3a38da041216c85a3d5490b2428ae6244669b664a59d9a5c20e12285c19a4cc76804668f3cd87e58a1c89e8a1668b0b687499a1cab686f66833088cd2340667f309846999eccd634066772f58d0199cca7e2a086c999be65e921666b02e8145999c5863435fc77d59fc63549fc129dca762cf662f362a62d998cc1e3088a55997cbce2f88d01648cab62b2992193fe4fe3c0665b264a4a58d1e06686f417705d81dd081c2068d16657155874d994cc2e11a61a7387a1a5993c21e25f664b15285bd991c23601366432cd897998fcac22d28db281a60d329fa0d198ecda681a66373a5833d909cc229096633214a2918ddce228dd606b26c87fe81a8b9998bcc2e382662b25f898621489f1207cace207662780ba4332f3a431988d1320e4661f36a8ec9986c7be54d58f73888e1e62b58876218daa3699879621d88636c98f5985c7f22808aa9984cb4a850660f06e81c6013626f2b5831289b660b21889e1981c5ee97f660329c8a8e0e465ff0d282e1971ca722a38395892ca7e89244a312884b5037c3520375bb7083885a6ed5f1304e9f1297165fb23188ba305a16197dc0ba01e814d4efc9be26e89964ef65f3480804d97bd1e6013410b0c8a339041c1060008109200c9b62008901395ce562988e61868cd263c0a1a291265eb0d5a329817c22a8175227489804d979d24e01365e30d4811e0e4603f1f1a03d977c21e8b1c9da8b165db2e199924328aee96763f32d5a3f1940cf1e94064132aca4118c2cf0e8c261672afa1658a3cac28a3576f2ac976d854cabe854652b269a52973cc4fa73c617f186a17d0d6c35a0f865d713ba549957c64a95763df1dda3dd861cb468614ed730a8ed5954cc4e3d264cf318a4cd588c0be954443b05d9621107c41e10e60d7166a0d5827c68282761e72b3a1e5973cd269238efd967ce1e3be6477260897e218a47535de14227090f24468d75124c5e611584521244f5727f8f55254c99a211895125ccb3e0618971456ce1e4568f7921ac0c62258869803c69a1a18d8a3815f6b0ec8b923aa8b762cf52c70d3839e50ea1ad4a1c8d2255527f4b1927e36992857c4cbde2f48ca94b1cdb236a92c552fc13632b52c345d97723b152af45d97723de52574b08bd22f991463418d0200c8bea2f7a53e96d81ce76f94be0ff83a64b391ca2da92ae04d925632b92d249c8e967c48ed2455999286a928a4b5800a11aa5597c4c75a97452af76f92ae2b8a2720b082ae0e7928a26289d607b83424ae88464b48fc334987a23f054bf4518be62f48d0294fa5b676f8d0607392c22f7803e48191f62af94be31c8c7e495813614c852e89c82ae16084ba16a87d176fc9de96754bf48191464838f2a2d38bd22f98d0696d8d0207392c21fb87f652f894626289d62e691fe43c911a35c8d2648454bf481a5b694f8bde2f4803e2c189324b5a59e0b091f604d89c24958cae12d9fb27da84d27c452c32f48be64518d063408bea2f7a53e96d81ce4b08b6e24c8e069678ca652f9dbe483920a47d920248189c2369a00d4b0e5b694f87ee1fd894626289de52fa1ee76f920e48291f648092063caa50a5ff90ee0b9a32e4b05dbf2f48bde3298be62fa83fe4b292ae4728aca76f61ef1fb8bea2f48ad62929cce0c88e0976fd2ce2da92ca2fa8bd238192be3699dbe0f083ca83fca2287b8ec94b0d1f6480a0fe2ac8aca4b043870e18aa996ede2278b861278264db34d898590bcd2649e514796f87f61fca53e96da4da04e8136495a5ba3c194be45192064b292ae4b483a62b28e1e49ca5ce4a2834688387a244d8fb666483de3c081ee3468d2690b65cf1eda4df1de87d1451e5be96da53e936813a96e94be3c1813649580e20ff920a47d921245186f21b991e2479878e692514738789c22b083fe85a9136451914a6648cb643da1fe2e691fe2ba8b4a3be91fa0f691de275821e77864db96ea5da936a53e973a5b68cea5be0118bde2f4803e0f58ca62b7a59e27689de93782ae094a5d61fb80320128bd211b833a1488b7273385aa3b987d1976e4da94fa5ce96da33a96f87ee00c804a2f78bd200f87921f48ca62b7a3d296789de1eb84ba14884460ce8b727338d9a49c83fe48291e647891fa95cce221b7a4d32d2a4d1936e53e973a5b68ce80320128bde00f852e936879295c87d20ce8ad60e783561eb84b9936d25e0ff91d952fe4da0ff94be48265cf00f8bde94fa5be972a5ce12d8bd232a925600c9cbe11aa5d71e3a5d31eb87d1495d2560ff91d1973c03201283561ed838e0e787d22b5878e0ce65cb47783fe49c5ce77399ea1971c7ee1fc8ade23065c3918a06d96fcf3296ec77a1f965b796d83fe0fe919d96dd206102918d96cc3fe463653f94fa5af)))) (q (q (q (ReplayFast.packedGroup 6 0x97686b63c08e9e3a68dae02da592312a14d445e1be0ff8b4a2b0a759438e3162e64b8b2e290e26369972208a18a63b87fe5738aca21b8e3e3d089b6445a33a04b82e620ca3f243090a21e09fd6800c3ca242511731d8e3e3d0886e32ca00220ca3560c69dc20f09e49438cb8a458997220890e20ff8aca2d289b22e690ee4238136038a18a57287fe445888d438d972208a18a0e383fe43851173209505438c2e6570a34e5724b8b65c88228628b8a0e990e204e8ade8da98f69d298da63b99066288b662ad87a20d1a75244d90b6445a20e5eca33a04ba1ba0b9a5fa29198e61fe8996349a46231c8d719d4cfb666483de3c081ee3468d2634f98e59d2c3fe2e262d33d3a2d2013620f31ea20d9b3c34a0c38391438e76e2e2d972208a18a2e2a6ce27e8ab657095ce56f8b5626e813a2b7a4a68da90e643a90ee566999281990d20d18e224328842438a20e54195da04b87a23c0a5fa9c0cd2657150e32b7813a2ad8c7243888c28ce87fa0b98a459b3e18a57241e705e81e59a6c13e3b266077428a562b3a0f5910cc22858578f5e394461bc94815e3c6f61be978d8e2c786910631b98382ad3b5c09a3b54a7f29fa3198deca4a8a59d0945cce1e45c63470138f4e05e8b3e06182b18cdd1362baa69988ec30e9815bb70ab82c2276825145bc13a45b5a5b15285b9028cade0c780a145bc3526ed515b179a701433c4d64174f5307ba0553b2c9de9bd4cb732d90f1208c8226969901208cb8a208915a27e8da62ad997245ba33688e98a20d18e223b289d627798e6633884631d90cd3b2cab63698b5a3d498ce31d8ec93d4cab63698b5a04e8ade3d4623b65ca3364568da645ba63a6338c762ada23a44e8e5238799058cdc3fe45b623b81997726418e968664f533d48c72394838e44e82e68d161bf98e997145bc82265c915a2ad8b5a573916e56f89c285097fe8cd90ed45bcab63698b5a2e289de04e8ade45b959a0d18e223d48c7286ea38a2a8a2393b2ce5244ea0665dca1be0f18ec9456d97245698ee8d8c3fe572515b2088e3e8dea3622da915a9db8aca9b383fe61f98a236a875e1b78e221b166cf38f8f469d2810a32c83fe9d497467f0515b8d88b6a38f88228de8ad6871a5ea9db8aca0ff987e5ec8daa1d786f245699058d8ce3e208a37a2b595ce2b08b4e9dc90ee434908e9b3959a38895be31d89c2859a3621b78322560637b277a3799b3cad6871a5ea560950636aa6cd9dccb9a850898a56fa37b1cb831e0c8a3799dbc3fe633637b2b58b6e27f872e205813a8de831222e8a924d7817a238a2d988cc4469c850e331e9505395c6f288c48239d2882239594a663698ee369a23e633813a0e382e643899059d8d8ce98ec35686e661f86e98cd455c1960f44e57458a74a2088e560ff95ca455813a26e97fe0b9838d458c3fe57051572d38ac2572a63a56f4e5751393ed208e74a208a76252995ce61f8ad61d78daa98791564589992434a6ce5eca5ea39598a19dac5c69d9c0ce12d67632088ac20ff8b4e570958236a89ba2e690ea5dca3a6576675f89b804d208e75e51383fe87198a220891366648e5786a9905296c99663948239d7944e0c883fe636a74a871a75204297b2628a60631e929a2b58b6a0e98b8a8d0a20e39598ce2968d9a04ea5e2294a1f2208804e6418e9686a917642688d263989da8a4675f9d295ce4fb95c22b08b4e042a1c69d6c9ba541959a2e6a22331e8e221b9a2219d5cc223079ccd9d4d4a6628810a1b997b19d3c99e87f674b10183f65736747983858d9d0c3fe560673f320a5759cec3fe56f67370d183dd9bfc6f29bf66878a990769a162db2778816251604b034a049377cdde8b6673302e804d9cbc1220e363432b2a3419cac05a10f55ff58695ee1ff95fd981c3b69816727013a60e08082ad0fcc3f2251672304d839e9c7c53214883528f3412f04ba71b0c6838d9c5c92e8d56713043a60e0ae670f2f4804d9c2cbfe11053db4f784464f667031efa7019c1c17a23b67031dfa441028c82244ca47292580a18d4c1960ae498f263a3519a1cb5a9a166ff3208e559bec8162b3935e04588b99bdc1ce0b066f305b82c18ded7da307a3798facac28fa616b35c91674469165221cc762b290d22218a6a85a623f26da23d9bbe31e23066cf1bca6cd88fcb561ff8c7688f66eb0d48859241d0b6430999242889063be66e738ea26988fcaca88f65fb21489da97e66e30d598a18e2cab68e266df3fb8f7d882e20a163623f28690c28198cb644ea23d9b3cc7a3954ce733988ed4d7c7f24d7586f1bd86ea61b661b121a6198c0cea69b34e633708f69221d0d24238e628c088859b6c4861484a672999099240c8d226589019b5cc0e329600f1a68c1e80366d33698ecd34fc9da34f66cf3bc8dd681066cb31c8c7663389da2b388529b1c13e23166c30b089660ab637f2f1a37d9afdfa21939ea5786de1a7a59f7e18a9e299aecbd22fa8e0999dcbc699d66b79068ca59acc52214e8531) (ReplayFast.packedGroup 6 0x88c55ab53a813a498838e81b83520d290a62b7a5ea0ab95ba58f95aa14885aa3cd87e158fc13a2b7963d56ec13a0aba06e0d4834a429838e2b7a5ea1e487d256e963f88c9bb600a833956ec5aa14895ab11195a31128339544cd2625654eb498813a3b29f1286e834e0d283520d5a60e0ab82c207b898a27695f6544a78a1e494ea0ff97225cb973e2ab9c7e2e690e642aa44a349975553ad4ea58c55133cb8ac204e8eca4989f1286e83520d2a60e57d82c2276898a0ab83560d38b9a43990ea43b90aa81990d256a95120ff9cfe07b95a288396da5b5a44a34996ed568d63e8d6963a0c6a46d544cac254494ca88394d5544c1ee54495a6568a44a34995b9544cac2388a20e54455ab2b096460ff951688395a9591d64688396dd57dcb462d28b5257d560f0c084b631688c157ec18299154eb3c795b257e960e53a87a23898b4a23489ba63dcd2693f52b304e8caa970526304e8eca2b792b27c4810a97a92629e252776dd841d498c7ee1e48b721f49cce36687ae49c926249e9276499926e1b78e1e93452b304ea26e4ac98f698359332d98b6a64c63e72b0a3e59e1e786547678f852846a30688c14acd2b29e2c7769a352b304e82c227682ae89b89fe2dc80a291ba06e0e390a62a68352094a50e06192b19e1c3fe5f2551354483fe54955133c687a20ff9512868950d9e0c53214980c212e50db84c83064368bb2177670f82fa10e11e43e79c383e53f5cac231da1423f58e519c3c39e0e580ba01fa50d9a7e70e11a6623020a4173068469876ca0a27f8339353e1da7dc8d4e7db61db3578d528045fa32b5831e9885f8b1a0a69d7e0cad687644931ea8491279c4d22795eb75f7a4165955e8f7ad9e8e7e286367e05eb79e09eb61849fa19e0c60e1879ea59dfc216873495b42a9992256677b2b88e819ddc0620f381a1951c4f295140b302c847d9dcde727a884da7965dff77f86327a9638f198a38d1adce261ad676f1dd87d1450c9d24505e537949fca1909ed93bec2d60ca4af327f8a063854a6f0d3a29d256c95e2568a6a8b5424f0938efa45e918229b8fc62bc83dd093cafe2bb824e0f767630d383ed9a0d58261f83fe5ac65f721f880978bc25684a89ca6335e2b78a9e2e1949dfd74ccb723799d31878e1e20ea92c5905c3fe54a6167859868d209cdee2b488258c9caae90561070eda105631caae6314e3738da325648cac264865e3247a6818fccab28fc63a70a7a5f58e4cade978435b0ea83593f0cf0a8e9442b0d18fc1007c42a00761932dca391351cd4686464f73c7a4f58fecab68fe63832e1a381336cab2336675b3228e799d4c66e9d2cd8a38567433c793a99cfcc8a21588b59b8cd2e26166cb30b8e15991e67e163663338b8e89976c04a00c8335973cd265ea65773228e89918c70e1b463f73078e158efceae3ac8c9a81e8e2e3a163bb3b1863e3b45ddf3a58ed1759dd660a09ddd8d8ca0a28186058d5cf0229aa5cd8d2c55e06463473c7990d8c3cf1e3ca9911854d90e3c49909652cf2a3c79949212c9c221256633cc9661744cad2744586f2aba151525d86e52086de52562ff30984463426283276a63188fc7fe8a061cb238819186cca028ef61678ee8685854cd9a905614f82ea54584ac9c2273938d3decb4e3de610717ea5fd7fec21e275897f236897d631cb462864a4b2e3a1c920ac82a292422b08aa6454d2c5ba171849e34a8bed4a5c8da274a36d4a4cbee81ea129435c9d68d250af1bc8db28618fd6854482391b82ad02dc82202d8cfe44f4b8b86c8a21240e0668c3484b26998c502dc90263680b621289022e2987e63b909f36ca23d36bca8e0d4a105212c902636890202d8aca21b90ae208997236b8ad62dc8e3e4a4929657398a22d98c7626d834638886de397888644d917a42790366418f421e891729768f021ad8af63a78e9a213884a20090d63faa59212f8cb27f050af24098da20899722b580b697a890221b8e3e32c83562b58b7227f929a5ec99063d08c8226d90ae72098e64588eaa3bc913e3758912810916f2178aa9458c78644f4daf862987d240d16236b890202da63e8d8511732086f239749034588ac22d280b626c8b9a36b890243b83fe434959a38886de8594daf2e2a741240d1622d2997202d8ad697a8b8a9d0934a38789b224086f295d49032b08b9a43b90d29cf8e5d02dcb8a65c80b663698ce641987e573813a2b78e1e24098ee2ad82fa8fd86de9b8839d240c0b663695ce2d983a66418e1e65c98ce2b7813a2e2987e4a6882238f83d627f8b7289ba1e60288dae62883461b787a23aa8f429d4913642589022979116853a1be6398b8e276a3467fe916e1f261bf349a2fe824614f04e929a26289966398b8e8d198f70d4a1b9445d7b211a9d1e8e59ea9240c6de2dca20e8dd8e5e5ec8d9a9b29cce63987fa2404daf65ca76202de73a458a1be2e2911612f83fe2d298f62b089ba2e690e643b903666490d2576959a56091ee47a83461e886de5f4a376)) (q (ReplayFast.packedGroup 6 0x946920d47fceaa47f528f2b48e32985523f37da5b946ed1ba4a351ff2e483b286c51bb47f92ba0ff841248fa19646e65bb2b5a83118ade2296e861618a9ea5988c51e98868432ca8b1e2aa622f2afa22da0fccd69535af36bc970d644d91285499415f3cf2e5f3683b2dc9ccd644d9123c999059cac6469ca675330ba751a0ddcf6a08c27672b632719ea651869cf0a86961c30c8a1c1442cdb68c944231088c4a4425eef13a9eed8f3c5228f38531823c4ba823681f896952929acd2629a495b2698d26256653330fa70d923e81e0fea821607c8462678d26923a531554c4c67d35473607955251c68330c88a5159ee66217e9335554e81a59e955260763fb36c8e221b7a3f9a0bc3229ee62f31ed97dd299ce963878996234a2de349a2f22999175a0ac34e80f682708ea255a08c4024f764979258705a07d3020fd92e58e3e1028e36453282a451a02c8b227c582744f98261dea809a06e19644f68178659671a04c3fa4db680f1dc87e5a02cf067bdc7e644f5ee71eb87e119ccd8a19c5827609981e3c398217a7c3520e75e7b1ed81e9798de627d29ef61309e9d798dee679e84d27985ee713184ea7b958273ca8f1e60967fb1ec87e171fc77a71f51073a8910690c5c679fe9c65a01c40a4c064ab04ea1ba761838e0d2a4a9828c05e828573f9fe973d7becad23a25edf7be84f27b768032ac8a219ffe6be7375a4716b9a459fec3fe70655530ff95519fde0ba10767f33038d059fbc92e8a167eb305a2f503ec37203e67e72b59ccd496c07249650db0b190d99f8e1324485b870b19b859f7c0868dc67db38a86059f5c67a1c167d304d83a184fc35684f67cf3468f018e7cada38ca39d3f8cc0a2038fe2107649f027a49d9f2e2aa2aa67c738c8ae289d8e8e3a062d704d82ad256c95a8615b0b6e59b921a99b09254e2d625467c30bc8a459efc9fe750a51a0268ebe8dc62cb0ec8b3d1cec73a8b267bb37d9d119edc7c60fb67b301e814a00d81d99ebcb722cf67ab2b8a1e19e9ce2e38aa0419becae24b165f71d0874e8b6c3b694b5bb79068cad206c34e50e9bb686b42d72b6a245072c1ca2cd8b16277872e8b69b760b58efa06fa6fa87441cb2cd8b16277881a07289457e2c9661d1535b30b9f894d5d35a3c79355828cbfa97d600709fa599150e132839a0a22eb8541753dd4e807887e80167a33038d01875cdb2875679f050a06d9e6c34a0c394f59e5c58e44f5c5b36c86f6875573f5049c5a53356bb5cf96b95d4d73e5b056bb5ae96c55d0c186091573f5d0975236d973d5d0cdaa36c9741833e0ce06c679309a825e72656bb36996b99c1c35244458f39c18b3d621d88664298f236d98819cacc069ca678772a827e7554d1724d8d1536bc34a36b48a7314a41a229883a2b48cb1849ccae32a8e32849676f8928e890ebc3ae0f866bf13d84de7975e2b3c39861437de2a437a6bd7a1c6527a146271899e8d7dfdf7e18686467a25f7f7a5862e7df67630fd947d995cf4e9954cdb1ff8cd93bdcae28e74a6b42a99928248a6a3bd539b3c78e1e3f5533738c86c94c5c77269252f34e693164bca1964cd66633f9a27201f833993fcbc6316a4473858e858d5c7b61f8531791193158d1c3b28d14c9b1118c9a14963471f18d410f9c3e69d857eb38c97e94f0c0da12c53374cd93c20ff93158cdcd26269895b25690e5785cef239f8e823148ea5784c6127e95d870d4811e81b4e532b08e1e3c78c763f5a3363944f5f3d7900944cd1328de4df337c9d7f3038e7d074ce963c38ef5070c1c2074804d159c7ae159483f20f8541295e6622959d0a24f8ace8bd5d738c399063c399016cdcc1620e507b285925a41e8dbd56ed5ba3cb8f16641533331683030c084b60358aa9092c24a4cc9b364c253330fe83fe4e7424b536824a4cc5d6f15c9a8575add6a75f83c20f19d861309d8d75add6e75a83ca7805d6f75b83ca78584c27845d6f75c84c275b5d7f0f083c675f62bf35f85dd88ccc06196806e10f5277017927603f60b305aa0b207c8f9640261bf2ff843d436c6a643661a3131843d4d7cade4d7804e04788b9593d64e5f25f131e8915d593d64e5148412547564f9e1964e86597b5789d99242a8d2625683da8d55bdf0d3839e4b19bb70a983aa0f85ba30d4820a0f85b7704e8ade2db88161cb89de02888ba0c4935e06fa2bd5cbc996868572315f9ba15b7d6de190862a7e156df78c861278942ff0b182fd5b5c4ca13b9eed591d4226f794a558fdd2e21f9fd5215c856230467319ca02d57ecada27c4e0b3048e6638255bb8d198fd56ac02a57e55a3265a1bd429d26242952b399d8f49498c7ae9db50a704ea06e0d283525689f1298382ae429838e4988eca6ed802a05f81820ce878a5e0858e19a845e91092b299d8eda1d455a304e838e81b83560d292622b795aa88c95a29c855ab49895aa56ea78956ac13a0e3926281b834a071833a1e2a5d153ad26204e8ade53aa5ea81b838e0d295aa071833a1e2a5d2) (ReplayFast.packedGroup 6 0x4a8a55e780864678e46271899f7e7a346271899e854a8d0de957863618f9e09417ccc2417a10e15152731cda5a549ac28603f521f0b6832d482d4a64e7840e57351df21d91c5465d26a465a5ca48751974659272074821a1ec83ee477834e482519749c919610591dd4a1c16e56a4fd73cb8fd52adc9b62ad51c701d91c549fc5b67e24fe301d8fe149ecaba9f0526f2d29e21499c57285b525b13da72918cc6326e1524f332a7f108fc29e08f524b300925948ecf0a8b34e0b3608e0948dcb5264c52333cc9d31339e4da074418f0638ce5209cb6e2095227165a15a2f5a54d458c77a458520797aa7212adcab688f4b8b2ad8b89445cad686444ab2b29115128c4a212a4f7b3c48f79480cc5a1469e7a66751fb38b8c5a95851f72f18bda38b8c8e7be8e15474c49e1b44e373ab8e35471cc0a915841d470cae23d151bf00380065e4a02946ec5b295b4fff3308ffe80c4e437aa9ea23909ea520acb6e20a51b739b91af46d91ae9dc84d21389e7d46dd1b67b784ea13e9ee946dde5a795850679951af13084ce55451ab389a4f5469cade04c8391468c4c209d85ce406a0ba3fb919f80a8b9e02c4f5b0f08f59463d70a5bf8da65c1518b65c9ad9438cbce8934a671ec821a919462b0ce804e0d490f9074c62a46281d20ff9299074c62a46283a643881d238f91ba463919e0ff92ce4b492822da8e961d78a65467c1d24388e3e1dca68d463e53e18a518b48190e247c920e46291ba18a81d238fa5b694f918e42991d9463cf2647e8ac299690e666490aa47183da8a99211462c62a94f90e247c920e4818b4e0748f2638f91ba00c804a011803e81aa5f2369918a76f91f6266a5125ff90ee0b990d247787ae1f4a33a1dc91d29bf91e1462e5b618a50e318a914668892993b3c0b6092462b18a90e24709206463840e3b3919d438d18e865929a18ad18e46aa19618a4e072bda19918ac7b20748e3e8188a8246887b291990e2443a4de011803e09181d24a78bea38f8bd238180320128606976926211b862a92491ad438c7b291981ee46281d238f91b6438a7fa0748e3e3cd50e30ec87ba46991ba1fd8a027da95f690b90e146de0622a087b2468d1b24a791a1462c1d238f87b246291be4a791b546fc7b244383b24a78bea012860649f8eaa1de874946dd1b22b391a1462c1d24628e3e46c8ace48591a31fb8032012832a9ae8a51462d1a607491ba46291a21049201468d10e2d184124798e221ba89a68fa518b0748e3e1fb87f22f791a246da0622a0841646289de22e88b604f8f4946dd1a246f91a60748ac246e91b699690ea8199cfe46b92171dc91cf1ec87d146ad1aa46351c747d928647e51b32dc91fd46ad1f249a8412a0a91b1438c1d22b091aa4aa90e146ad1ba4aaa44a25788464a951a70748e3e93b81d23c68f263c1a46a4b6511b1eb929d43cd0f24468d71463d1ce46e924626981d29358ac22d48b9a439999242a8e3e979841248c91a6494981e48d94ea48641d3074929a497926249c4ecf4a683b21ee9271074d18e3b381d20ec92a21ee9279074c1d24638ece47191ba4af89922d288d246a921638998f5485d10e896926546ac79e2648b4a896a46630e91aa07b8ac62e6951243951c7896926d3b3c1d23b391c648583fe47e52173b381d247192166885223439a185485d1c648583fe484521746e8b8245183fe48351c746e923a48c92522e0a846493519314184fa730518f97983d6463919210684162c191b1464e196463841a77f518f4669192865918d2e0cb4a2348e9694041d33b391c60748b82464e5b24644b83074804600f8b8246351c7102841a10591a22c1d1ce86591f1254ce263498951074c1d247192164889a224b58b060d58ae209587ee00c804a0118bd21eaa36a97a97ea99892fe11a9cce9568e6e1f852230ff91c5485e5ae471d24a4afa61607491ba47391c62b89dbe89ca5ea48d80e24858abe266a51243b908e31fa1fd471c41246941d34af91ba00c804a011803e98581d248889a6484a5ee1e88e264898e960cf8abe4715227483914668852230ff81d398592be49291ba00c804a011803e47392524898e2648c922234981d246090f6104a1424699dbe48d522349491ce46e87ee00c8be60128bde49392429468f322dd966234c92220ce8d260be9e4d4b2cb6e95f52bf2fa8bd22f992b72f791c9492e25a49291dd4a7c7721f4524b49aa196482c41246a51c747d8ac676f91a13b3cece492920a4b284124a7a1964714ecf96592c92e0ca6ea0a8245299d2ce9358b828b78a6645d92b65dca06a3b38da64af57cf3c597cd263c2328c5898d81acb6e87b5e232aba06977fc416468462b18a9e22186862e77f518f462841246365e796d924646484164735e877a3a5e67a19f7d979de8e18f9f7d490c7ee00c804a011803e490a51a9796617a0c92062da8b5e98568332d3a831a11cbe62f48f3296a8d09a0ccb522d192b9985c7ee4b3a51a4af52bb1fb8032012804600fa5f2))) (q (q (ReplayFast.packedGroup 6 0x10f948a2a28a8e19a9b521f483ca4809b021b399f51a0db564af80526ab948a6d29b721418d161a08fa5345db4a6d59b721418d164afc7026d699ca52280526ab8a8a29c8446144851e6d59b724af9a5e0f3944219b9b823a18e4a55354436c09b562a28a8e6d486ce1a995314afdb726c09b560149aae2a28a8e29c868219a9b823a19b521b38e4a1a997f51c0d48a0149aae2a38a721c084525e4839e4af4703672996e0159b4a0a0948a0149aae56a9b5614097921a0866a6e09b523e99b4a14080526ab845e182966238f84366de94426c08c5a6d285025988e3e35f8cae21b981e3d9904203f8702029869e6c3581f0c1a0de03f97ff3dc901e173579365b9b4a6d585026d699ca52280526ab8a8e29c9a5e0e683ce0df93d9510db4a510a132433544302b9b4a140860a0149aae3d9904203d87020df86a65109a5d598db4a95496626de9b0285e90cd598cc5a32a55ab6d290ba1409b5510fd48a0149aae10f845a44f443f27f8a0a10f832e10f9b5a6729a5e0f39aea6d5443f6d699ca56a9a5e0f39b4a52280526ab89fe2a38a726d5839a44f95ca111845e54185061349b726c0a5163169b6210f8a166de8caa6e08e6e3569b8956ad48a0149aae554cb2e2ca9829522c0526ab89fe2828a8e29c955252289fe28280820ce55536d68a0a2818b2a2cb8752181874e1ea95526729b56697863a0f39581554c0529009aad524ca8e29c839d24bc9fe2a18a7223088c624ba31d522c0960cdc39e0cd545b21ba0ed510c66a6d452bf27f8a0a0cb51a330f80b1424c3c66d6504b021a4413c2c86e0554eef0a480fd10dcc4e10f40530149b5510bc9fe4af40773c2a15263f40530149b026d284ea10b80763f4901610d85cd10fca062808c0e82944376d2843668982920a2996e53a99c910dc256098826e09e99ca65b9b6a01e80c21469b1901ddb4a13a8eee01d843110bdb4a13a8eee6dc8bfe10d8fd2405904a65b807610b94ea6898276173442f6d284ea3bb843e6d68bfe10d8fde3e1842e2808a0a672858e0a283ca6b09302068815e044407727f80760199b625d799c9412db726d284ea10f842e27f80e214c90ba46892be1634fa76e08a8a29c9b723a18e4a5934d176729a5e97183c2961443f3bb9b4a13a843e42499c91e2cfd240585cd1c2cc6284e443f6d284ea3e98a8e29c8d1665b839e0e0829210f94461e290b910fd96e6d284ea10b85320149b02316805a3bb89fe5d78c0e6d88c0a10f8fda3f7904a3dc870a0418e3e7364d176d284ea3e980526c080c253a9a2609d94421469b723598d6a6e29b6a3ba8d15510ca0228290ba1e2a60e4d352bf21b887e2209b629c59b69468c05a3bb84ea10c8fde3dc80526c08d523fc9b7a46e9a253fcc0aa09b80fd3e9cfa6697837a3e9a5c63bb80526c091a265b9b4a13a9442146806e3fc51a33e99a5e3bb80526c08a0628089fe2a38a7203884f60df839a510948a01b9b8288c8a163f79b623dc8ff23168c166d291a22fb99ca0a08106516886e33ba6a5468c9fe0249b369fb886e6da82960414ff36e08a8a29c9b723a18e4a5244fa727f83322a38a72282833a01f839d3bbc60a18d86466d68ed701b9b8114fc08a876406f3bb92bd014c05201b86361849b5a1c39b5101bc4c627f806e3f78f7214f8c0a3018bfe6d89b826dc975e94599ca65b806602b827e03f80f621b837e3b59a5d19fc93627c453f01b8fde3dc853e6d8807619f99ca3fc94ea65b80ae3e982926d24ff301b853e6d8807668991a26d24fa7131a59919fc05201b8fce0c1853e6d880763fc8fda3e9867e415a15d4b4cb2a2cb875119fdb5a4b49b821c39b5219f9a5e0de83c20bf467f01f867e87652d36d6870e85f9b5149ac37a0f08a160c24ff301b853e6d880763f78f721318ff265b48332c989fe2c2883114fcfde3dc847667289fe14f926a65b88a224aa2b549ac0661318ff302ba00514fc47667280661319b6a14f8086026996e69780ae0a192d114fdb6a6728fde3dc853e3fc9b7120cc3f220c4ff335a9b4914fc9fe9459b3665b886e02b926911dc9fe5d7406f131843613189fe01b4053131847227f8a8a2a386d214f84763fa8fd2014806f3029b625d7a56a672405311d8ff24128fea3f48a8a2a384721b4853e6d786aa13189fe282a1a2014806e69786fe0dc832d11dca8a2a384721b4853e6d786aa13189fe11d83063f3955289f84826dc8b9e86880760169b62945996d554c4c627f800202ba1a286f996e3029b729459b6114fc60a184a3626d444776d786aa131847a5549b5a6d786aa1318bb214f9b52177801211d453f30f9b726d7853e6de8a8a2a384721b48a0628286061e0877e49355532cb8b2a1d6874d53ac07a2808a0a05ba7314bfda7a0df99894b6da660df997529dca7229d52d3132805a190837e6dfa1a14afcc1e2bc52ab2f18bca34d4f0b38f99123c68f0a64052a70b9a3f14a8d2a226f89ba4ec52a34eb89ce646496f2e38a8625b8b3d437d0de) (ReplayFast.packedGroup 6 0x4b6a0c1039c436300806a1fa81661828c1a10989f61609b9e6549bba330801e19a9b9235f8546400902a832912682a85e230d8c4631082ca0b38caa32b8e3e21b8dba36f880a3b08eba284846d007db966e789fe2a38a720e69a664b68a160f393f9004c00201c8c021fa816627f8a8e29c843600484be145844600780e60b98a160e6837a51940e714584be000816603986766a5995a4179a55039c51612f800205983363309a0640380e6656996619a842235f997d039c1660a0a58d007d982707905e6c5401310d800201c8c0201a87ea059860a306842627f8a0a039801e6609a727078282025866a3309a066f4900235f902a3dba0aa1788c360048cae21b80fa0cb401f01c800210d80e610f816600783be0a0847619aa58e6a5447701c843600080e610f92d10efcb2e2ca982a656401f10d8c0201a81661828c1a27d8502134994e668995a659998a3309a0619a8c5a400900e401997e32a902a83291264158d7e32b8e3e36e8762178801e36f886e3b08eba0ef82ca3118c42284880a11bc8f62c0443f19d858269c995a14090b9039c06a1fa816627f8a8e29c82e6285839a10f865e160946642e837a10999826f49c1e03982c63d79a0510fc2e6182876e29c8a8e0e689fe6fe998a4bf850251240733008002059860a020851e10f843601c8a1611b847623c88fa14f9c4270d9a0622ca42272d900238fa6764498eb6371453f285806a000816627f83ce14f9066492886e15fa7763df8f763e8a0e6681926a707457f095814e6c1956914fc1663e28f5911dc06a059881241b90668398f8a68181b20f39c4111bca16366806a6e783ce11ba0ce204446f31c89fe2a28a7223e88fe6ec88b290895e63a08f0635d961501cc43610f851e30087ea0008166109807223c88fa11b9bba6999bb2330866a22c9b9272d8d7e30da136151446f1478002059842611b8cc2681900211d9a7a70d866a22c9bd672d8d7e30da0a911dc0020599a0640190561478082182847619a9a8a22c9cb61d9a67511dc00205981962cb8b262808a0a2a28a8e11d8c5a03081ea667804e1b285aa064447768190023fb900e330842611d8bb235f9bd26c49be213488b28f5847e09580a6053447782a842230d9b2a22c9cb511bc4360cdcb2e2ca982a6a5407310d851e0208c02000807201a81666a59a663308546400900a8328f8620281aa21b8256098814e02e9a1101cc43e5544053306a111000c0526ab80020cd807210fc5826a140730149aae000833611b9b8201c843e6d89b726d289fe2a28a726d58e861418e4a14f847619d9a5e28592f25f181360de94b114fc0523099aad11dc0526ab80020cd808282b446f28189fe2a28a7230b867a11b407301c99ca0a29b4911bce163848ee63a240730cd9b4a53a9a2611b827601c446f0149aae0cd8082000857e9f59b8210f9b626dc89fe2a28a7214f9a5e6d58e86285864a392989501cc0526ab8336020800215fa7d66e09b7210f9b622fe89fe18286761979b566979b523928a1601c8d7e4bc907a0aa88766da443f6dc80526ab833602080026d289fe2a28a8e29ca0ee30c88a26da846e15f94ea8eb84669f59a26197851204f9b823a1827a10f446f27f80526aba0ee0cd88a26da8c326dc80820009b4a2a28a8e29c99ca0a3858289084669f5865e144813e6e08e8610fdb566d486ce6c08e4a1a993890cddb5611b80526ab80020cd8582890433765b846e10f9b720149aae0008336697837e29c8a8e0e68a866d888c221f94861928ed511bc43e6dc996e0149aae0008336697837e29c8a8e0e69b4a1408a8a19e9b823a18e4a514844651b443f65b80526ab80020cd9a5e0df8a722a3839a6d285022818a0227f8c1a10f99ca11b8516316944a2fb847619e9b822859b62120e31e33ba0c511dc0020149aae160a0e90cdc9fe2828a8e29c809619d833511bdb0202b80566d2828214080020df80f63d9846e11d9b5218590d911dca062828a8a2a3a462181446f6d2850200080526ab860a19790da6d4443f0149aae306996e0008a8a2a38a72023857e5c8846e40885161979a5e0e69b021b39b5210bc37e1a9945d000c0526ab948a55480010c2c8f28c7400369780526ab843e52289fe2a38a726d5800219b9b820c2842e11d9b622858c02161a0b6120839a519448312f843e522860a0149aae53a9a861449a266dc9b0239291a29f88dc511dc47610f430b6e09b560de843e0149aae27f975e6d88a1642480723ad948a182830a3ea906620488f29994003697800210bc37a6d540031c084be1a09a5e6d482c66d5948a182842e6c086a61bf9042411a1320c18f9e17782fe2ec8002120442f1c0868210f80526ab8a8e29c8512145996e0e6892e6dc842e4fc47030149aae82d843d1a0d092697443f1c0843e6d29b561a08d161349b0248087d1345c70227f86829459b624af99ca5229b5a0149aae2cb8b2a3459a5e0f3951628599fe6e04d170149aae6d699ca1c092be6d58682)) (q (ReplayFast.packedGroup 6 0x280a3b501cc52646b90b9007c77244f401303e80a601c8012182801e19782ca0ba8a721998a8a10d8e86332865e059860a2818a021109af66b9837e35985063929afa3ba832e0c18c6234e8bee6858c22098a3d68639ad62ee901a285912636f43076b38a8a2a386d21499aa61aa97a50bac16669482ce008e58a3f3401f03e80720048a8a29c801e69e802219b9a9a10d8e866a3850639282ea111964d0bac3ca55340230048536065869a16398260089a9d007c19603e801214d860a007869a163830660982ce3f690568469c4a008ccca3078ee2341401f03e80a601c80122818a0227f866e00784461178cca10d8bee31880220f3830a71e9b32134951628582ea715430b141a5c6961402329c8a8a3a189fe711830a70e9c323928506939401f01c866e03e80a6004853627f8a8a29c8022711830a70c8a160078e8670e8e4a605430b27f82eb24aa31d008c16614d842600881d71f4913d008c9fe0f3954647580620658b2e2c98a02282927e0a2a5c6064a7764c093de3df82ae0ba808207580210c1c19614d9ac616383ce97193d503ec07203e83061979abd0c1da72182876e6fe40fb0198012059860a10d9a7203e9c150b2c0660189a51029c072029865e004816618284360c280620c182ca718430710d816627f8a8629c828e35a9ae670582ce3f78f8606a88f223e830671543bf1419abd0dfcbfe2fd9af50cbc7ce3ce430b0c29a89029c0120299a8a10d830b35a9a8d0c1e4429a8808623140a701c8012059860a2a28a7210d80a670d9c620f3830619b9c0e3a19c6a1418e4a5538446547430701882cb6b780fb0b2a709029c01210d846e35a9c3901cc07269b80120299bd6059828a9dd8f8640784366f99bd214185cd029c06205985360299aba0b2860a0b39bd1029c9fe2a28a7219e9bd26fb80a66f6801e2858e866f9850639297c61119815029c06227fa31e83b88f221b80a606a8f7e3db80fa65f85020df810503ec9fe94588a26f98d6a6f840a70a382826f888a265f401301c81660c1801219780a5004c0720598012029dbea0cb9a6d004c30603e816614d860a27f866e114844611684760049a727079b1670880620f39a06400900a3fb8f8643381b266088f214fa31e701401303e830611d860a004876e6a5401303e830611d866e059853627f9a064028f8635480a66959b3e6cc80620f380120c281b1029c0fa0c184760599a0635490023fb8452116844614d860a13490ce963a592095828e029876e6a383be6c69a8911dc66e059853627f9b1e7109c466fe84d211d905e70e998a004a51670c44530c180fa05984526c79c426fe84d211d90ba4179c3a1479989114c0fa059860a1db9a9669c9a5633084d20a2a3d510fdc222859c050c1c1660c19a526bb832f018832d0c1c0fa18280660c18fce0b3845210c4307059a58903ec072059860a03e830669e9a6e6a59a721979a0615f9a510c1c07203e8306059860a10f848217686667219c221759af5176c1667109bfa6b185d7681857f5f882cd120c66e1979c4510fc07203e830614d8a0628089fe10f857e1979c3a316851630680122fb848270c457f01c80fa10f8062059860a0cb81662818a027079aee71c82ce3168fce839854632ea1f510fc0620c1816618284761978d52707843e6bb44773549c410c1c16614d860a6fa9bd6681900282e9bd20b39aba0c18d526f9430719e9bee14580126f6858283140fb0c18c5a11b80fa6a5446f182876d0c1c60a1db875a0599a96681a0e6404807269b85362cb8b2a1d385e611b87ae12e84ae033830511bc07269b85e614d8b2e2ca874e065913e9e5844612b84b669c85aa0309a126568502863407314d8b2e2ca85d201c875a1d444531309b15110c166182843f0b382cb0b28fdd108ca06280a3a90c2c30a6c943371369ae50cbc336681407301c9a7205980620cb82c6018816618285e22ee85460cdc2ca4024073059a58a3dd80720188f5901cc60a05980729628fce0b39a7a694867a0cd902e401a0bd0cdda9a35f860a059a58a404a17e1768f62695869e69f8bb6691830768484be863407301c81661829a9671082c60cd9aee0b38fce83983061518bba1784337018816619e9c8618c832f40c82cb3e18f5901cc16614d860a27f9a06400a0e682e902a40482ca01c9a7a0b39a5219e9a9a004a17e6a09a56945851610f42cf01984ea10c407340aa0ba059842618280620b1863217585e21a786a61a88ba62ef844200880a601c84be6c39b1e6cf867a6a9407386380726859aa66b385aa14e42cb0599a06354900240aa0ba18282ca6a39c3a71e80620b1867a1789ae62e984ea80a42cb18c80fb3549a8d039ca0627f8c123b999d501cc07214584461149b1e9f59b3d01cd0ba6c3845a6c7a3266cf401f3068b2e2ca807200480e61458446007902260a401f6e589fe2a28a8e29c839a0079a664b6865e2859b0a1b39499039c01201c800230680e6119809629c8a8e0e689fe6e59a66) (ReplayFast.packedGroup 5 0x20482c50c2c01200082ea3168c3675b857233582ce2818a0227f90ba327a60283b8336695830a060913e15987d10cdc9fe0f395464f6837a10f42cf004800212f82ce13484d60df85720cd437f0b384c21349abd0cdcf9a660432f0a281b50b3c32e0b39a5612f801200089fe15ca0c66099b266d092661e08ee26c79b4e6cf432f0b39aa613a9b150b3c01200082ce31680e72818a0203942cf0b3832e0ef9ae50cbc4ea13c9c150c1d53255587a253342cf00480020b382eb2818a023358c262fb42cf31682ce140850a70542cf31682ce666850666042cf12f80120008bc602084662808a0a030855601340e7335a1f5029c59a07a4063029806269c40a7018801200080e64d9877e6fe80e60f380a600480024d9877e10d80620b283060b3832e18287620ba90510cbc4c20cd42cf18282ce6a9a0da10c430731884221a642cf12f91ba0cb40e7039875a0f382ce0c180a610d869a1088c620cbdaa613c9b310c1c0a60b280621829a364138f7e0bae0ba95a9abd0b3c06202982ca0b384c218284323f490168639a350b3da164138f7e3fb84366b980fb13691a1039c0e6018877e6fe40e7018801200080e66fe9b161c680f9039c0a6018801200084726fe871a60980721a480e670942c703f945a70c41d7136a6de46840a7004800233880a6018860a69c9c160b39c020759bfa15a871a19e936603e9bd27089a366c582c61ab84da468a0e28af41d70b38012000875a15c81d50b3c0120008ce202980627059a722818a0216887126fe83ce0b384461178bee3189b1613694f90b3c5a254a40a72818a023138c1a2fb40630298012000806215a801d03eca8a2a38305018c0a600480023388a0628080623188bee1158c2e851a4cd018c0a600480023388a0628080622fb84561178c1a03e90b9018c0a6004800218282ce6c79a560ba83ce018905a3e1904e68785724d942cf31380fa30d80a60048002338860a28082ce4d990ba0c280620cb83ce1d8913e41484923fb953227980b21a99a3e1c99a310cbda3a058826202c8fea8bf8dc25f9430b684826285e80b10b3c01215c800103ec4d21419b31029c0120008ce203e869a029842230d8c6214991ae1a18012000860a17987260c282ce6b19a526a99ace0f386aa540430b3f38fda84c90560ba89e670ba11a69f42eb6c7a11a69540fb1df80120008ce22a28a8e0ba871a1a480fa0c1e0d61c486c90bac0120008ce21a1869a179a0d603ec072029ca06))))) (q (ReplayFast.packedGroup 3 0xba8c5a2818a0232683363569af90cdc9fe8038ee21a6430b30389fe6098baa5519afa3418ee23579af66b78a1624a9ad50bacc0e33585766099afa3ba8d050b1c3361118b2e06582c601880120008a862a28a8e0ba8c6ea0f851298083e20a282ae0c293210cdc2ce004800215c90b90c2c2ae92342c700480020ba8c5a75b85722a28a8e0b183361d6830a609866e9809b4266b9c266a79bf21b3842d0cdc2c6004800249980621e09c4a3569c410b1c01200097c223c92660ba8c5a75b82ce01889fe3ba8ee20c29b1e6629a7a7109c460a0805643380ae3fa8ff641c8f72) (ReplayFast.packedGroup 2 0x2c773d84e67d7422f1f1822d007c77e00740e72a28a8e1b2401318282ce0b182ca0048bf210c40635e287a258e40130b180626bb80123549ae5004c2c60189aee69482ce004800233582ea6b183ce0c280e615294f9039da526bb8cd6039830a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,58550957),(4,14524141822477),(5,14315832778760),(6,14317174956040),(7,96949),(8,76830218),(20,16038525750949),(24,6133646838492712),(27,32938752692),(28,31183686820),(29,33887977601),(40,15146926027397),(41,8424893404237449),(44,20217226874383),(45,13213634720287),(55,6977933679333511),(57,28369841842),(62,20217631886863),(65,9293627408785417),(66,14661586334353),(68,6837401410671753),(75,24337789573),(85,13766483845257),(86,32139221164),(93,7189454645172868),(94,8811378329066123),(99,27702433451),(102,32936921749),(105,923708835992394799626),(112,7226151114709638),(114,7508385776350865),(116,105667),(117,18499644968463),(120,27425579149),(121,2309849960703174187652),(122,15828877659785),(129,7296516234747524),(136,6837815472627332),(137,7296517979840132),(138,7296520127323780),(139,3500961523060778116),(140,24206461153357),(143,11978432912009),(146,50412688),(147,310085840419024365858597902),(177,4185964470067024423),(181,8777841881485974),(184,12252775786643),(191,4973807084423358980),(192,2273100658525699920039),(193,12530071666204),(203,9434640984054276),(204,28501422229),(207,605636479971047367548990),(214,41756302),(218,13356179985540),(225,2272956331817456446089),(227,40183944),(232,33460399240),(235,21380013195),(247,10066995192540174),(248,21381065870),(249,7613181492802198),(250,25543128206),(251,25543126158),(252,2032968233056112547972),(263,39209685029),(266,1172812184944463590414),(268,20073077033476),(269,62771923),(270,27425327757),(280,16860476166309),(286,20217230544935),(287,20217226874374),(296,3284542999021292676),(298,6777925770106137129),(334,16036111404687),(336,26737658318351),(337,40024692234),(393,16792832002101),(394,1792582160349298758788),(408,8142874722520726),(412,32931145365),(415,28104007821),(429,5588936221332884502),(432,25549431974),(433,605618015213880818563128),(449,16860476164740),(450,62741671),(459,28642218644),(462,7826077127370411),(464,25550742698),(465,62758062),(474,16178931147930),(482,39338659856),(489,17625670871253),(494,13286388872337),(512,11688164568896585),(513,4547665746532604058),(514,11406618723912196),(515,11406619797654020),(518,7366886725853833),(519,8601096731071148),(520,3500960628496994436),(521,33480354509),(522,14872049166469),(523,15696548434117),(524,7438223057164420),(525,15695473642116),(526,15696547383940),(527,3736558609911311),(530,14183106134609),(533,8178677567555720),(534,8670639898832007),(538,15833180768905),(540,3609218464697575452),(545,1990149329749390343049784),(553,1102446104557389128739972),(559,15970888681608),(562,13839371951271),(567,4511883240118262426),(571,16108059989642),(576,1009266086808154205163923988),(577,825093045384174586555300876),(578,22825623914508),(580,17419230342829),(596,3529349439520732123703),(597,11758256689549838),(598,4512340042358286),(599,11759150178274318),(603,8811239142405263),(604,2310156276534588028047),(605,16383207118022),(606,14321487285390),(607,16383207119502),(608,16383207115918),(609,16383071587470),(611,2309719967764617801),(618,15351332020305),(646,11970670340647492),(647,2310249450929689117),(648,11970670340647444),(649,11970670339852308),(657,11969020535539732),(658,8811239547181722),(659,17418832654996),(660,16796599290004),(661,16797136136333),(662,14182007218765),(665,27833745041),(666,7444458927812550221),(667,41759374),(669,17209454072986),(671,64828040),(685,11548800530551304),(697,14251955397256),(700,17350251357876),(705,26212580380),(710,8213310707406985),(736,8744176229965),(738,1182775522678407211540),(742,12393708111573072),(749,32125832847),(752,7011619336587609122),(782,49888921),(801,16455422279335),(807,8530729728574633),(812,33347178664),(813,181065),(822,1071787896534285455880),(823,17075374771368),(825,51207310),(835,66164908),(846,32132910735),(847,16383071298190),(848,17411574946458),(849,2337826603062436910759),(851,17623379148911),(862,16862759955090),(869,17212950832818),(875,2309849959596811950724),(880,201485),(884,8777776389260469),(887,17212540022453),(888,8918790232984770),(892,34425129653),(897,3511010781703863309853),(898,17350524261044),(899,17350658468020),(902,16383207119558),(909,64087735),(912,4620286970179121188),(916,4476745906688574),(917,2292234984097075741),(918,50675347),(920,137993),(927,34425137384),(931,16867604926632),(937,17419776673986),(943,8811376985606810),(946,14114515919496),(947,13215379550751),(955,4758337853919071236),(957,9024343474786969),(958,12390349482628),(959,13449243308645438),(960,13449243307596862),(962,11565311005257),(978,33347194024),(979,26078940292),(980,27836912143),(981,8670639898856598),(987,203529),(988,207625),(990,13378805574976060),(992,17414668774036),(993,207629),(995,199439),(997,207631),(1000,203541),(1004,213789),(1005,211743),(1008,13378805576296540),(1009,219935),(1010,221983),(1012,201509),(1013,4265433515735113),(1016,5782117830693),(1017,33468265108),(1019,203559),(1020,4758337853920645636),(1022,62740135),(1023,7634449879056),(1033,195425),(1037,211767),(1038,215863),(1042,28507736713),(1043,9432782736202244),(1047,3908425618297865),(1048,33461973652),(1050,13080233319535),(1052,201541),(1053,196437),(1055,196477),(1056,213837),(1058,12389946037892),(1059,215881),(1062,7516303143849202714),(1063,4511926112784949),(1064,217933),(1065,8739562842305169),(1066,211791),(1067,1182774781673063344681),(1068,217935),(1070,45174824),(1071,27019522705),(1073,2310249451334429213),(1074,7444104811786046486),(1075,20218437193225),(1076,215929),(1077,3736206638953336964),(1079,16792828323893),(1080,33349817000),(1084,24275184046160),(1085,220001),(1086,7507623408116362),(1087,11793097599259660),(1088,14041896262276),(1089,9024618095278252),(1090,11971289486223892),(1091,93855),(1092,4439367835568378503),(1093,8918442332754073),(1094,50686639),(1095,4439367835577029255),(1098,17074569463976),(1099,78175787),(1100,3970782161138690185),(1103,98476),(1104,8177645568496324),(1105,34008302111),(1107,17143959761079),(1108,10314247464557060),(1109,5121056503409947668),(1110,24609382061),(1111,2310316863661571127),(1112,129725),(1113,195441),(1114,8599498025885717),(1115,4439684908055109270),(1116,1182883750150548782136),(1122,50412696),(1123,4548368743007840798),(1124,5779596979229192),(1125,100014),(1127,5306509752460910084),(1129,13833189533829),(1130,2292127782255492151),(1131,31182112809),(1132,34013021855),(1133,9059527703480361),(1134,32122162831),(1135,3522153439578635),(1136,17694785372313),(1137,5232362016805),(1138,16661580728449),(1139,50690207),(1140,8671255282409110),(1143,3699935565598757),(1149,4620569624287471785),(1150,17625666899609),(1151,34014856863),(1153,7611804286005905),(1154,25809723488),(1157,50686623),(1159,14592593963652),(1160,28329629755984),(1161,11842745355919),(1164,34022468289),(1165,33876392477),(1166,26267918594670),(1167,17139789556377),(1168,8774330187032606),(1170,22280832846357),(1171,33885639340),(1173,51216927),(1174,20081805642249),(1176,50683565),(1179,4511584128113225),(1180,7826077127376555),(1181,1299467168106156550),(1182,11969020128410137),(1185,6627054722293387),(1187,8776193013542550),(1188,2162420405603339437210),(1189,31998188233),(1191,50691253),(1192,14045654590024),(1193,23384642853449),(1194,62769838),(1195,6904026972940187708),(1196,17350655318184),(1197,16661580187265),(1198,17137354713116),(1200,13484427412301916),(1201,7613177330476177),(1202,17139791923348),(1205,17140997254809),(1207,20438893087),(1208,5569595503295512),(1212,28491950096),(1215,3807662936205324825),(1221,50687669),(1223,250533816963882097383252236420),(1228,2273154701721228365991),(1229,17136699139222),(1234,1144919353498197986989198),(1236,6766965544996893),(1237,11564233281552),(1238,32927468181),(1239,1922089187255280800900),(1240,12393570708109),(1241,32123213455),(1254,4476745906698313),(1263,27686642253),(1264,15832234676391),(1280,33327493240),(1283,50396191),(1291,5569593087376413),(1293,10878111498782),(1294,21380014731),(1295,15347834754185),(1299,25809665565),(1301,23399051361),(1304,15695473642133),(1308,66148476),(1316,55390856),(1317,6767930584920633),(1327,4205462953214157449),(1338,28357499529),(1341,33460399252),(1348,14539958832373262),(1357,25549433510),(1364,7436846110427797),(1384,2310319543990651966),(1390,65110145),(1405,28507685469),(1406,17140329846928),(1407,4547101556921633308),(1411,1995876162727504056454),(1416,12528190827145),(1421,15349994057397),(1423,2364720687567690043964),(1425,13215385853976),(1426,15347841293864),(1427,33330098216),(1438,4493057397053534870),(1442,13217534886429),(1454,2328764795595381860894),(1461,9018623878515209),(1463,9019451219405349),(1483,2310319543990647822),(1487,23126945889),(1488,7261954095783558),(1489,13766475698784),(1492,2328764795595381598750),(1495,55675533),(1496,8812748686321823),(1497,2273154701721233337481),(1498,13081981577898),(1499,1876493624525727752),(1500,213885),(1503,62766766),(1504,34410425005),(1507,6767791535354425),(1510,4494256970687417510),(1520,53565093),(1523,22582456872),(1524,13449243308617247),(1525,14251596992222212),(1526,32805067465),(1528,153381),(1530,17136699140758),(1534,8811378329098891),(1535,35580563472),(1537,17069318951017),(1545,88193),(1546,4510226750408832149),(1547,17144231334569),(1563,23397530905108),(1569,8883532701198453),(1584,24459406944),(1585,23380216818244),(1586,7472856573456980),(1596,1182753896725525078029453),(1605,14183645102673),(1608,28506649177),(1618,17350628012129),(1621,15972892756009),(1623,14037734197265),(1624,29973614633),(1626,15346766516265),(1630,8213794832863369),(1633,15972892217385),(1635,8876923795029533),(1636,211839),(1637,4367733418490417319),(1639,31320526473),(1641,10310947318273028),(1642,16035036089990),(1645,12942795163788),(1647,28105611337),(1649,29968112265),(1651,13215385853968),(1656,8530454180627629),(1658,29976250409),(1659,28105609293),(1665,40026002954),(1670,12530342776457),(1674,12530342776463),(1675,7859056560601129),(1682,50690231),(1686,13080234118286),(1688,26222869601),(1690,25815497757),(1693,15829951401609),(1697,31317904009),(1700,29974153257),(1706,39354914319),(1708,62770382),(1709,16448426692230),(1714,3826102573794101790),(1720,62771935),(1724,25811287069),(1729,16378768200327),(1731,16036109831814),(1734,4204719950711295108),(1736,33347162279),(1739,3754182279005016196),(1742,15349994053293),(1753,13692083013161990),(1755,31064168620),(1757,14664815948433),(1766,16036111405223),(1768,10947106513543),(1769,2301059428327085933749),(1771,5922471102452356),(1773,2153160793249573589142),(1775,45700749),(1777,14179607584389),(1783,7614212821824145),(1794,58556597),(1798,11840176537116),(1814,1182775521026579378708),(1817,45166623),(1821,23126945888),(1823,66421377),(1833,196449),(1837,31333126312),(1838,32139219112),(1839,15965241806889),(1843,16797136956100),(1846,17073763371081),(1848,19498864653),(1849,4185192348241653801),(1851,7754814357316236),(1852,18281157157),(1858,16797136956052),(1860,17143954774676),(1869,17144362944706),(1870,9024618089248923),(1871,14252499099281),(1872,34022468244),(1875,2365478844541708590153),(1881,3752000702277491721),(1882,3392558815444488733),(1883,31317641865),(1884,66158721),(1887,34425137381),(1889,52769415),(1911,13378874565244988),(1921,4185966406041653301),(1924,4618309484540093989),(1925,1211263826925866708993212),(1926,6626916070092853),(1929,14539958832373279),(1930,17340695903840),(1931,26893918737),(1933,6767926818665001),(1936,4619015657713868853),(1940,4620282295109085237),(1944,14315974336553),(1959,29031207047),(1965,45701278),(1977,67207855),(1979,4617535427948334117),(1981,67205292),(1988,2310316863661567519),(2016,16797136153241),(2024,15146913442949),(2033,17624190746680),(2046,16383072362129),(2048,11686719444253213),(2057,14038809516682),(2058,20079519484420),(2059,16654588274325),(2061,13214566068241),(2062,4474338760936452153),(2063,45956758),(2064,17418568697005),(2065,17075374771400),(2066,8670640303840903),(2067,25543124622),(2068,16380782795406),(2069,27836912270),(2070,7614485953326216),(2071,16383070527115),(2072,50675350),(2073,213845),(2075,27017948296),(2076,13833189533832),(2077,13357121608836),(2078,33749059778),(2079,4151347050875278490),(2080,16454879106703),(2081,32132126375),(2082,4511425704485265035),(2083,2291546626201926045830),(2084,11759150178277958),(2085,6062589029399056),(2086,17073763356869),(2087,32928516757),(2088,22279223282185),(2090,7155734524663464994),(2092,3910831196610054),(2093,44124813),(2094,203557),(2095,78140938),(2097,26486067365),(2098,203589),(2099,11440147370611716),(2100,29175148198),(2105,199467),(2107,28506688165),(2108,17625670332599),(2109,27432946341),(2110,153357),(2111,1182847508252284188692),(2112,4439367835572841607),(2113,24602028179),(2114,201515),(2116,16042292236455),(2117,9059252440496820),(2119,24204103845),(2120,17131724417160),(2121,1102436881185352412123286),(2122,13769702949457),(2123,1144975072032787807147140),(2124,199463),(2127,16929599083161),(2128,24206461155401),(2130,26488164517),(2131,27295064541709),(2133,156429),(2134,15828877659791),(2136,15696548432516),(2137,2328765853329610073236),(2138,26199329394768),(2140,32677678254),(2141,52089344016),(2142,39607095312),(2144,32139498158),(2145,24206461151824),(2146,34013014681),(2147,20897308089869),(2149,50675353),(2150,3511010781704006969885),(2151,34426159797),(2153,2292234984099442741),(2154,13449243309403679),(2155,6836301899043977),(2156,17209723291290),(2157,3843903184819522692),(2158,27017948305),(2160,28635902614),(2161,28636441241),(2162,7224499296082059),(2163,48053902),(2164,7507627165947014),(2165,1182775521026580179476),(2166,28367202948),(2167,17205148857387),(2168,7613180284842641),(2169,34017225417),(2170,34425137303),(2172,26749511816),(2174,2365677497923269665942),(2176,9023159384956969),(2177,3699787515171247238),(2178,1569562788739218667510346),(2179,13238136261865001),(2180,17626208522421),(2181,17625667186871),(2182,9024618767167669),(2183,9024618759286453),(2184,12428895703821865),(2185,13833995626641),(2186,1211263826574299211346114),(2187,11547633910583816),(2189,16042560671909),(2190,47526547),(2192,26488166565),(2193,8670227180917398),(2194,64828052),(2196,5921439235773062),(2197,45956750),(2198,45956753),(2199,3500397953557007492),(2200,11687544483519044),(2201,8177645567419016),(2202,4439684908055106198),(2203,28628559496),(2204,33468265096),(2205,17625667169945),(2206,25543128217),(2208,27835835019),(2209,16039743163012),(2210,23932512403),(2211,2310106995455191572),(2212,14321486209675),(2213,16863704746628),(2214,8597930391460521),(2215,41757838),(2216,13449243309435966),(2217,26267918594622),(2218,13352958760068),(2219,1182342260393806694420),(2220,174925),(2222,11757088458445326),(2224,2365749485080650286268),(2225,14252096430734),(2226,8811378329097375),(2228,2309344500498018405508),(2229,11634164964492),(2230,16860746704539),(2232,13449243309436014),(2233,12389946035844),(2234,8776947720344196),(2235,8389854532038313),(2236,13288542656608),(2237,15695473642125),(2238,13456871306097782),(2240,1211263484088794374305965),(2241,32137910444),(2242,14539889844461070),(2243,33873265249),(2244,29032788616),(2246,3500890259753341062),(2247,28507736741),(2248,13449243309407287),(2250,14866129955985),(2251,40183817),(2252,40118793),(2253,12428896511499790),(2254,22722979985),(2255,6836715155694212),(2256,13238136257932841),(2257,34003049119),(2258,7119289777199243),(2259,4510276845343252),(2260,27955371021),(2261,34410426031),(2262,27017947281),(2263,17133872687239),(2264,28367743155),(2265,7507624214211729),(2266,29039080072),(2267,16383207118025),(2268,27432946308),(2269,6777925769841634869),(2270,3970782161138690180),(2271,17350658477748),(2272,1182883853432964804127),(2273,4402138085548386845),(2274,17411575733933),(2275,2272956331818542517910),(2276,27017947271),(2277,9016002874722825),(2278,8812267649982106),(2279,17625659043497),(2280,9471478259026436),(2281,13766481484425),(2284,8777702154529452),(2286,6849983639563825717),(2287,4530391732740785321),(2288,2310320026237037085),(2289,16452058947727),(2290,17618139442863),(2291,6415535634976902),(2292,27025822361),(2294,8809175001684634),(2295,17205819169434),(2296,101996047),(2297,1182775521852833964088),(2298,1182775522677467684920),(2299,6147422235541944380),(2300,23376050819604),(2301,17350255028404),(2302,2310106995448637972),(2303,14246312750225),(2304,47270541),(2305,20075359522853),(2306,1071499419523528271884),(2307,7332601490144943),(2308,3665026206672904),(2309,16035841395332),(2310,8213862748890262),(2311,605636407631978352910398),(2313,28507736725),(2314,6414433838246534),(2316,63805612),(2317,40024692237),(2318,17273063564946),(2319,16654588274331),(2320,28507736708),(2321,1192337413392952388069556),(2323,16452059996303),(2324,8811378326978195),(2326,1465024077460194977409558),(2327,49888915),(2330,34426159775),(2331,6837813727534724),(2332,15147331820165),(2333,4294759445659458692),(2334,29712021674),(2335,4403268670215762066),(2336,4403268670215775896),(2337,17350658483380),(2338,17350658451635),(2341,4421283068725254309),(2342,4473986776815134750),(2343,16797136145029),(2344,27417975433),(2345,12393708110520397),(2346,7085622605193866),(2347,18498971519492),(2348,14592727393421),(2349,24204365989),(2350,8737565265936925),(2351,2254473557982238286980),(2352,14592727389828),(2353,17416687291012),(2354,34017226965),(2356,4265433515727416),(2359,66421438),(2360,6625946055496231),(2362,7048439730082438),(2363,17068653085281),(2364,31326309001),(2365,2292129226040578622),(2366,14657823253125),(2367,1192337413392882056915111),(2368,4476812074720842),(2369,12393711870980176),(2370,12393711870976073),(2371,6836439740124292),(2372,12393708111568457),(2373,31328406153),(2374,34022468292),(2375,13766483585673),(2376,14389803556489),(2377,33885636812),(2378,27432886863),(2379,16860746704530),(2380,3698075702939146),(2381,11759152459977742),(2382,8918790362464949),(2384,14389802781321),(2385,10281065629633037),(2386,20079519484425),(2388,33348768424),(2389,8775843361131652),(2390,31197055017),(2392,17625670865049),(2393,17625670849193),(2394,20073077033485),(2396,4265293521382965),(2397,9024343482675401),(2398,25813924904),(2400,3732916477632527),(2403,3908838338076682),(2407,13449243308651070),(2408,181069),(2410,34426159789),(2414,16796192172697),(2415,66450113),(2416,15969947824776),(2417,55390868),(2419,7261197371760168),(2420,50690223),(2421,20079521843721),(2423,14252096446097),(2424,66164421),(2426,14868013200017),(2429,4512232880513575082),(2430,1996074709655453241476),(2431,12252776573075),(2432,28360124552),(2433,8600133716494996),(2434,14389803585159),(2435,6837676288580230),(2436,24206461147721),(2437,65373789),(2438,24609382057),(2439,6765933691715656),(2440,31320001161),(2441,7190143057090709),(2442,8388132922269838),(2443,8883537127237285),(2444,17625667194584),(2445,605636534014242895994942),(2446,27025814161),(2447,2310106995454415413),(2448,14321486214798),(2449,3393052018089203844),(2450,16380782795430),(2451,8388202044415633),(2452,16860475116164),(2453,2309344500497748135044),(2455,66184908),(2456,8775501788295826),(2457,33876429453),(2458,5921439236297348),(2459,17350658463924),(2460,29175148210),(2461,66178764),(2462,33882740907),(2463,24203315844),(2464,25817070644),(2465,4477021452532756),(2466,8809174996167315),(2467,33887978172),(2468,4619863103614787657),(2469,8385929326961287),(2470,14114515931793),(2471,3248514064563375236),(2472,28507738309),(2474,3284962043658266665),(2475,13423695974022),(2476,6415535634980488),(2477,2291601657314299973782),(2479,3392558803611570697),(2480,16451776092296),(2481,4186954599251923601),(2482,8883330574543013),(2483,14867740567176),(2484,3507191623460580272700),(2485,33347194056),(2486,12599196731528),(2487,151309),(2488,8141842048179854),(2489,4169151857939541654),(2490,8670639898833543),(2491,2143720895761041934984),(2492,14313150289544),(2493,14321211220616),(2494,8774261609407633),(2495,6777925769837701673),(2496,14182015360540),(2497,4439367835569164935),(2499,3592522586672650),(2500,1921962274406718053513),(2502,24333586565),(2503,3284754245112639112),(2505,1792492791837898116228),(2507,20574184069),(2509,10066998415078414),(2510,13769690615839),(2511,8776811894903492),(2512,13213500752400),(2513,1792726980670341587590),(2514,8883328695494835),(2515,11547632702624264),(2516,17350247147173),(2517,30793642197),(2518,4620463864878575817),(2519,3843903183342603396),(2520,11977615228445),(2521,15829951401615),(2522,2199312553989791895719),(2523,9024341599662740),(2526,17625670871193),(2527,24607800977),(2528,8178604277584548),(2529,5005819829559822),(2530,33887978157),(2531,1995876232958808756356),(2532,9638992945679),(2533,13219417114764),(2534,33467740819),(2535,27022144150),(2536,33884328652),(2537,17419512677549),(2538,8774264563774097),(2539,4566454200288515226),(2540,7191376240384649),(2541,23529860238),(2542,17139791915668),(2543,4566456056923132058),(2545,4620462759448760473),(2546,1163753641890543205946500),(2547,13456871306095678),(2548,17133872688273),(2550,8777906835777170),(2551,27432946313),(2553,16797136160921),(2554,16039071025805),(2555,16039741299332),(2557,53302546469),(2559,1736990112672211292710),(2560,11970670339854868),(2561,11839102795292),(2562,16039743135881),(2563,67207861),(2564,11839102533149),(2565,13285984616478),(2566,45170329),(2567,23127204380),(2568,3391712454533980680),(2569,54353567),(2570,45956761),(2571,17139791915673),(2573,6624438387745288),(2574,17418833472196),(2575,23130361487),(2576,17281662946454)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30763,get4 s30763 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30763 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c1d20868ce552dd4261cb485b93ea75d1e5c9fe216a60a2aa43f300a83f117cc5f21e554b39c482bd52bc79e30e43f323883f1526cb5e0bea1d5514d4525d4548b25da47518cc05a18c45db38a85d9521c66e98b527b2d7927951ecbfe951546f3f695c920acad620a5467024a7ed517cbda93f48a72f188a5093cb8609349533c78951516c7ee92a4daf2a68dad263cabe263545338f96b90bdc2f6716544b9ba8f4d377ceae37754470c4a10545bcb8e38e916d50ac34e8d94f5b1fc87f63d64e8f38c8a661ef86d21278e8e3cf8de650aa51948fcae237d8322a0b923e0e3a24a50a528f0748b8e4a3543737d9435208e1ae208482b0c78829510c74290f874d50de1ea50d45372148535034c3b22e480d108bc3b208b543737d832248fa82e848a4f239f542b93c8e85034ce3203454270c4831e08848df38b9d3681e88dd4dfc9fe9d58805207cde62dc89fe2e483b23aa937e3bc87861da881d4f6cc8a3a153c34f0804d4f5d2d643e53c30c4a5fd4e2c97a074537f2e483b23aaa7bd4cec9de9cf53372aa80da148531b5f68cad4bdc1d291b40e7179976a1b0a672039855a19899954b1c97674d40d387380d22aa467b0868a6d0eac34e2e48ae24b1867a0eaa3fd4b6d26a1b352d30d4810e0e752bf5c7a3f25c447971e5a2994abcb7673b527f38ca13d49acaaa19893c1499c77e11199b5487c23a25f52030ec87c68f64f9f08e907919ec34e2b88e323e78fe699890be28282da19e4e8f3a08e8e3a24c6b443918907acf4e0d585e688e86ce01381ea1558c6aa108751475e3ee28851a331f888d449ccfa67850db819a3f13baceea3d150932ae9429422cd9a1f34127009844a049a3cd41ec34e9ed50673f6837e63b505b3f698ed415c4c27ab4df32b7813a97e46a331c86a1178cae23cca53a5e0a2121788df23e58a7d411e6f20af5043048a71940cc446481502f31e862d40ac13a2b95023020858d403e62a27a500b2c38b323bc4cf333f98251e3c78e2dd8dea33c9e15401ce7e38a8e153f6c37e616837e49898112fdc37e52b96162fd840e616a25a4bc4bf70df8bf53eac7b64cd4bf752b8bf65854fa7081a0553e7cb924b5a7a93e6cb122cc89453e5c13a52f4f8b3cca3550dfc37e572837e55a92625514f6330b91ad299c1be23883ba080a3490dfc37e29983fe610a82a5bf4f5f1ef8bb13d6c9860744a67299837d3cec7aa9374bb30d597ea59e4bab31fa22d299e1960ff969a498966d1eec9de04ea6f50fac1be881437f0df8f3a1ee8baa58695ca2d38ac62ec841a0ec87b24bc83ea29981ee58189a62e690e68c2961d2eac4121eed3fa5288baa10583b24bc87ba51e437f0df95ca0df84125284ba7349a5350dfc37e1de91cd0dfcba62ea837d2e9cba64fe4f3b3ce8f5a52e84125874f5b3c4961a10494b53cecf3a52884125724f3b3b98f0691a4ee73c78a493b5c54a1eba47a1d08eaa3cc8ef28b68d411a8c13a1a84ec316aa1593aec18e49c4dc73a58e260d187a25f4917645e977240e8ec63b4a3ba9164dbf0c78629034c0d22a18b3e25b974135fcada0524d772e486068d88d928b24337023a4150bbc2ee0cd93ed35cdd1a1399efd345d78e6204ce30748b8e86c462f388a3e5079c9fe91c81e5186c61a7e19e921919f99186c61a7aa862e7f24cbb68a9a1a0ab4c9b3aa8751311c516316a76530bcc4630b999e3269f561309f01326c4c67bb4c477aa9e8214084d2735999e79a4c4330b9eaa7a085027354c2f30b9d1e13a9d0530bc4f68e54c1307c8f9640749771fc87f625d81d12fdc3f65ce4bf32dc8ea23758ef12efc3f65234bbb27fa7ad2ecd3fa53884065854bab1048ba70ff94252c0d73e71d4a4b50d83fe29243870e2a1da0e14ab700e80260ce4a4b1019409284c22281d4a032b588f527ddd363a0490b26d87fe24249e73c7823124bcac22e648ff0209a861c18e7d23dcb72890a496a0e4813332a18110fd6de10f9e0d1fac02a930465b794865a191864a783465b78c865a7aa47cf2b8a0f11e0c29609b9d651dccc1a32a476f31681ea0d5a27281b8cb11d9d7ce59347135488f0e54947032f6a1711bfce964aba59d1abc74290e874d1aad1be94c406301897751a9c6a613d850279f46a77d384ee7a846a32b7a2651a4c9ba35c46838cc8ab519ee38e1b3461b184861a7b6440359199ce10684025c046770cc921e1a246672b8a219091c5a602e89660a98182091465f511979e1ba97b518ccbfe13fa02917dc9ba4ff45e32f19b6d177e73a5bc45db3728d95175cad220e457f17d8d95159cb6e292453f76e827e75145372b688b9124c51646e446f9289d2d115c46e50a44531158451120c0268b944770fd846f0ff83fa4bd44570fd83fe523445350684125af4443103933910fdeaa1859e9110bc3fa4df42ef0be82ee528442700a9089108c3fe5c143bf0d39ba2897437f10194e10dec4024c643370bd95c90c2c40653b42eb0ff94310b3c58e60942cb8529ccd) (ReplayFast.packedGroup 6 0x7f8530f21b889e5f948d745593124c389b227c9fe111bdf6674b91565a6886e2359fe211b89ba4c448d77ae9f6623597e77fb97e618c569b7d99d2e27c9fe211b969a4c34cc7227a0f5077c38203d417726e91c5057deba7d9807a065898a0aaa80a7fb84f260481760779f32057980a7fca30627c8c2221b8cc5604c2aaa029fee13c898a065857a7cc980a7fca44e27c9dee21b88a205a8cc77f5a4063f891c63f38b46861a0e643a85464208cc6243580ba0297f73549fed49ddeba74b80aa7d984ee7f5963e49d57eb7ae9f663039466342a3067f58cd67fc8c0a7cc9aaa97557e713b805a3f78f723fc8d5277ba44e7fc48d77ae9f665199fd630289f221b898a13b805a065a54a3f891c63f38fde2d1a18684ca0e63dc90ea3fc908277b890e91388d67fc9a064339f327c385966ef57d701e82aa6c653af27393ad593c0565938e623fc57c73dc81a200380fd5e2df325f197895f3cd527fc57c701a904e8f88f755e9df6676d9fe25e0c8fa0a3806a5e081b62e88bfa3dd9fee8399d6e5e7e4367cc579351e8fde3e1904e5e2cd5277b9ff20a9a44d5e0c06a0a388fa8e881b55ddc06a83388095d4c50a3db8d5203f8ff27fc80ae77b8d3a7c3574321b9d2e0a0806a7f888fa06d8f7e3dda0ca839880a2e8a4365f09f315ceddb67d9828201a9eba13b841e49d8fde00397d55c8df320599a0559edeba10784ea7e941a7059806a0a3967a0698f767fba0e65c49a067fc571f76d806a7d99eba5c78fde3e1904e77b967a9489fe159ec28e59e81b55c7c41e51e84be1309fee7c38c0e8445713313851e88d56df76d80567d982827ae84ee302a4ae06d53af26e93ad069c87623e8bfa06953af27093ad5aecc228bd569b220887a7fba7ea7f5567b23ea7de7f5566f1f995c1598c5027e9564f058825a068556b77b85427c35517259a08152cd8da63b87fe633547f4e785ca5ec544b64187a262843830e09fa54f1c07a99a53879c095d94b6e52a64789b664b51d326d93b911bc28e09e829611b51571f995cd369d5d2369946d451cb62777446f77b846e76d445783e9a05110c4421154d072f38be23414faf267a2b93d7daca5bd4ed359086e65b34e8f08194b1395de127e34dbf0ca8efa9a24c8328f8769110c3f61104bbb1359e692ecd9ea49a4ae79c7a3292b2c29e14847972b5a242925a7e51bfce3a474449b3aa87b2396a0625d88a82375a47d112d41a8f0943106fc1be43e834a0d483e910bd5160fd9516112842e1bf982251a87960d58e3249787aa1b286d217e97de49f849a42e8aca51c8b6a3a58fe62ec831e013855ea04a63a0808a6660085c66028c7e34689b685a8ed12b2c35638c87aa1b4849e126927e1b285fa3aa877a3cca2d27e9a4b69f19eba04c84f674b479710b844a1bf97ee60895165fca5be59394711dbc54e1719ab616e46ff112954611287761bfa5d260c46ff112877610b95161bfa5d21f98f3260e964e61846ff1dda5d2619442f112951610b982251a981a5fb86fe1eaa81298e98022b2876e97a8ad61f48fda1dea3c251c476f2b290ba3958c8251c877a55a90b91bfd81a5fb83d65fc87a21bf94721dea5d27ad46831a0a3f110bc44a545876e3f695461dd842e974985d10bc42e1dd98c21e590a697498326308b5e0be94e236c8b8a31d98b110bc42e0fe93c510bd8c210b94e20fe93851e5d48e538949d1dbc44a545876e55183fa9e2879660c879661791461e5983a1e58eaa1dd86de6ff93764298ae636f813600d80420eea31a061c1862ee4ae732c97467e747973aa87761eb854a1e58bea51047973aa8b722b58776512476f112926251f444b545913e52996621e58ae23a383d61e1844a38c8356092a6623f9a5ea3d7a1ba28282da5ec98ce1b392da31f876e70f444b3a3879661f98ee2b899060f598a20928cfe6368ae65eca7d28ce834a0cea4b211294be4814ae70f582fa0928e261e88b5e0e9984659b98ce04e8ae6639972e26581ee78982ae3eb915559bce261e89f128fc89b631fa4121ff98e624180e20879ce11e5ce8e0f5824a750831e0c48de69468b722b8929a3aa8cfe33d8cea8dc9d3604e982e5eca14a611a46e52f94b29838dae8a199861e556635458ece63f4e8f641987e0f5990259398a20d58e8e63ba3c20928ab29874e8f640990661f8ece63f964e62883562b8929a0f5824a89ca5ea43ea1ba3a39845593cb6a3714ecf0f58ecd221c6de221564751688b9587c13a0ab561b8d483d1579cd2660f551754595e65869672498969d586d606103936e89697dd581c77647355e754583725c0920a8969845572c2d291f55ab3cca5a955accb21bc9f9d512c54a1eba38a3509b3a5108bce3638dd633f9d0aa0e831e5129461545d51644fa81651a549b1bc9499545d5164989702a0a94a5551c776692419f0679379545d84651fa1965a746ff36a8b6a1bf54e31b7949952fc78666d4ddb922843d17ccdda17c54bb61587fe6144dbf04da26e36fa339)) (q (ReplayFast.packedGroup 6 0x138df5e7d187d613885ae7b8492309c9dd5235d5ce3c795d9076c8d607648fb37387a510ec63210e48d701e852120dc7e656e480f1f99d71202cc1a44a47ef2e4a7c918cc2960a09dad029c0a6749827a72b44931498c629e044670209bad06dc36a1b341af06b800606d445700499dd10edc9e0a380150cbca7a26142473789d363a28a7a31b41e305381562b8a705077c50a1359f09075c4d274341b31409ef1069dc4670c8a1669e417705d9d2a1409f9d05dc50a1419d0d03fc292a0840fb21b8835029c29609b9de9023c5921f5406b3788e35015df6601a9fe2077808e03f806a7f880567d99a86147858672e9db621b88ae5e09fd5023deba7d980a67fb84f201a9fe202388f203e40a77ae9f66023805603f81767c384c201a9fe223c80a67cc81a676d80660a381b63df8f7682ea0e680a8ba290d41a77d981767c384c27f888f224f9fd610791c63f38fd221b85424059dee20485b61f59e2e17341773138cca1469cba46e8375029c0fe01a9fe20159f6602388f205d9db6019828e06d8f7e82e8fee0689dee0299f0e130919d029cc4e14680a5068c5a620441777129c4e248894215e817503fc06a7f880f67d940fb03f9db624f91de7f5406b0688056023893676d892a7f5806a7d988f20699ff2332815e7fb8bfa0759f3205981b25dd8f7e21b8fee0789f0e03e9dee0a9a3c5078c0820308512318814e2758d31075c05606881a67fc815e7fb8c26020808e24d9db624a9fd601a9f6615c82461199dee144904e0759f0d069c1a2023893676d892a7f5806a24c891a23c9c4a71381a67cc857205dd27205d41a7059845606c41a3023893676d892a7f5806a7d988f259e8fde3e1832d057c8b25c440ff0a380664549479015c15e74b9f660699fe2077808e0579f6674b81a603f9db601588f27f8829606d8f7e3fb8f7683981e20689f3290d8bae10e9f0e02b84d611f443b3138cca124851672e83778158d31068c08e0579f6674b81a603f9db601588f27f8829606d8f7e3fb8f7683981e23e385724d99dee0ad81a202a81627c384d64db964e26681f1078ddb674b9f667fc90ce7c397227fc9f6674b9fe20a58572a0f9dee0ad897e253936903fdd2e0699fe20a5808e23c893e161a0b67f5887a03f88be54e40ff01784be1459f0e02b80fe3d98f6a84c90722028b9e11f41a702388f224a89367f59db6017828206d8f7e3dd8f863fba0ca839901e8289fee0789f0e02b84d64339ff20699f3290d8bae11f41e324d9db624a9fd623c8c5a1459cb63d2886e274880a0748ba2300a4367fd9f323358dd284741a70a08c4e54581a27c384d617341a33138c1a82185168158cad05dc7d644f415f74b9f6602388f27ae805a13b815e76d96de0a09fd606d892a3088f7e3dd9fe282e8fee839947a952a56a7fb8b9e2e88c067fd81763579ff2493979e71293663519dee02c9f0d05dc92a7f887ee7d99eba3579ff231391263628e55057df667ae84ee23c893624f9fe27f5887a471408f06881767fb815e3099f660dd808e057a5427f581a676d81767fb9f6615c9789069c5860aa81e105dc15e7d9808e75b9a8693c9f321619fd676d81767f897a621b81a505dc15e0239a861619db693c9fd601aa80a22c825605d43837d981de7f8415f05781a37f8915626e966d057deba7d9808e455815e76d806606888b25e49fed068d156023815e9f7971e7f5408f7d981a27f8808e077cd6a7fb408f0689fe27d9808e05680f73579ff1023dd2e03d808e76d81a27f883827d982820158c2615c81de5d09f323dd9fd6059a0e61fba31e6819ff2313a5262fca0410e0e0f67f588fa21e95dd068dd2e7d9808e76d828201580f60e0886e10e9fee5f09f3205981a25d48f7d11bc19a78f443b21b898a76d915631c889e5f09fd67cc81660688f7e3dda0ca839a4366818ba220390f2861438374b9f660239db60a0805603d8c2683d81767fb963e5d48f7e07783778c197cd077c57206881667cc417776d97c22789f3205981a23dda0e66819ff272e896612f851655a408f7d980f610e8586023910282da402309a3069999ff23549fee145a19e170956103ddd2e11b80f60779f664559fe221b9eba13b805a05d9fd60dda54a10c8c067fd819a49d43770958fde3dc8382041417713b8175077c86e0959f667ae84ee01681de76d973a7f5889e7fb947a5d48fde3df97c5077df667ae84ee01682a277b8ff23da8fd207786327fb41df7d99eba13b94661079fd503dc0f67f8915607789c245541df26e95dd03dc46e0959d2e7d99eba13b805a2359db60779fee51e8fde3e18f72068800e03d80fe58f8376308946278f41df11b88d676d9d2e7d99eba13b805a30381de10784327f5946249dde3e1909fa5077c2563f78f863dc81a200381dd235c25674b96ba0a89dee23592767fb48d702a96ba7f59f667ae84ee5fa89e215e894a1079f323f3816a6d9446f74b9f667ae915611b9db60a09312235886e5ce9fd64c389ba) (ReplayFast.packedGroup 6 0x57e042609411304481de1f99d72044815e14b852620d8e7e37a88fe33f81b233291de37291ca0b1813e2788d2e3dd41131f9843a06c88120b18cca3138d32087815e20d8c0e11a813614782ce1689112472854e2fa8986044446b10e81b20b18cca313a6c234c443b75c81b220482c63328c4e34c821e20d815e10e82aa609857a16e846a2a78e66402a40d11ac83675c81b23328c4e20482c634c821e16e87f230390f23788b0e3a08a7a903443b75c8c0e148858635642c70b192a206c82c6204815e20d852e1498cca34d8c5e959a21223f8cfe27c81dd0b1c7e620d815e06c8cca75c88a60b185a611a82ce309843a02e80821478e7e37291ca3178e8a9588d7d10eccca10e89669138d3227b892a3138ada215446b0b19d726098cfe9289826161919d0b1c8a675c883606c8cca0b1825e11a84e233d8cfea0295fa27a8d2e25844e322982c6097883605781b275c91de138852639f8dea23f44e33138ca25c491120b342c775c883605781b233291de0b18c4e328982633f858627c85221fca7b22b884db37889f50b1d15214942375129701076c1da3f7415f1f9815d078dfda749887e7f3415f05784e206c9d723c584da078a0b63099d7233288123138d32087823625988a618ca62202081460b18665136cf1622084ca20480ba16990560b3415f05787e63c541df2cc8d6e3589f5d057c15e13881b22208c260778d6688484da4a84d678849d71301cea6365a0412ccdf5a3599fd92b2d9164b6415f05784e206c8cca30388123139cba34c9d3e276a2c634087f22c390f1258c2c639e88d737291c9057c7e605748b303f9355057c4e275c8f160578882078cc2688481dd057c8a606c81e282d825e0578469078c1b23328c4e34c9cba8158f16132a80a07844e306ca5521d988823098c06077a19e56e446b23588b225841df22081de0208469136c4da138498781391891fdcad23738e791fcc7f21fd9389235c8d6757496377582667d641b306c8d49235dd8e09e9dad229e7424e7427f09f90ce2b2432f258818d06cc1b20cb8572609483322b808632b883294788a50cbc7e60cb48b30a3826277a432f4678c0e06c8cd656e9d726098cfe4b188b23288c8e35589e20a9832d22cd2c64679d726098cfe06c857a56e8c0e3c59a2e35588b227882a632b8e2e31589862c38b262cc8ef239ca1fa9479d6a23552c74679d726098cfea028d55467c7e646752b72fa91c9467c4ca1488f15444dd723358d5b49d91c918ccd5a4449f5a18c9d25444c2860a39cf5433c28a09f4d5b76386327274d4b3568d491c1d2ee3c7919d0cbcf5a3a98de274d8ef23a08b0e0cb42c738a91c906cc7e606c424702090cd076c41a48241b375c88360768c2606c82c60208e7e37a8dca1c18cea4ad8245440c082884a67d0b1c1b2077852e3c541df0b181de7b841b320d91126098cfe06c8ca244092c6278821e3dd52c7076883660981b21478ca244085860b0510333f89f235541b36098cea076911220d8c264b181b2020910298882a69558dea25d89f54b1d82633a8cfe44488360768c2606c8082988a66aa0292c619941b306c8f15454e2129004d4b7d88d4a7d744571159b9d356cd5a3599fe5077c2c60779cdd137dd7676a8a1676c44db13684dd10ec43a73d9d8e0a19f592b2c29272741db1f981da0b391522b29111076c7e60764d5735592fd076c1da33cccf275c4d573558d6e7d852ff7d68d5a7f741db45482ce444816e07652ef4f48f2a46752a34a88f1e78a52a36198f2a61a52773729105403ccd240351531f99151477cc1e75f519f4f38f0e4f251573789e15454cf160b384ca4409055444c5c23dd51036c18f75415c88213297d6078d05635b81e27b850577d690567c150f3378a2c109ad01a82ea5d5035cc1a0359b9905dc1767d79f461439cf5029c0a609a9cf5036cab68d740d731699aa03680d5433e5563a241d707587cd41ce27647e84b9413c7b24c94543150a1753fbc81682640ff03fa835248c4124bb427f09f9cf509ac9227d640ff03f826a7754fdf80d920902fc0be4444fcf020a65109fc27e76344db13684d27e741d73998e7207541e33f39e75075d76607841b307581b10b1c2c613684d674a44df7c285067bc41b37b881b273741d70759cf61379f45075c4d60754fcf13184c27d1425f0979d5e09a9c9d3e1e14a37fa31d0bbc2ee5204f776138f1e6114f670e391893c8d3a24ea8f1a4e74f175ec8f1e5ef4e5710583fe4c94d47105934d035c0d6849415747e8e8a2b68155301cc0665299423c3993d301cf163cb8f226514bfb4bf9bf9272c9ca4a844cb132a7fe7bc44cb2fe84ca9af9e952fedcca1319d0d253cb9210048832538bfa7e784c67ac487b7a584ca7bc487721d9fd22209d2121dc87621e9d29185cc027a286167804c0318486427874bfb938894d13dc4f67ac9cca1439e9513dcbfa13d84fa74a46ef5e386ee52a4bfb7e784fe743425f097827e72b494f7c29e5e13e9ef1))) (q (q (ReplayFast.packedGroup 6 0x2384be7d987e674b9f0e3579ff244f80ae0689f3102bc0ae00c85ce055901a4048b9e2eba0ba839a5d690d9eba1619db5017c08e00c9f660568d3a7fc97f6023815a1f9805e165853a00c8056611910e5a2405f056851600c808e34e9ff212f9f661f99d2e7cca79696385ce0a88936003901a3db805d056c4be00c9f6674b9f0e02b815a057c1de7fb415b00c9d2e7c380ae02384be7d9815e0569ff1057ccca313896634c408f00c808e7fb9f665f381e200c9d2e77b8ffa3188cca00c9f6609b80aa12f815e2528d31078c0320239fee7d99d2e77b826e02a84be7c381df30f8155023c03277b84be7d99d2e0239ff2075851606a8d5e7f841ab00c81b23358c0e06a893615e8d0906ac0327ae805a7d9826e02a9db6058a18e05a901a405894a3db8dc202999ee06a41d700c9f6677b9ff274b826e02a9f0e056cc4a055408f00c9f6674b9dee09b84be1f9808e7c385160569fe206c859a8219bbe0ad939e84a89ba815939106cdeba7d9826e7cca5821738ba209a415b00c8ffa7ae9f669e594661739fd69fd9019023cc4e3328c0e00c9f6674b9dee09b80aa12f81b21fc808e0758bee493815a44192760dda045023c0320239f6506cc0327d98c4e3328c0e74b826e02a84be1f9811232981b2075924e0568b7624d892a43c81d24ab9199075c03215e857205585ce76d9eba2e7a14e40641b300c9f6612f808d05dc572831416b0588c12863415f00c9f667cc816a07c8f8e85d415785e847d052c7f2332a056214897a10ea525044c26e13580325ff80a5017c03227c886e2279fd60178eed029c86e2278ff20179fd5023c5427cc4033044803202380a61f980ce66a9a2a56ea27631a40a70298112023803216587e605282ce56e829e4f194ea01e99c60558356075a275055c29e4f191fa9d9414b1f99d7200c80a6020a67e044808e1f980ce56e9102955a21e31140a70448032023814a03399aa029414b1f99d721f995ba04481561278032052a0b61f98f1613d8c0e32b8ada38c8e823728632472415700c814a82d811202387e60339b0e13d8f15052c11202385961f982ce052849e75c8c260558bea2f991c9055c7e600c811256e8f1630981761368cae33a8ada887a4b5052c08e04480320339b0e029c7e600c81763c5403300c883501ac87607840331f99d72044806a146814a0298032352414b044806a146808e0a981dd01ac0a602381569aca39e044849614c814a1f991de204806a0b3867e35541571f99d72044851605287e6454827e229414b029808e055a6b2044849614c87e64778812052806b75c8cd647292b601a415704480a6145870a35240a7023811216c80a61468d49029c0a656e811202380a6055859605785320b38ca219f88a678b9d260a49f59057c112145808e16c8d49029c112029808d055c112023815602995b9055c11202380a675c811202385aa08781d2123848616591de3a9815639f8dca37a9441055c48616c8596311814b0b382a235540a716a87dd00cc0c2146907239f85123328c621248de28e78032052408f11a8836029808e75c40a704481b2029815e09780c2055a25289d91fa12d415704481b2029815e09791020918f5a0b38cd647783ee74d8155091c0c21669ab689da25211982cd023c11209780c205780a606ca3ca12d8c669588246894808d097c25e0298d49097c1123188cca138815e02981b2097a0b613d88b1097c1121668c6233280a606c825e0b38c262fb88a61c185a649d415f029811239f848e1f985a23d69d72372815d168d1de33285da75c40a7168811202986663d69d7216b913d199cc5a3d28c0e33292b61369d71029c5a204481b28f2999e1f580a619987051f5c11230385a28f287d666781b2203870609789364038d01203e3ca199c7d631686663d247d76c3803e3168f4a3038cae2b68cca10d9ae274d8301168c7e656e811214681b232888a6097867e029443b37890090b1ccca30385a20b141b311a9826203843a04481b23d68d4a16bccea33d84da6c841b333a8cf606c81c610ea0b60448c6216b8d3216887d61f795b91f5c1123188cea33d85a64ad8f1688a84f6030a555169cf8a8848ed5168cc6295485a672e408f02382cd136cc5a32b8ada13641b31f98f761f9843a3c59d7256e85a23d68112477866639f817637a8fce0b38cd616483ee74d91fa3a28a8206c46674778f5a3168cae2b684da18cccea60945a3044843a3fe8c6233282ce30985a218c95ba75c92b62dd90f118ccffa0b38c269498c263188cca6ac95ba1699cba176c8d639f45a7276a2c62b687f22c39155168c11233287de3188c85138cbd24ad443b10e846b1f98f7510ed826044848e122843a11a8f5a98387e656e9d7233d8ea68108602176446b10e81121238cca16b87de56e9d7233d92b633d857a044848e91e90f110ec112123843a0b38cd616685923d687d656e9d720fb851a0ab443b04485120ab43ef3788e7d0b1ccca9e881ce49341b30fb9189) (ReplayFast.packedGroup 6 0x49481b65d645e32b896a646581b5169cae29e6801e974805a16985e25aa467b8508b9a5c689a68a09735178d2d24108aae3898e960168b52465804e4a7879e0cfa4f6269968e8a09695169c05a5a145431049415119c05a104911a50543bf4d68fce0e343ab506826a507422f31e86e67f041b715085e1028d6b609a96d1023c8528a09645012cae24b4a5ea0d5a66238c8fe6010802e01282da3ea81b614484b1017d29674f870634d405b1ab805a22ca82a613405b1ab88b2016808e0ea84163c1881e3c8a4ee50a405b10583aa1ab805e2b788b22d4808e8628b7202891b211988f208b83125119d428899d0a4e093a24de8d9a38986de016a3e908bc3b20d383be08b9371119d1b250a93724e494b641e43ab1058465017c41601741e32f78be634d8975017c8b21ab81e201740d33d0a015017c4660178b723aa86ae2b589fe22c884a074834e19ea51a750809a0c485a608b938e03483a919ecad627f81d20d38b923d0942a932938e27b93a29ada691119c8b21ab81e211943ab0ea9381119c6ae22c8a6ea0a81ee206878a60f41e319e81e10eac8b21ab8b5285090e642a99922549396078cf9e4dc408f105805f1aba82a22c88121ab805e50a9371017c6aea0a88b20ea80761ab834e204805e64393aa63e83b250e910e6e898ae09a988a88ea1ae023405f01788b21ab881a07890be4e941e322c86ae07891768199772119481b22c9841119ce9622c881a1ab405f22c86ae119867a4e988b21ab867a4e892f222c86ae0178c3a0f1879e9a1446722c984a22c86ae3a581e2119837d078cc3a443879e078446745d9182819977243da1868668465206e19a235446b26ca5090eac4161aba82a22c88124dc83b222c86ae0ea8a6e30e867a6e881ee1e788de61387461ab834e50e88b23cfa30e5798e263c0917e42c846a2978aae2e5a016257881a21698e111ace2622c95e61ab834e50ea30e2d4a41e212813a2168469237c8b260d421b2b8a1e2a0a8219235d0be4e8405b273805914ece6a5d943ab0d3943a2e4853a4b583a922ce1961ab48a7009803a16b487f4d6a14a025a4bd215c3c60f29d791f7ce2e89a46af1f782ce10486ad159c9fe15946af105910e39687de1ec83b221592ea4b9877615286ad1f7c4121f7453727685351f7c87e1f7887e51d48832708c768f9487f581a25a51548773c798dd215c41248587de51d483748e8fc23488d1e3688d9e82a48130869199203cf3e3a247f72c59d391f7e25a0b347d7485913d1e6c99629a478f2d58cd9035c51603546ef12f86ed1e2cf1e256477f09589c9076c256076476f18d8c011c2c01e10b47072b693391b8cfda5bf46ab38a87f51a6c29e4f146978628a011a4ce2a23e468f00797691a2c01e58d4687007a11519fc01e1a54667007868d18cc01e1a6462b007868917dc01e1a145db007879916cc93e5ae406f007806d07ad15a07a40e71df80e516bc62a0ca40d30d980d1169d1fe8cf45a32a288dd150cf321e344cf13386a914ec3564f5438701f8385144ce2e51744e3007a165136cf2a1a4423b47da37d088c23a0748221124ceb28e640333c1803111fcaae2b193f911bcf1e5c3446b6139842256983d0f9c34e0f9408f9c6804d017ce963c48c3a443879e02381e21059176574805e51b4467634899a63a443b73a9cd61319d1d023c08e4e844333d89a76310441b39594d210293050fbc5f64fd43832ab98c90ddcdf62b4914d0c2d2e210684124be42eb0c282ea501430b10483090bbc4121018b9a27094dd0b3c1da24893090b1c3fe5c2429327e8b5a426428b443824909fe8065334277106954909ace22538425f3c39145091d2a60e341f328382f20bb41e38a9a32262941df0c3a5fd075c76e01341b3162894506ad82e328819a97041a3525a03905ac37278d86e262940b75ed80b6590415f564962e1b795b5056c15a9e4a785056c29209d828a7254157579984d017d772017414b9178a11044c7a21b7a1a503dcb5a47540af09e828e72540ab0a19d55029de36197408f4e992f23a5a2a641f805f2d6a6d1016c9ba4e4405700c9d2e7d9829201680327d9805e0159f0e46e9ff25fd8032017805a0159f0e46e9ff20339f661f99d2e66a96624d397be087a5cd015c7e600c805a74b9f66135805e00c80564d397b20ff96420859779017c05a00c9f6674b9dee02a805e0239fee1428d527fc8cca3fe8c6206ca0b676d8d322528169023c0327d99d2e59880320239fe2017805a7d987e65ec934e35789a60ad9ff20b197a9023c05a303805e3168cae00c9dee7d99d2e598805a00c9f6674b80a606a8f7282d901e8639db5017c03274b9dee02a9f667c384d6057803274b9f667c384d60169dee30381d63328c4e9549cba044814a34c405b00c9f6674b8292016805e00c8381016c0320179fe202384be7d980ae1459fa601685961c280f5016c0327ae9f661f99d2e9e5878a016803210784324969fd61909ff624f846d02bc0320179fe2)) (q (ReplayFast.packedGroup 6 0x3f2908e4618976286e32260e497764a993a2aca74d1e2cfda2d681b62ab957a110878a56944433a58e26110833d0dec1ce339a1ae3d3855687242e301087d21ea879e9a387e63c1805e0b88fda23e88de2d68e960de893302887df53591aa53742e39a3805e1f487aa1f98f0614e8fda2d687de0b8958a58a8dc656b47df3f68b5a02884064f9940a37193e914ec2ea25d437b0b894e50dbd56e0b8c37a10b405f10681ce1f487ae2b8a33a9cb838e0e5a6460d285561cd873286b8ce224c81e1010c41a07387d21ea87ae3f6879e9a387e63c18ada206a69a3b289de32e811604e81e20ae8f4e07b805e01082064a585ee0b88d1a19983423668e6e45087fa0db853a23e88de2d68e963bf917681998c64248a190dbcfba0dba066631962649e94c114ec3de2bf83a655b8a4a63190763bf436f2d68fba3f2a06646198c62868a622aea2a2531404333e800a094874601088e20db8cee74d853a2c28a865e6929114edd362b6853a1f79ba5017c9de07881ce0458f4e99192861568736013943e0948a0a3af805d1dfce221b98882559476f1df93ae47493b1183de1a1db863a1839df929acf0696a4a572dca3010b2cad60b24a233878ac28f98aea45c4a131af9269280e60643749f71558191272c506752499b35c9fbd0a6cdaa2d38e221b78299261c9861bc86d65b949875ab86e65b048ff23f989a1b598b90a6df520a6a3e925dd98e589451314985129e049672f68c8e38ba445258cc8e98c495f4018e89256c11a7a749533d3a07e15593c1252cb6a0be8db6a0048b35af826a5b8487b21e9d0d1f7cada1f747e338b8ada95d46a31f887d1106c77610686a21f4441b49888b2106a1965a783fa4dd48b310688b2395453b14e9bb5106d26286584191f8c7e21d68f061c2441b106956d248c75a1c248ff1bca6a90b2c3be0b248fb5d280a253b48df5d380a253c48d733aa04274da7591eccb362c5858625147673f687661ec80a20dd97c9216c1c60ca8a55206c12a0ab82c22769bc51fcccfe44547db026a3711ecd4fe546951e543a63e54246a31ec830910ec43a1a896d62ee47132ef96bd1c1e36217185ba3189ab60c0803a9f646c354994ca54894fe540871237146a374196d67a0468f408a645169c5a61a2c03210b45f753484064f845e310193e9169d9461d7989d11dc47653b45631d7842d11dc4065014047011803600aa655110c9c255943775e597a209a95190c2c3760c2437b1d784510ddd2de11d837a4ff430b0c2844253943273668e5108fc23e0aa87f29834317163855a34040e717986c2039803e9ab40e71a3855a15585e637780e617d862a0c98316380a12d039c68e155868a116845e0da80e5035c7aa17986c21a289fe37d837615880d618a44670d58fa9112ceaa8f743d39e9a779028c41602843ab8c89685028c3aa02884663f683fe016932a4cf85a609a932e55193210eac3fe3f6846601680a24ca93462ab85e28f093421de8f321f687ae41340a30289c7e028805a0ff8f2a3c79759028c3fe0f484663f6805a2d4844a0ea87060be881a2168db209aa28e5bb89a62708e1e5b680a21a88b89216c05a1dea5d25a8481b3f687060be84660f4844a2ab805a2d49452288a06644ea78a59da376597470711983d2112805a1c1877a97496811c1c05a92696c23f683aa2d494523f580a242996590eac05a10483aa500444b1eaa4de112a63a55183d21198fda2ab805a2d494521c182fa288a06643a88128f0967d204e1425c547070169659112c3d23ce84491abc05a114444b11983323f6805a383841250694328e1877650443d396f84663f68aae0168b521ab844a0f496ca5d682fa1d78db683f43d30168b521c196c65ba82fa38996a6974875a0f48afa2bfa5025cc902a5c5a1428d390e65c999928be9ff90f4c05a2d483d25cc821e40a9716850a34e43a97263ec89d658643d30168b521e289a607ba18643990ea42a99923ec89520f49716065961d1c1caae016a3c25a0926259646af1198fda012844b2ab805a104844a29245a74cf8f1a4d1446711985a519ec31a1ab838d119c1b6119867a01683fe3cb975519ec46606d83fe1c1801e3f6805a19ea33a0b9a68e204971a429967d204e34e5ca8cfe59f467b1c1a23a41093163f68aae0168b5220496ee3889252594a20e1b98c7a452a3e622090f6262971a19e945a4d7481301697551c1c05a50b44673c783fe11946af020807e18c446706d93160078fda0168b52119a5d288e968641096a238986ae410963a04da33a4a782e61e787062ab88125a39d86013a28241196962628d2690748132ab89c28d3a41e5a48d2643596951c1c03e2f781d207889da82346af38986e631e88828f9898a26989ba07896965a48fa65a345e33c7934506dc1b6169c3fe016911a4c941b70ff81b5158c7ae54d915a986868e1278ffa8ec92261588f5a37441b701685a63ca85e22b88f1e06d45e30168ee5169c01e3f6805a4c5846697485a617841b7) (ReplayFast.packedGroup 6 0x3cc90a61e48f069749546060955a0c5803f11181360cf803e8f3433f106800a17c844604d85321488c5a8104317557877e53e42ef106800a96a8f324298f06060959658c95f286289c23f6a18643a90ee819908e33f868258042933aa860a1e4841a33f844a1eb854a0eda5f60bb4183060829201684120ff926250542ef3aa8b721828a022168dbe92794bd0a4c41a002a5aa3cc90a6060825307880a1060c00a1e491ce060824f49885f5074e47e920835e1b24183074841a4989546002a5aa3cc90a618287928ce8136049824e1fc8ad60c486724b4a08e2f78f4e8c685ae0608c99093c41a8ce82e65519262049813696a8f323c1860a1e48fda2ad833a8f383b60b68c9a15b82c2262a28e55c41d31069262551800a96a8f324298f0633f81d2078cee21fc41d31828fda1d9956627090ae55c400b1dd800906dcb6e9f9400b4738009017d0620c4a6f9002c7d21eb81b6017800a0ba41b7017800a08f405f55b800a17d404308792f5002e68e2b8841a4b480421f4879e1f98f061eb87aa00283220c4831e01781e216981d248d81b649192824a28dc64b341d316989fe2b892d20738b6e20983160a489d60a981d2094839e3d388e24a18a9a2cf8e928ef8d9a6188b6a4b08a19078c31e0c48322283841a1f487aa1eba68e2b892d21e787e63c1833e06d81d207889da09383fe0bb92410cfcb5207387ba0a481ee09382ee0c589d60ff97328cd88110c5c1e20b0804e04d85561a342ef0ff8b520ea918243da1425a3424f0ff96a9017c042002841a1f487aa1eba68e2b892d21f9824e017956d093c3222838f0610681b698592ba4848b064788dc647941b70c783120c8804e9838556163a646113a676997a02e254405f010800a0c783120c8841a1f487aa1eba68e2b892d21e787e63c187ba0a481ee55e805e53b920e56d95ee0818e260d18abe5848846093405f10687ba1f4879e2d38e961f7955e07b841a1ee81ce1f4879e1f98f068c8834645f918242c90f63f183de2be805e04d82c226289d69428ba6578405f4a19256013400b1f487ae01780a2618841a9a387e62b892d21f487ae1ea805e02881b69e698664108fda01082e61e78f06286917681983162de800a4af8a1a4608fc645d8e962e18b5e27e83a642688ce0cf81ee0bb98b628798b10cfcce6013a60e3d389f50c5d1823f1829207b983a0bbd69e0b8c3a69cd4293073837a0ab41b701780a21f487ae1f98f06618856260c405f1f487ae55b87d21eb957610687e63c1a68e2b892d21f487ae017a79a4108fda2d1957a1ea879e06d8b7a002851226299160788e8d002c00a86e8df22a381d23aea60e3d3858e117880506dc41a1f98f061f487ae3f68b4655e8aae1ea879e1ee85121108291017cfda1f487aa1f98f06017962a58994e656295ae2d68dc5017c7d21eb95763f68aae2d189fa10687d21ea87ae01082e61e7a68e1f98f0601781b62de82e210a85120a4a3228e091768198a4644288710b8c7ea2b8813a51683f286ea5c20d28c9621fa4b20c541b710687e63c1a68e01082e63f6805e2ab8b461fa89fa1f487aa1eb8ae24b4879e07387ba144898a0b082ba04d868e50f825215681b621082928e084290a4c9c256741b7078838638692aa74d405f2ab8b46565910a81990ea08ca14258087ba57c404301087d21eb805e237804201787d21eb81b608fc3fe150405f10687d21eba68e2b4923e8cea72e0e383964b4805e04e834a08fa3722948dee0ef831506dc7d21ea87ae010879e1f98f0606d84762d382920cf8ac64f842933c1872e2d38a4a3a582922b184060bb9ca60ea42934fa91aa4fc41b710687d21ea87ae9a380422b487e648fa33a9cb838e0e592d2017813a686834a44c823e2d0a6468dc86c21558a529a791b5010c7d21e7a68e1f987ae1ea80420b8829206d88dd0bae7625a741b73c1841a09581b611f95f60ba833f55e94d23a585e21018e260fb833d0a4c2e2106a68e0108b7a1f987d21ea87ae3f6879e3c18ae29e6a35a410a33a53d838e97192d20d08aa208f836e55b98666188b861e78e96286969e0e9800a1e7917646082923f188ce0f7927207b858e339845e3d388050dbc0e23f6825606d95f62ab957a0dba18643b908e144952257b95fe46845133f68aae3a5833e389955d0dbc98a64581e28a4a1ad0b8e68e0108b7a1f987d20b887ae14e8f060db80a217d43f32b6813e328852e14488ca9bb42e310687d21eb8ae28cea72e0e383964b4834a08fa64615587361cc8ce286b40431f487aa1eb879e9a380420b883f21e2853b14e88f91e2c78a237d69e9d8956d1e2c41a09581b64f8840610acfda2d688de3a589310fcc2e2010841a07387d21ea87ae1e7a68e1f98f060958ae29e6904253d838e89292d20d080e20de81ee0a981e286b8f4e08185560fc858e2c4875219b8e8631c878a23e957606d83a6649993665198be211899e10a478b3f68b5a1e288de3a589325a7478b3f6878a55b83a60f78fbe)))) (q (q (q (ReplayFast.packedGroup 6 0xa38b7259f877a0a48d9a22096662b397da23d9d0a98986250a4c6de388805a2d4913e028841250481e24e6a4d25999b7659a428f017913e012805a59786de3888ac22d4982651c875e36a86c50a2c3fe017427f017805a92e41131f581122c04277017805a2c0411344fa1964469eb5017c276017a81e533405f719805e44f94ae0c1804a552405f44f954a04482760a2953a0179472a078f3253382ea706405f552805e0a493dd017d54a2d3827e094955644f804a54c811209d91da609805e48f94ce371952d09fc1120a2953a2b6913e552804a54c955638982766098b462ab828e53384064f7813a86e838e2a882e60ba8f3251ca1aa09f917626289010bad13e044827604e8a7e0e3a1ba552804a6098ef61f8a1ea42ea09e10c428b44f954a01295325558e2604498262af89c209f94723cc9ee654a4113552954e44f98260128ac254c828e5338346555811242e86e631ea20e45c8a2244d8afe26989ba2708fb60f7954254f8f5254e4113553913e01295320a493de09d98268ce81360b9811251c828a54ba3fa094877a2b586969748ae50a2d13e4a787ae54a411344f954e0a394ce555804a54c8ac23ad81123cd82890a4c406533828fa0782750a2e80e54b427f2d3a63509dd30209d93de552840aa0694cd094cfda44f424f3cf9d7279b418f8d68249062c9d6092417b3539f768078d6a805400700183562b5a18a2dc89fe05e86621258c5a0b2a55a1e190b905ec0060d5807338e86d21c386cd001c3562b589fe001869605e818a9068071062ce3a0d589fe2b5817a1b4916e6a4982642e80721488c8e324813626a89ee71b8f42012a2f105ece3a12784962ec90b9035c0d6098827a76740d7778828e75640070028ad627f835630da18a2dc8cfe00182ca5f0858612582523798ee2035a41a14b810304d8289035c4be002869e56e9a0e6e39b46059a70d001ccfe0028e3a03583562b58b7227f80069f9824e8dc40070628cfe38e8bde03583562b583722dc89fe3798ee23b7800605ea6e62aaa37a2198312983a025001c57a0028c361a795ba6bf9bce6e3818e7228cc209f8c5a6d184c211e883e3fa8ff66938fd28428f72671841e15199b27178006003a37221b810109fdc8a2a48e3a8bb8c6e720849e13c9649063dafe30d9ae23189c826559b462ff91be9c3418b33f80d62dc858e0948ede062818e152977d063cb720358cfe16382523b7818a3b88de60028ad627f835645b8372283818e27a89e256e825604e886e6bf9a0e6f399b213b81063f88f6a7178fd28a1947a720425333f800a38e83562b58b7227f8a4e9f987da093e6e62c78ef24f68f41063c0d62dc8de63b88ede56e818a6f39c8a3579c6d062cad627f835645b818e38e8bde9b98aaa2cfa37a219818a86d4183016842d035cb720d59fa1012cf3a00294723ca9316443800a3ad80d602894ce060804a093973d012c0a2002804a706424f98e824d08fc042171418344380d6028800a09f40d744381820358eb60028ad608fa63a97aa1c632c90ba6018f360939fc20ff96761bc965908fc00a08f827d093cb4e54b954e555953a36a939908fc00a078c41682541277b6a0227c79f3e2ff84cd035d10e04983fe035800a59540d7035812606083fe1ea83561bf927e2b48e322d3800a596967e1d7823e43a97720978f7a59a8d9a0788e8508fc00a105a1424c8a63a59941830028b01049c1260029529049c00a53380d6060812608f800aa01423f0d5928e37b87b61bf8dce2fb8e321b4848600284621198ad227f87d298e839643e871a1c7872232b8a3e299820223a934a2cf8aca278a55a7149a420f694c9049c00a53381820d58e322b48e86002928e1198126a0141e32099319049cc721ed835600287d243e875a1c68a6608085c6346953e0499166136418300294ce0029c19049d556097953d00fc03e55f86f256c403f1b586e6563400b00295aa0028a6a551823e00f800a1e491ce06092620ba403f00281821e4a5d2617812600f800a1e4841a08fa18a3f6a5d242981826309922078403f106800a1e4a5d200f41e332c9746078983a1b99785078cb5e3979f9e44e83ca0f1a0667688a4607394b9049c00a29a9546049800a1e491ce500823e060800a1e491ce04981e2419824e5af82925a7424f08f818200281261e491ce07890661148182002823e0a4a761078d8c21c48b5e09a82f6527412700281821e4a5d2617823e0788fda0028792473818204988b1078c41a00290a6078a5a9049c23e3f68182002841a630879297487d21e790a6093a33a04d81260b98ab60cea3ce0ed82da326856e33fa2d607b825261c98b642798b1094c26a0b8988e62490da3ee424f0dd949a60c423f060800a1e4a5d255b4183498824e0028792473818208f424f0028792473824e060c00a106a5aa3cc90a6094800a96a8f321e4a5d255c82ee106800a96a8f3242987921f4879e06083263f68b460c5432786287f20c995850c5c41a002a5aa) (ReplayFast.packedGroup 6 0x4aa8d3230880220a6831e9f9822a2c3931e16e40237f09eaa7ca9da651e8166008410301d861a17e870e0749fc601d818a18685fa0cf89fe007829a0c78356093823e0408531093c4ea1419ed108fc5fa1c3823e51f8d46541423f1a7825608f824e1918a12049429b0ca86ee01f853208ed78e5ed41d30078a828348ad6120832a01f853231084b280fa579062c34270a415f04480a23ba807603d85da160801e2db815e449a486186870e1c7872280b85fa38e818a12584a631881d206da5e20d79fc5074d7da2db832a074a4ea0268a762469fc6353978e75398d1062c01e01ca0d20d5a481057c0a2176858a16080763ba8cee3ab815e2f68b6e03d8d32062823a3628a420db89462cd9fc635382ea1849f9508ecbda02885da33b858a16080763ba8cfa3ab815e34c8b6e03d801e38d861a1c7823a978837a7f1423b0448eae2f692920d79c29062cbda02885da33b858a16080763ba8eae0578d322db80f615d801e246892a0628e3618681b60b68d76462418b3ab8bda27f8d823628a320db8b3e0ec81120a48b221c58242310830601f911e3d3415f2db801e23685661c783b60ec83a635e818a25140f704480a2176858a303815e3138cca9498bee3cf8d3223680f62db86923fb8946274a6d503dc1120578c4e3328d320288f3e75c801e3038bee94985da160833203d8e3618682da363833a9de807e438a6d61488bb681540f7044815e3138cca34c801e3038bee1c080a20cc8f9e3cf9d7294982e617685821628d9a3828e0e03d829a0c941b354186d6566415f08e815e362a65e0288eae2f68c0e176858215d858a007875a75c81b20dd87c606095610ddc01e02885da162858208ea65e0578e0a75c8f3e0a68d9a2f682e60c980f6811a69a09240f7007875a1a48ca20dd842e589962a58595ea2ac80f50ddc37651b838257680f657543770df83fe0e0970a8f0970d0c9c0a275c875a0fb429b2f68c0e12f8c4232b8f4a2c6889a1a483860cc41b375c8f3e0a485da00787562c58b360ed83b235e81b209084be65e8c410a4de827d586127d042433cf9d720909eaa7ca9da67eb816682f97e290142433cf9d72092825609386127e58ffe7c9415f08ea65e23c8bda02885da1608576007875a38d832612f9d723cf83a60cf870e0b68d8e0a4a6d621b92965f68ab60cc87ea0ce8142026a3ce81483aa0dd82560908182573815e574829a56643ab7aa91c67eb43773cf9d720938646471a009093cf3e75c824e3ff9ed50c9cbda30380a232b8f4a2b68e2a3cf8e8108ec0a21768582007832680b83760e9811202885da0079126316858215d875a1a1823a75c8c2e0ea83da1f183ef54193521c243db007875a1f2818254143ab16f97790ddc112007832680b8c0e02885da160857699da07a0dd87562c883b20e9a4868fd8e6639c83be0c783aa3d3a6ea32b43bf02891890eac1122c88b2e0c78f4e0d4a7064cd43a775c8f3e186437b9f99cce2b481a10ddc01e0c9a02e02885da16087160dd406f007806e320a3f50ddc0a20079d723cf861a921a3f639c8a3e4df836f70a9afe1849bf50d7c3422cf9c8e1919af90d0dafe1919c910cfde827d586467de43270288f3e176910e0c9833e462a6761f383564aca79e9b5433f99d80a24438c0e007a66e39c824a4628f968da4327044910e4498c5a01c835646243172b88e850c1c4be46ba76a12b42f76ea916a69942ef7c89f363579f390badafa7a09ed22cf8d6a2469ec90a4c7a69de83310a3e45e1c3a2890a2d48e1ab93e509fca3e2de42774ef827626989ae4ee42774ef93b6273992d094c60e18542137b18ee27b241e733f8049078c1e261f40df218821203741e3016a681072c10e0e3811200d88a5044c0a204441bf8d18049044d29a47c805a69840a30028049017de9a1949fa9012c04a01797ee06f913d017c04a609805e248860a072404b09d805e44f81120289232016828a59f804a07841cb072811244f8f327bd41bf44697dd012c05e016921a51c965601281be343404b017913e044805a012965e4868b6a09494f60e3a72e0d281e686b4253486831e0c48822079c1e63898e9660982ae04e9666850a4f6439879e66496568b8855e41a41e7486a46e59541cb51c82ea01741130179826044827e072829251c41cb09f81125fb981a0a3805e44f98260bb97f209a82520fd8b7251a87962b581ca25686a21eba3ce04da811072c05e44f828e09f981a04497ee609842e60882ee5fc86de1e883f651a826a0948b721e58ad60d18eaa387892249783d642e83fa0f2936e31e9eb61eb81ca1ac903e40d903a3f1913645e82e28d08f0207b98023468d2634f980d072c5d2187874a7609ebe6b481e60728cb10bbc05e44f827e1ea86a10a3c28e09f967209f910e5fc428f0a3805e044827e51c82eb609829315897ed0a3c27e044805e44f982660697ee59c826a09489222dca196126427f044805e44f982601680a20128b5209f828a597965a38886de)) (q (ReplayFast.packedGroup 6 0x13344f326e89be4e744770168475136c0a21368a5a63644e713998e626b939d139c9ce2699395136c9ba26998d509ad6ce536826a5c144cfa0a807112ec312009408f04e8ae2276808d127c01e12784b3028987d127c0a212744a7028a681127c01e129849e016958112bcf1e2699e2648844a70f5801e9a0449f028801e5ac449b1e09d660969d95121d3ee56086da566447b11e95d5120d62a349960911fcc6e00f447b01699010a6cb9291480260a6809e25144770ff96f50b1d90201682c50d0ce2a38b804d012c34201241130448049119c7b201241c30708049011c046012433f0cf8049039c0e6012433b0ce8049075c1d6012432b0ca8049118da5a012445f499804907ac1ea01242eb0ba8049116d202012445340c8049113e20a012444b9928049111d9b601244438e2804910ad15a012423f08f8049074c1d2012441f6ce8049106cd42012440b33b80490fcccea01243ef16180490fac45a01243e715e80490f6c57201243d315a80490ebc55201243ab15380490e9c446012439b33e80490e2ccf6012438316380490dfc54a01241bb06e8049071c1c601243433a88ede0d0437b0d9a6e5013c04e01241cf07380490ddc0327e9434333d83410dbc3ae009436b0a48e850d7cc5a1dc41130448a550d0c112235422b0448229070c112070422704482250cfc1120f4433b044a7250ccc1120f9414b0448149075c112075432b0448c050c9c1121fb4307044942507ac11207a42eb04491250b3c112168429b04483e90a4c11274d420704482050a3c1128aa427f0448dad093c1128b442430449bdd08fc11224441d3044a60d06dc1120da41b3044a50d063c1123d3418b044a075057c11232740f70448ea502dc112374407f044a1ad018c112874405f044a079013c112810403f0448bed009c112013400b0028022458800b1828626437a02e002809a009834e0cc8a82a0e9cce2dba65d009d0de182862680b8be22f3802634281e6341402700290de009a42a028824a2a0808a18299b6481862680b8bda2f38aa600f8e862068cad00fc00a437802690a80a20928a82022860a66d9206189a02e2f684ba0178f0601f8f4a00f405f03d8aa62a08e8202890de002808a182862680b8bda0178062068834e092804a66d920610c80b5017c0f62a080a2437800a01f808a009860a189a02e2fc83320d3860a09290de189a02e3ab8ef22dd8bf20cc8bda90c99b61f284ba481805d03dc0a22a98a823a095b9018caa62a08e8201d9fa67aa86527f2403f02d80f600f89860ff88fd017c05610e8062017400b18290de18982da002832903dc15e739400b437860a189a02e2f88bce0b68a8203d818a002833aa0e81b6344418b0d4834e2a081120138be22f3833aa0e81b6344824a155a745049c556012410321b8cad03dd0de182862680b8eae0408a9a2a38ebe909a65e437834e182862604980f5057c87a266865279684e67314127002a625040c1121ca8f4e0d48dbd03dc60a43786260b6a02e3ab8b722a0a83a02680ca03d8f422fc40cb0448a9a2a380ca3d3a08a01340f704490de182862680b8a822a98e86588a83a0268b723ab8a9a2a3a48236b83523d38ebe092a2860ac405f017863e18d9ec101bc84a633899e639402301b80222b48101008c0f600880a2176858200780763ba8dd9040c02202885da16081021c39d723cf843d040c06e27f802202885da1609d723cf843e1c7872204092ca3af9c2a6bf86426a841030288f3e75c80f63078022176858299d8102049815e063858210f871e89e415f27c876e790412710f801e049410375c8f3e10f801e0408127462828e443a52d040c43e007a76e3e5839a0d2835694b40f700880a2176858275c8f3e19640730b3920901bc02202885da160801e75c8f3e196843e307a749008c0a2176858200780f601b833200891c22b8838a01d8e0e14c8c42186870e30ea579008c06e03d80a2176858215d801e0089d723cf8072477895d01cc01e383861a363a02e1a786be6218125008c0a2176858203d806e040801e0cc9d723cf8e8a383861a1c787220088bda80b835601c8c621989fc62c28b260d740230289d7217685823cf806e00780f63a28e0e18682da0ce807e31085321c8871e1c3833e0408576162875a0578e3600881b25ec81824d4415f04485820078e8a383861a0b6833a01f85320cf87ea0cc8ab615d858a80b91260d58b7a1b484b2008835e2c98cd22aa88ee25b896a17141030078a9675c8f3e3a28e0e062406f03d80a20408ad201b8a96203406f044806e0408ad203d80a2176858215d858a007815e38c8e2a38ba02e4499d723cf83a60a4819a09f937e4779fc27aa83b294984f2090415f2b480a2203406f0288f3e04481022b480f602885da1608576162801e39f86aa4778e8a2908a9638c9d3680b8cca01b9d720a483b20938241040c11203d80a2176858215d858a00780763ba815e99da65e99b861a0cf870e1c7a02e17e8102332a526) (ReplayFast.packedGroup 6 0x138d5d21be93ed135c1ce15044cb154958112ec8ae945a4f29ee8cb1127c022132447f0d2839500cc02200c42df0b782d219943d32a283d111bc02215740970088626025419f028819d0f3c49e0f344573afa44110de3765b34423028842110bc28e8a740670198539097c25e40989e509fc0b617a862907ed5da56687a253641f709f83a1003c1f600381f9100cdd637e803d0f4ca86281847d0f3dd1673c9cc50e4c9ba13f438769a94d10d7d3ee01694a50c7e6ea0bc42f7611805a55842f30c784b90b8c0a256e4253094a149072c1ca53d82da07442d75c089ba5bd42b357486f64fb429b9179189094cca283b422b145835d01dd7b254180764d4420b0288f45070d18e5bd96f25bf926e5c04167059842d067c19e3c78166576419f57381670709d72059819e5c080223b7845a61141772b88961059dd7256e8f060cf81c2067970275c95ba3c1881e63b81660088175012c04a3bc416775c95ba3c181662b683f20e282923a0416707094a60bc8cf2059843263341f30089009070c19e016846d067c3fe0679d7256e8f0663b8de62dc8eaa069d1623bc419f75c95ba28383f633c81660ff94a60678d9a37a987e0be81c263981a663394b226da3f243090a2458a00200c41a72e3987e0be8852069835638c8fe60b5838652441a72d78a0e51298a206983fa3ee8546819813a28987fa14d41c30ff9d7256e819e37a987e0be8d9a6418cf20598b5e234899645880320f281c2297a409069c3d60b8824a07b81a5070c8d2349899643fa091069c13a2768df214d80920ac419f0ff83f652995ba75c8f060cf41770f28031059c876636415f08a9489025c62a13a407715397b1007c25278640130288545000c0962cb8b2a057a14a007817660a8096057a14a0078b2e05d8b2a1d48a8a27f8096057800222b975e85280a20048eb629c866e3a18075000c15e025817600089fe8c78a060ba892a5d7a14a02880123ad8a862a38a7223184363168c8a05981f281c84e217980a5057c0a20048eb602589fe8c78c322818a7224a83a610282ea385815e25998866f09c7a35a9c69004c02202589fe8c781e600489fe2cba75206940132a18a72004809627fa31e24a88c602883da07083a606781420828401070c9fe025a31e07980a229c80125d78a8a3a181c2852866a01d401300481c202589fe8c78a06179a14a102815d004c1c28d8866a00489fe0258a8e945a07202589fe0a6a31d067ca8629c89de9b140132a28a723a181c28d889fe025a31e02881e60e9990a00498aa1b997b9004c096070a36219a9b9627f80125d799d9025c0960f68001025c09606781f319a81f1059d9da6e59b166609c1e05984d641741f32ca8b2e007a1dd067c096067866e00781c32cb81a72ca83da1d4419f0fb8096070886e2a18a7206788c206982f607c99ba679924a10d97c241b99fa000a0e644b41f307c801269983ce0f442f768080126f0419f02583920f482f6067801268043d327f946d0e4c09607c80a20078b2e2ca89fe15b819e0e983da5eb8752179839267483ce699439300499da14184d267c999e67041f30078455067c2f6004819d069c09607c819e069809507cda02069c0120bd419f66e8a16679409790083920208a8629ca62222d819e0f481a6025a5c601c41a72cb8b2628281160a9819200940730288071067c0a20e4819e3f3814204f8071067e40202580a20e4808207089fe99f814204f8bf6069856a560987607c819e66e456f6a69a020f39c450e4c0a20088a722a188c23068a0627f856e025a40298089fe0e4856a560948261e82f20f299b915bcaf23848c8a013456b15a9a9a18e9c2115ac63e1959a710e4c9fe0698bfa15a420b2cb8b2a2818a0a1d387521f08605070c1c202581c20288a8e29c820a0e491a6050a67d070c1c20f6802207980a22a3955201d94f6082407701d8f466f2801268241c328281c2761829b028820b2cb8b2a2c98a8e2c2807246289de50e83e2082829915acfda5284097025a1d9159dafa6bf8b3d158ce421589eda3939ecd158ce4a3919ed1151c54609245572f58bc6155450f1439191157c63243784e9156c60a189936243745572b48369051c0be0514553016987d13ac0a20789581124c99289844338fca2b2242432b99f8381037c10e03742cf1ef805e1d2849217f803d09ec4be10c42730e28329099ca960b3416b0df85c1029c0a6197816a52a40d7182856102ac0d67629dd20999f49005c0aa00584ea09e9ca902bc0aa006827a02b9ca902ac27202a423b08e8d15153c05a541416f05b80ce009454b063875113ac0ae1e08015108d5d263f84ea10840af1e080ad151d39e016930908ec60a1bb823913ad8fe01695d1126cc1620c415321b81510decb920de429713a9d0109ec27a0999c9909cc27212640ab759829602a4543028824914ed9a680a44ff26d98cd127c6a612784fe79c451385585cd142c4ce0ef449f14286a5008c49e4588021133e25608580a2))) (q (q (ReplayFast.packedGroup 6 0x536807e9a080060118f060238076037850604296fe2b5a5ea5b38b722b580063c1850698490ee26c812e221842104be33a1f6a519042c2fa8d340df028824a462807e011807604d94da00c80060238f069a08ade8f496ce0b5810a09a80de5bf410b04da33a29f81a9037c0a23c194da5c08b521088ac21b78e2208ca4d218b90ea3668c72420a83a89987fa12496f901fc0a2037810a01d807e4628ade092813a9b394da06780560b583c604b96fe0c8a392074885504bc0a2462824a04e9702861816643a842281983a261ba1e9042c0a2037824a04b9189037c0a25c0824a462803214181c203780768ce810a0b986e2067a34d070c19e028918a48f80325c0850626c81c209240df02894da5c0918a10881ca86281823c980dd072c0a214180325c089b2092918a06781c1059c0a204e8ade8da96ce2aba222861412f04e8ade9b3a79e04b83520ce845101fc0a253697022d4807e0598421070c0a21b8a18643b908e2ab85063d7a34e0b9a33a01d8c7e8cb888d011c0a25369702092918a00c80063c1808e07082d6011807e5b3850689c8fe631f8abe98480e20b990ee8d3908e5bf888e1fea519070c0a25368032462824a05a800501fc0a2092807e462416b0288f41059c0a2462824a04e8ade12f97023c1a36a5b38ed20b5902d037c0a21089702462803214181c211a90ee434a3425b3a1c69a08daa9bf408f0288f3d01fc0a201f8166536407f028813a89c8f0601f98a25c0821a011847a03584c901fc0a204ea27201696ce0118f3d014c0a25034047028816605a9af2028803205a8b6612f869e0238f0605980521e782361e8838601f96fa349898e141813a29f80a2349898e1418eaa1108046107841a2cb83b6037a1865bf831e75040df107837e2348ae243990ea544908207b844e11887060fa85fe128407f10683b601f408f028839226e899602398e5014ce2600c816a2d984be3c181662b88052234915e34995a25cb85063c0884207b813a45d843642082ae071837e113a78e9e69d860744053028816a05980525be83fe63940530288e2600c816a2d984be3c1816609582069a0808e1418c7e3aa80de5c0922a48ba4f62afa6122bd8e9a3a7a41e43a8d1a34890820e18802087837e82a844e1708f924008052003912e77340df02886d612f834669a837e037803a00b834a15281ca0ca40df0df821e2e38e261a78f062b8807e15485d28d8860636386b22f6903a0c0917a9f385c101fc21e2e38ae22cb83ba01f8a7e0ab81d217f80dd081cae29e68dea19e92d208180262398193009818e0748126064416b028869e3c1816600c8e3e3ad825647b91ea57395da53681fa2df8b4a26e8e260d182f643990ea3ed90366649e2642097d23c095c62bf8aee2bd8cbe346808e0f785062af8802432816a3a68d2282a8bc221395825589052448a0b237a837e1d88dba151416b02883461b595621ad847208781690bdc0a226e8f06929a6122978506568808e57142c702895da0169905059c0a22b883321f182f500cc0a211d98d9001c0068968611001c0a200181665c0833e00c84220678ecd00cc0a205980320018eaa0f283c60b198ee10c85050cfc0a25c0819e3b384220cf8dca17c44370289a690b1cb7237981a5001c0a213a80320f283c60598b6601683fe3aa82c604e819e26e84365bf8b7287981a60448d9a3798006108a5725b34437028a18618ea28e43a87fa108908214d96fa234890d0b1c19e02885062af88f2984a34e43b96fe434838a4458d9a379862610d842100cc0a205988f213a803217a805a0ff970e18f85060b184aa108a51a1f69d4112ac03298490ee4348e1e12a807604d805518fc13a01542c716986e1097c13a141416713a81821d78165060c0a20b14167028819e059805606083fe04e970e5c285062af825d18ecaae8ab46370508505189c0a20018f4204440d3028819e1d180d1188e36e141461f46b8075186ccb688b447b02884790d7c0a20d746173098d01177c0a25584507028861614185dd185c0a263345a721b88f21ffa6a2169461302882f5141c0a214140770288075076c0a2076460f7e4862279245ff0d4a10101bc0a201b45fb0288ecd17dc0a23d945f31f8804d11dc47657040b70289d7101ac0b69de402300880690ddc0220dd404b00880490b3c0220b3455b0088559152c022152445b0088459044c0220444047008804517ac0221a245e300887f5015c02201544f700884f503fc02203f44df00884dd07ac02207a45db00886750cac0220ca45cf0088625113c022113424f008824d111c022111401f008801d107c02210745bb008976116bc02278145a70089fd5168c0226e7458f0089c4d162c02278f4587008874d160c0227f6457b0089f5d15dc0227fa45730089e7515bc0227d6456b0089f05157c0227ab45530088751153c0221d045470089f2d14ec0227d145170089db5141d8ce01695bd13fc0220ec87c61d343830088381062e45e05b8189) (ReplayFast.packedGroup 6 0x728826272c404b83d80720128f86324a31e375804d012c072012809e852a2ea83d8c328c78c9205a8111012e31e0278c32931a60601ca0f619a804a02883423228271012c04a83d807230c80f63228169012c3a68c7a0f62b3807601c8cc60278c32931804a07c822a202819e8db84da7db9fba1349f1501cc0728c7a0f62b3809e30ca4c601880aa030811205081a62c781460e9842201d82e231e9fc20339f71051e31e83d8ace000a14a14b8146198414383d8c328c780c20448ace02a80720188f8637f852e1258c6206882e27f140c33b88eda0304017005813b0ad8011030e31e0278c32931a0f62b380a202acde60d08e8501cc0620e3a31e862809e30ca4c60b2a0f62b3895a01c40a305a81a501ce31e0bca0f6018a06e2a683ee3aa80c605f8185018c086018807230ca31e83da4c686281420b24073018a4f202180a2366a29604e814222880763b8819e092807208440a3018a4f20fc838a412a7de2b5813a05088a201d8276108819e092816a15880737ee84fa8044063412a7de028834a22588a293c806208f8f560d983bd018cace0e283f209d84223e0807204f811601d80a60188c7a8a084da7ec40a39f780860e2a4c641283f202880aa3b8819a379840206781fe06880c107fc19e2b389fe0de830a04f823a030c3767aa9e3219384e902acace92085ce106828a10484b1028e4f20218c32000a31e83da5429318ace22583f207f80c202a80a209d81a208f8f560d9830909dcde60da40ab02a8b8e09d9c1102acace02a8f560518ee2067824a7ee4147572a60502ac3f20a480120fb80aa0b8824a7ec9fba7d28eda3b88d529819fb63be8971030c0120fb834a0e9814699a80c202a41ff0f683ee83da31e0218c32931a54204f81163e1832a98180620ae81fe0ef41d3027818e11541c301681a9022c19e17e401b0eb8019014c0520704043095854100ecade141401b0a78cca0e0803a006a696074401b0a7804200e8cd23328be22f58bca0e08076067808a32ba5de0ba804e07484da0239b060069f6e13b9ec9022c19e3328be22f5817a013808d010cbe22f5804e0a78cca0e082a2170803a0a58bd6074848a01d80b609e403b0108cce3348be22f5803a00b8a0a01380b613f854a06385ee022876a0239aa2159858e19384a5022ccce13f83822f58be2013829e02282aa0e089422de829b89b83bd022c29e3348cca993838200e89422f58be2013829e0958296332808a17084b612f80b602384da064c2ee7db8ffe805408b0e089422f58be2013829a2dea26e14240433338382022804200e82da15240432f88bd60138cca0e0808a0a780421708cd2064848a01d80b60a58bd609ec08e09e429f33384fe15042970a58cca0e0829a1ef85c50a6c40a92842972f5825a9b6829a0a58cdd0a6ccca2f58bca0e082ce1ef83b616f85c605b808a11b4297096807639b819e310425b14c8076090c3ce14386a60a59cd106dc52618741ab0ff800502cddf67719f1a02ca6de06b418b0238055058c8c2141415b0d781a903fdcfa764825a77640cf14089c9031c2ae0568011030c292185823e029407b2a081b64cc406f0d38161008e0b6008806e03f80120af807a0308b9201d849e6c88e7639b8e6a090855a10c863218a808a176818a27f86ba4cc40c3008806e03f80120af807a519a0b601d849e6c88c5a39d9cb60efa36a761960d01ec46201bc0ce01ca0b601d82aa033802201e83be01b835a15781d213080c215a407b0aa856e01bc3be0d681ba0aa807a074828e04580c60f8a64201b40cf01d802282d80ce0aa813a141829a3038f9672e8c563169e62260806d0a6cc7e16089b60738031033c02229b8541008e0b60088076033869a8e9a4a22b7840a0e681e6150829e082834e168829a0a4a24610740cf03380710a7c5ca004429b0a6856d033c4f612780ce6c3a2726c8429b15c80ba5f5836e15e402382d829e0a8829a14185b20089cb631684750a6c29e82d829a11a8477127807511ac29e0a888be0339b0e6c899aa0a7a2729df83bd0a6c29e82d8092118807612780ce6c39b22316816e3b0a2720a6446382d84f601d436f13e8539058c35a0db40677c59dba77c9fba7ff9eca0588c0a1318065114c35200943eb99e83810ccc852141424b0fa833a2738331060c18209240a3028894d110c0a2138443302884c90a6c0a20a642b302882b108dc0a208d41fb02881f9107c0a2139441b0289581029c0a2029423b02882390fac0a213c43df0288485078c0a207843cb02898450e4c0a24e141a302881a1055c0a205543870288da50d2c0a2702433f028944d0cec0a2636433302893910c7c0a2571430302896f90bec0a263942f702895cd0b5c0a2566426b02893ed092c0a2575423302891ed086c0a247a420702894d9072c0a25c041c3028970d06ac0a25084167028984d04bc0a2641410b02898a1037dcbe14a807501fc3b20ef40472b685d5000c9fe000a0ed001c0a200c918a0929702)) (q (ReplayFast.packedGroup 6 0x2e83ba3af40bb30c809e06580260d4839e030a1c208a407f076807e029834a0278c32000816205f892624580ea08a8b3e0ec818e0ef809e30c81960d4a05901fc0ba029807e0a2a23a30c809e065817e249822a032a05901fc0a60d2800203b8926245807e2cf40ef02e828903ac09e000892624582625fe80ed02ec0a60d2809e00080ea2db97fa02e891609880ef2cf842e063810e0ef40bb02780ee06380ba05840ef0d280020298ebd03ac0a60d2809e30c800208a811607440a703a80a60ae825e142819903ac92a0298eaa0e98c32067808e03c80ea01d811e03b40f33aa808e24a80a60e98132067807603bc5ca0fb81c214f40eb3aa808e06783a603a807610885ca88040eb2ce8b120998e89029c14e0e98c32027822a0178eaa0298c520848df602dc08e1e940a70e98eaa02d807631f80a6017808e0e9807623c860a7529f9203b80ea03c81ce77081ae3df8fa20889e4a4d683227f085560a040a73aa8b1219b866a1799f8274480a602382127f0414f0e98c32027822a01d805e3aa834a00080b60a1827a053a82e2b58212108820a02f822e38e820d0a1c92a3aa83a6073834a0a9807631f80b6023821a270a01102cc08a072402300880b1019c0220194283008844109ac0220ac41fb00881f9092c022120424700883dd08dc0220e442330088385088c0220bf41af00881ad086c0220bd420f00882d5081c02209a41f70088231078c02208641cb0088205071ddca754828680641c3766828674141bf26882b506ac59a06d419b00885dd065c03a2b58229062c72616e415b008831d03fc5ae15d9e461939ecd002c35600240c303f80c104bc19a0e341130858275035c1be06040c30448025016c3aa65740230b3802201640a302a8315016c05a05680c20fe825e17d4023008818206780a207882ce03083fe03540a3056805a00e82c20c6830e02880c2088a312044806d028c12e016815a0fe825e01a80a2042412f10882c202284ce030c05a05681ca001841606a40a30b0820206e80c501ac35204383a1016c0a22ac8022060815a0b0819e01681ee01a8202087820e030842204b82fa04284ea25290c642d8af642a8fad04bc0c210882c2016806a083821e0808216008818205680a22d7819e0ff830294490ea819894a078810b9e680260c681220e340c30b0805a01a821e08581ee00881820288b5e067808a072830294490e643a90aa8199772381895501ac2c210581f5016c2c2133805a072808a10883fa0428032008818205682c2067812e0be88da09b80c225f897a035808e34a8a9e01a81e104bc05a07283fa042803204b81ce031412f211899e01681ca0fe80a22ac815a06780e201c807631f888a4219e2604b41630738275016c4160ff810a00c815a01680a22d7819e85090ee42381ce0318276038807209b80762ea8301042c8f2070812e0288022060819e3a58a1d008c2c206282ca058818a079833a04b815a0b0819e02283fa108802289c8196042821e7c482f9008c16206281e60ce89b60fe815a028819e0388072018807631f878e5db8d9a0b983c60f0824a00884dd065c16206281e60ce808a10889b60f580a21ff812e0568b5e067a272031810a08d81963898906091416306281e60ce812e05680a22d78a0e0b0819e00e82ce072808a0fe8422097a272042823638982820be84da78988d25cb95a242581ee210837e031844e07181ba8c7816202a83360a884520e74283087814609c41f70fe82c906ac25e0ae418b01681e606a415b0af8159028c2be028815b0cf8159028c2c641682ce072818a862808e50d80a1062c2ce07282c206784b203581822dc8eaa0fe808a06284229469d42026806207d82810b3c4ce0b042cb13381c90b1c05a0ff82c61b8428389b8282031820200942c701681aa105818b0b081e620a819e0df81ce023818a0c8885616283c2145418b06084ea0ca875e01c81890b0c61210d42bf104840e0fd81ca0f282160fd81ca89583c90aec17e0a242b727182f9093c09209342af24a80f9040cc4e04042ab24f83810a9c49a12e42a30c3847d0a7c33205181f10a5c33205189810a2c1ce004428308380c5095c332260414f095814d09ec2563c240130b0801109dc2ba00442730af801105fc17e0044147051801104ac12a004413f04f8011045c116004425f0978011073c1ce004426f2758011098c2a6004421f0878011085c216004420f083801106ec1ba00441c70718011043c10e00441230488011080c202004424b28385a508fcb4a124414f21b814d08ec86e20b422b21b8839084c86e32c41ff231850507cc8ba14141a72278505068c8a21414187205850505fc9de1414147276850504ac12a1414143224850504fc13e1414137322850504cc8ae141411f22a8505045c1161414113047850503fc13214140f72b38505039cada14140cf10a80e5030c85e9b840ab3288505014c2c601440a3022842101cc136004404f03f804e09b8282758404f) (ReplayFast.packedGroup 6 0x3a48fc21168165003c42236a84ea36681ca3ad820a08c800e00b81d9003c1f6078819a2d889ba24b90ea5dc90e6664821641ea1ce01480162e088367798f92003402f96e832200d4003308a5e21888002949402b0008031009ce9603540230278219006c00238c803289c8072043825e0488fe62b882e607aa34e41982f206e81260ca401708186ea08340030668002004c4ce0104003079800205f801201d8c7e060819e09b898a073815a086801694280e243980c607b95120144017067815a086861a9424013066800202381ce12f826e08d80121028d32317845e060819e13a850a133821a014a13e0728b4e371820d004c00206788f224d9f76771851206b400701a8109000c19a079800600a81ce001800206a8381000c1ce0f680021198f9a16185b609d400730381ce005801a3d2821244a8c56001802200483be04a80cd008c03a09781f1006c1ce0068072004401b12f81e6005820a0738c0e23c8012147813e1469cda30d8c4e3158006386801a067806600889c2092401b08583bd005c1ce11181ce0058082004401707383da0008466006802e30380160398ae204080126c18151006c20287240170738c0e10282920f6832a0d2800200f80163e68466009801a19b80ba07783bd00fcb0a2c98945006c1ce0ca834a005801900bc1ce1478011006c32a009857e0ba82de906401702fa04a04e4007005801a001801e00ac19e0238179001c01a0018002090401f0798061006c01a00184be084801a00184be3088caa04c8002006819e0018c5a05a8439006c002016801e30880460018002006a4f285880fa27f813600a829200f8dce11b813612f80020069962029933201e827e0d5842500ac01e0058c2203ea16227fa4f2011819e001800265a843a39a8e6e79880a611b82d205784d9007c19e00180160008086026805e10e816a39b846d001c02a112800600a800201d85223088002007804e018802e0fa404f27f80862e48016308800200682aa48783aa0a3804e015a41a21a803e0c98d823638095013c00206d401f0218b923088002006801e945a1620f4893a2479271001c02a005800201d806e00182aa16784d60134007000806e005807e0378382024a2ea108808a001407f0f9859e013406f0008446000802e016c37e0aa405728a8a2e11b402f0218c2203ea4a204f805a170402b0058c22000805e01585aa16483820aa80fa00b807604f802a657402f0008016017805600b85aa0058002017859200580020e0806e01081b901bc2aa6cb8381017c0920218382165804d015c02e0008056017837e00785c60a6816d017c93e0f9a4a217140570008445013c0ae04e402f017801630880020068076123803e01385920e082aa01b81ba00b8d8601f402f16a85920e0809230882aa03e8256007848e00f8a062e4802e015407f123803e364809501bc09203e801665780cd013c016000814a02480860e085960138139017c05e1238075017c79e3088002006803e01d848a0df854e01786020938381015c092657817263c402f28d8a3a11b401f5d78381005c01606981a20008259005c01e108807e0008c76005892a03ea28630a802d005c92a005402f03f806d005d9be2e38086024802e007807e0678002308823a00580c627f8eaa2dc832e1ce8b3e0158dfe3b8843e13a405705a85e100bc00200b805501bc63213a401f015801e000802f0248381007c07e000892a01b8c2a03e823a00b8df6373801e1cfa52e0628fe60ef406f01f8037000846d007c01e13a8df619f402b00a8036076806e010409f10181c901fc09a015cc220ab401703e80920fa4003012808e067807e000a14a0278c320058056147892a0289fba7f08d6a7d540a313a824609a8046885405700081da00581ce24a8011005c07e8528002076804a06084be0278c321fe80fa005819e086803226e83da9498191005c19e2628146081821a00c815a2b1a506968823d000c0aa24a800202a88f201f84ea30c809e012a14a0fb840a005822a015829202d40570678182108820a36aa01a2708219005c19e060837212f863600584220828daa0719d52772810639881ad005c292028400330c809e065807e012a14a00083ee0158e0e08a8252036a6ca18d81fe36180162a4a1f206c8455015c0aa1028c3201f804a8528056373803e0238175015ca4202a8186067807e13a804a10894868df820a3fb8c76030860e01540ab01fa14a30c809e03e8636065a31201fa14a30c809e03e80b218d80aa29f812e0c5404b0798049030c07e85280720108c32027807e852863603e822a046851e01c81960d3806e0e58306290831208981be102892a055836a034407f01f80ca02cc0b2108407f030834e01fa31e0c88c3202780fa03d8395032c07e8c7923e030c07e8c7809e0e983be07680c20328199033c11208581ba0d682720458025032c7c680f8216917836207540c31f080cd02ed35a19ba289029ce860508aa901fc07e88e80020d280a6))))) (q (ReplayFast.packedGroup 3 0x14802a0668016a0a8b86072837e000906627e8b56067821a004808a26ea18612b8aae10890e6056801a40d821e08381fa389834690790ca346884281785c20a5800611c926e8d384ea19286b5000c19a0008182005a82a072a18a13a808a108a51a379801e012800a0e8400300a8eb60668016a0a81ca3a58f0e2d8821a023800e26e8b820568012000a50a43990ea66497725f48ec6422820d005c01608140030978001005c02200a819e08689ba2b1a4a6439819a009a8261e68159000c0e605180020a7400f08684220228422072800e2d889ba24b90ea5dc8ec6) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  intro h16 h22 h23 h32 h56 h78 h81 h88 h92 h93 h112 h118 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30763 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 2 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u16 Z782 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1743,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),Z1743,Z1743⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z165,(zb 48 1 (by decide)),Z165,Z165⟩,⟨Z1006,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨(R Z1964 u54 54),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u112 112),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R (R u118 Z2781 118) u120 120),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨Z329,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z329,Z329⟩,⟨(R u93 Z1299 93),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2992,(zp false [9,17,29] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z483,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z483,Z483⟩,⟨(R Z1435 u32 32),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2312 45),(zp false [18,20] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3236,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 27 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z908 u22 22),(zp true [11,19,25] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1784,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u32 32),Z1784,Z1784⟩,⟨bk49.2.1.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z187,(m.conC 8 (by decide)),Z187,Z187⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u118 Z1989 118),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u127 127),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R (R Z2838 u120 120) u127 127),(zp false [3,39,57] [] 0 0 (by decide)),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z348,(zp true [14,41] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1321,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1321,Z1321⟩,⟨Z2201,(zp false [6,39] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z3063,(zp false [9,39,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z512,(zp true [7,14,61] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u93 Z1513 93),(zp true [14,41,61] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2329,(zp false [18,63] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z960,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z960,Z960⟩,⟨Z1856,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1856,Z1856⟩,⟨Z2648,(zp false [51,63] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u118 Z1139 118),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2047,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z2047,Z2047⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z365,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z365,Z365⟩,⟨Z1353,(R (zp true [14,22,25] [] 0 0 (by decide)) u23 23),Z1353,Z1353⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3101 u92 92),(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1552 93),(R (zp true [19,22,38] [] 0 0 (by decide)) u23 23),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3376,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z990,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z990,Z990⟩,⟨Z1887,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1887,Z1887⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z283,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z283,Z283⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2066 56),(zp false [5,18] [40] 1 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2971,(zp false [5,51,63] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [41,59] [32] 0 1 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1407 u92 92),(zp true [14,25,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3177,(zp false [17,30,57] [] 0 0 (by decide)),Z3177,Z3177⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1610 93),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2505 49),(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 23 0 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u16 Z790 16),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1756,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z173,(m.conC 3 (by decide)),Z173,Z173⟩,⟨Z1018,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨(R Z1969 u54 54),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u127 127),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2785 118),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z333,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),Z333,Z333⟩,⟨Z1309,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2169,(zp false [6,9] [40] 1 0 (by decide)),Z2169,Z2169⟩,⟨Z2996,(zp false [9,18,29] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z489,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨(R u93 Z1494 93),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.2.1.1.1.1,(zp false [18,24] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3267,(zp false [18,39,51] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,(zb 29 2 (by decide)),Z35,Z35⟩,⟨Z923,(zp true [11,19,59] [] 0 0 (by decide)),Z923,Z923⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z191,(m.conC 1 (by decide)),Z191,Z191⟩,⟨Z1072,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),Z1072,Z1072⟩,⟨Z2017,(R (zp false [23] [40,46] 1 0 (by decide)) u88 88),Z2017,Z2017⟩,⟨(R u56 Z2847 56),(zp false [3,57,63] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z352,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),Z352,Z352⟩,⟨Z1325,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1325,Z1325⟩,⟨Z2205,(zp false [9,17] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z3073,(zp false [9,57,63] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,19,38] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1517 93),(zp true [14,59,61] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk45.2.1.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3321,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 35 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z970,(zp true [11,25,59] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1866,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1866,Z1866⟩,⟨Z2664,(zp false [57,63] [46] 0 1 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z244,(zp true [7,14] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1185,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨Z2051,(zp false [3,39] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1357 u92 92),(R (zp true [14,22,37] [] 0 0 (by decide)) u23 23),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,51] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3105,(zp false [17,24,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1560,(zp true [19,25,41] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3385,(zp false [24,51,63] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z994,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u23 23) u78 78),Z994,Z994⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [3,17,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z292,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z292,Z292⟩,⟨Z1254,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),Z1254,Z1254⟩,⟨Z2076,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z2076,Z2076⟩,⟨Z2976,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2976,Z2976⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [47,62] [32] 0 1 (by decide)) u112 112) u127 127),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1411 u92 92),(zp true [14,26,35] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3182 u54 54),(zp false [17,51,63] [] 0 0 (by decide)),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z696,(R (zp true [7,61,62] [] 0 0 (by decide)) u127 127),Z696,Z696⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u23 23),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3489,(zp false [29,33,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 24 0 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1772,(R (R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112) u127 127),Z1772,Z1772⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z178,(zb 57 0 (by decide)),Z178,Z178⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u118 Z1979 118),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u56 Z2792 56),(zp false [3,29,33] [] 0 0 (by decide)),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z340,(zp true [14,25] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1313,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1313,Z1313⟩,⟨Z2178,(zp false [6,18] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),Z501,Z501⟩,⟨(R u93 Z1499 93),(zp true [14,37,59] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk109.2.1.1.1.2,(zp false [18,29] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u56 Z3275 56),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 30 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z931 u81 81),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 61 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u93 Z1083 93),(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u23 23) u32 32) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2026,(zp false [3,17] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2857 56),(zp false [5,6,30] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z356,(R (zp true [22,25] [32] 0 1 (by decide)) u23 23),Z356,Z356⟩,⟨Z1339,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z1339,Z1339⟩,⟨bk43.2.1.1.1.1,(zp false [9,20] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3078,(zp false [17,18,39] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3328,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,(zb 37 3 (by decide)),Z87,Z87⟩,⟨Z981,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z981,Z981⟩,⟨Z1876,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1876,Z1876⟩,⟨Z2674,(zp false [3,5,30] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R Z268 u22 22),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1189,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2056,(zp false [3,54] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2957,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2957,Z2957⟩⟩,⟨⟨Z383,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u127 127),Z383,Z383⟩,⟨Z1361,(R (zp true [14,22,59] [] 0 0 (by decide)) u23 23),Z1361,Z1361⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,63] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1591,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1591,Z1591⟩,⟨bk49.1.1.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3415,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,(m.conC 4 (by decide)),Z141,Z141⟩,⟨Z998,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1279 u29 29),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [5,29] [46] 0 1 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2983,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2983,Z2983⟩⟩,⟨⟨Z455,(zp true [7,11,14] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1421,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1421,Z1421⟩,⟨bk107.2.2.1.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u118 Z3195 118),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u23 23),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.1.1.1,(zp false [24,39] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3496,(zp false [29,39,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z904 u22 22),(zp true [11,14,61] [] 0 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1779,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u23 23) u112 112),Z1779,Z1779⟩,⟨bk113.1.2.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z182,(m.conC 2 (by decide)),Z182,Z182⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u118 Z1983 118),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [3,30,39] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z344,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),Z344,Z344⟩,⟨Z1317,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),Z1317,Z1317⟩,⟨Z2197,(zp false [6,24] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1506 93),(zp true [14,38,61] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3303,(zp false [20,29,63] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z936,(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),Z936,Z936⟩,⟨Z1838,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1838,Z1838⟩,⟨Z2628,(zp false [51,54] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 6 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u118 Z1128 118),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2038,(zp false [3,20] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u56 (R Z2861 u54 54) 56),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z360,(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u112 112),Z360,Z360⟩,⟨Z1343,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1343,Z1343⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3092,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z565,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u32 32),Z565,Z565⟩,⟨(R u93 Z1546 93),(R (zp true [19,22,25] [] 0 0 (by decide)) u23 23),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk109.2.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3357,(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z985 u81 81),(zp true [11,41,59] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1882,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1882,Z1882⟩,⟨(R Z2679 u120 120),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z272 u22 22),(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1193,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z2060,(zp false [3,63] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2962,(zp false [5,29,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z401 u80 80),(zp true [37,38] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1383,(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),Z1383,Z1383⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [17,29,51] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1601 93),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3452,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z161,(zb 47 3 (by decide)),Z161,Z161⟩,⟨Z1002,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Z1002,Z1002⟩,⟨Z1943,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1943,Z1943⟩,⟨(R u118 Z2777 118),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z323 u23 23),(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u93 Z1287 93),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [5,51] [40] 1 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2987,(zp false [6,39,63] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨Z472,(zp true [7,11,41] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1428,(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),Z1428,Z1428⟩,⟨bk45.1.2.1.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3207,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3207,Z3207⟩⟩,⟨⟨Z776,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(zp false [24,63] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3503,(zp false [29,54,63] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 3 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u16 Z784 16),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1753,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Z1753,Z1753⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z166,(zb 48 2 (by decide)),Z166,Z166⟩,⟨Z1007,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z1007,Z1007⟩,⟨Z1965,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112) u127 127),Z1965,Z1965⟩,⟨(R (R u118 Z2782 118) u120 120),(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨Z330,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z330,Z330⟩,⟨(R Z1304 u81 81),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2993,(zp false [9,17,51] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z484,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u23 23) u78 78),Z484,Z484⟩,⟨(R Z1438 u32 32),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨bk109.1.2.2.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3264,(zp false [18,29,39] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 27 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z920,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z920,Z920⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u32 32) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z188,(zb 59 3 (by decide)),Z188,Z188⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1991,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u127 127),Z1991,Z1991⟩,⟨(R Z2839 u127 127),(zp false [3,39,63] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z349,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z349,Z349⟩,⟨Z1322,(zp true [14,19,41] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2202,(zp false [6,51] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z3065,(zp false [9,51,57] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1514 93),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [18,63] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z967,(zp true [11,25,35] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1858,(R (zp true [25,31,61] [] 0 0 (by decide)) u32 32),Z1858,Z1858⟩,⟨Z2652,(zp false [54,57] [40] 1 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u118 Z1140 118),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2048,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2048,Z2048⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z366,(zp true [25,61] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R Z1354 u92 92),(R (zp true [14,22,26] [] 0 0 (by decide)) u23 23),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,33] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3102 u92 92),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z593,Z593⟩,⟨(R u93 Z1554 93),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [20,57] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3378,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z991,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z991,Z991⟩,⟨Z1888,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1888,Z1888⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z285,(zp true [11,59] [32] 0 1 (by decide)),Z285,Z285⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2067,(zp false [5,18] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2972,(zp false [5,54,63] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [41,61] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1408 u92 92),(zp true [14,25,61] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,29] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3179 u54 54),(zp false [17,39,57] [] 0 0 (by decide)),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1612 93),(zp true [19,41,59] [] 0 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3465,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 23 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨(R u16 Z792 16),(R (zp true [11,14,22] [] 0 0 (by decide)) u23 23),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1768,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z174,(zb 55 0 (by decide)),Z174,Z174⟩,⟨Z1019,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1970,(zp true [35,37,38] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R (R u118 Z2786 118) u120 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨Z334,(zp true [14,19] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1310,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1310,Z1310⟩,⟨Z2175,(zp false [6,17] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2997,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z495,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨(R u93 Z1495 93),(zp true [14,35,61] [] 0 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.1.2.2.1.2,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u56 Z3269 56),(zp false [18,39,63] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 29 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z924,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u22 22) u23 23),Z924,Z924⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z192,(zb 61 0 (by decide)),Z192,Z192⟩,⟨(R u93 Z1076 93),(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2018,(zp false [3,6] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2848 56),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z353,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z353,Z353⟩,⟨Z1326,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u22 22) u23 23),Z1326,Z1326⟩,⟨Z2206,(zp false [9,18] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3074,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3074,Z3074⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1518 93),(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk45.2.1.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3322,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z971,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z971,Z971⟩,⟨Z1867,(zp true [25,41,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2668,(zp false [3,5,6] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z247,(R (zp true [7,22] [32] 0 1 (by decide)) u23 23),Z247,Z247⟩,⟨Z1186,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127),Z1186,Z1186⟩,⟨(R u56 Z2052 56),(zp false [3,39] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2942,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z372,(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u112 112),Z372,Z372⟩,⟨Z1358,(R (zp true [14,22,38] [] 0 0 (by decide)) u23 23),Z1358,Z1358⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1563,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1563,Z1563⟩,⟨(R u16 Z2453 16),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3388,(zp false [24,54,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z995,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [3,17,63] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [13,21] [32] 0 0 (by decide)) u22 22) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1275 u29 29),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2079,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z2079,Z2079⟩,⟨Z2978,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2978,Z2978⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1415,(zp true [14,26,37] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.1.2.1.1,(zp false [17,33] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3184 u54 54),(zp false [17,54,63] [] 0 0 (by decide)),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z724,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R (zp true [21,22,26] [] 0 0 (by decide)) u22 22) u23 23),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk113.1.1.2.1.2.2,(zp false [24,29] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3491,(zp false [29,33,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 24 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1774,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u127 127),Z1774,Z1774⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z179,(zb 57 2 (by decide)),Z179,Z179⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1980,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Z1980,Z1980⟩,⟨(R u56 Z2795 56),(zp false [3,29,39] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z341,(zp true [14,26] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1314,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1314,Z1314⟩,⟨Z2180,(zp false [6,20] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z505,(R (zp true [7,14,22] [] 0 0 (by decide)) u23 23),Z505,Z505⟩,⟨(R u93 Z1503 93),(zp true [14,37,61] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,33] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3276,(zp false [20,24,63] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z932 u81 81),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨bk107.1.2.1.1.1,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u112 112) u127 127),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 61 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1091 u81 81),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u23 23) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2032,(zp false [3,18] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2858 56),(zp false [5,6,39] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z357,(R (zp true [22,26] [32] 0 1 (by decide)) u23 23),Z357,Z357⟩,⟨Z1340,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),Z1340,Z1340⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3080,(zp false [17,18,51] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,21,35] [] 0 0 (by decide)) u22 22),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.1.1,(zp false [20,33] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3351,(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,(zb 37 4 (by decide)),Z88,Z88⟩,⟨Z982,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z982,Z982⟩,⟨Z1877,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),Z1877,Z1877⟩,⟨(R Z2675 u120 120),(zp false [3,5,39] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z269,(zp true [11,14] [32] 0 1 (by decide)),Z269,Z269⟩,⟨Z1190,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨(R u56 Z2057 56),(zp false [3,54] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2958,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z386,(zp true [35,37] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1362,(R (zp true [14,22,61] [] 0 0 (by decide)) u23 23),Z1362,Z1362⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,18] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),(zp true [19,26,59] [] 0 0 (by decide)),(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3417,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z149,(zb 47 0 (by decide)),Z149,Z149⟩,⟨Z999,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z999,Z999⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2097 u112 112),(zp false [5,33] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2984,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),Z2984,Z2984⟩⟩,⟨⟨Z459,(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),Z459,Z459⟩,⟨Z1422,(zp true [14,26,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk45.1.2.2.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3197,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.2.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3498,(zp false [29,51,54] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z905 u22 22),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1780,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u32 32),Z1780,Z1780⟩,⟨Z2575,(zp false [29,39] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z184,(zb 59 0 (by decide)),Z184,Z184⟩,⟨Z1042,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u22 22) u32 32) u78 78),Z1042,Z1042⟩,⟨(R u118 Z1985 118),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [3,33,39] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z345,(zp true [14,35] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1318,(R (zp true [14,19,21] [] 0 0 (by decide)) u22 22),Z1318,Z1318⟩,⟨Z2198,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2198,Z2198⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z509,(zp true [7,14,41] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R u93 Z1507 93),(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.1.1.2,(zp false [18,51] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R (R (R Z3311 u112 112) u120 120) u127 127),(zp false [20,39,63] [] 0 0 (by decide)),(R (R (R Z3311 u112 112) u120 120) u127 127),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z957 u23 23),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u32 32),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1849,(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),Z1849,Z1849⟩,⟨(R u56 Z2645 56),(zp false [51,54] [46] 0 1 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 62 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u118 Z1130 118),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u23 23) u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2043,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z2043,Z2043⟩,⟨(R u56 (R Z2866 u54 54) 56),(zp false [5,9,29] [] 0 0 (by decide)),(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [22,59] [32] 0 1 (by decide)) u23 23),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1350,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1350,Z1350⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3095,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1547 93),(R (zp true [19,22,26] [] 0 0 (by decide)) u23 23),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.2.1.2.1.2,(zp false [20,51] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3372,(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R Z986 u81 81),(zp true [11,41,61] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1884,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1884,Z1884⟩,⟨(R Z2680 u120 120),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z273 u22 22),(zp true [11,37] [32] 0 1 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1194,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨(R u56 Z2061 56),(zp false [5,6] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2965,(zp false [5,29,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1385,(zp true [14,25,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3158,(zp false [17,29,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [7,37,38] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1603,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1603,Z1603⟩,⟨bk49.1.1.2.1.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3460,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,(zb 47 4 (by decide)),Z162,Z162⟩,⟨Z1003,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z1003,Z1003⟩,⟨Z1950,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z1950,Z1950⟩,⟨(R u118 Z2778 118),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z324 u23 23),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1290,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1290,Z1290⟩,⟨Z2102,(zp false [5,51] [46] 0 1 (by decide)),Z2102,Z2102⟩,⟨Z2988,(zp false [6,54,63] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z475,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z475,Z475⟩,⟨Z1429,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),Z1429,Z1429⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3232,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [24,63] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3505,(zp false [29,57,63] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 4 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u16 Z786 16),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1754,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z167,(zb 48 5 (by decide)),Z167,Z167⟩,⟨Z1008,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨(R Z1966 u54 54),(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R (R u118 Z2783 118) u120 120),(zp false [3,24,39] [] 0 0 (by decide)),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z331,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z331,Z331⟩,⟨Z1307,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1307,Z1307⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,63] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2994,(zp false [9,17,57] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨Z485,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z485,Z485⟩,⟨(R Z1439 u32 32),(R (zp true [14,31,61] [] 0 0 (by decide)) u32 32),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3265,(zp false [18,29,51] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 27 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z921,(zp true [11,19,41] [] 0 0 (by decide)),Z921,Z921⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u32 32),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z189,(zb 59 4 (by decide)),Z189,Z189⟩,⟨(R u93 Z1070 93),(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1996,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),Z1996,Z1996⟩,⟨(R u56 Z2845 56),(zp false [3,51,63] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z350,(zp true [14,59] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1323,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1323,Z1323⟩,⟨Z2203,(zp false [6,54] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z3067,(zp false [9,51,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,19,22] [] 0 0 (by decide)) u23 23),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1515 93),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk45.2.2.1.1.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3318,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 35 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z968,(zp true [11,25,41] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1862,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u127 127),Z1862,Z1862⟩,⟨Z2662,(zp false [54,63] [46] 0 1 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u118 Z1141 118),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2049,(zp false [3,29] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1355 u92 92),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,39] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3103 u92 92),(zp false [17,24,29] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z606,(zp true [7,26,59] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1556,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u127 127),Z1556,Z1556⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [20,63] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3380,(zp false [24,29,57] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z992,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1889,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1889,Z1889⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [3,17,29] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z286,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),Z286,Z286⟩,⟨(R u56 Z1220 56),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2068 56),(zp false [5,20] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2973,(zp false [5,57,63] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R Z1409 u92 92),(R (zp true [14,25,62] [] 0 0 (by decide)) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3180 u54 54),(zp false [17,39,63] [] 0 0 (by decide)),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1623 u127 127),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3467,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 23 2 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R u16 Z795 16),(zp true [11,14,25] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1770,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),Z1770,Z1770⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z175,(zb 55 3 (by decide)),Z175,Z175⟩,⟨Z1025,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1025,Z1025⟩,⟨(R u118 Z1972 118),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2787,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z335,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),Z335,Z335⟩,⟨Z1311,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨Z2176,(zp false [6,17] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2998,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2998,Z2998⟩⟩,⟨⟨Z499,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z499,Z499⟩,⟨(R u93 Z1497 93),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.1.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3270,(zp false [18,54,63] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 29 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z926,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),Z926,Z926⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [33,57] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z193,(zb 61 1 (by decide)),Z193,Z193⟩,⟨(R u93 Z1077 93),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u23 23) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2020,(zp false [3,9] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2849 56),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z354,(R (R (zp true [21,31] [32] 0 1 (by decide)) u22 22) u32 32),Z354,Z354⟩,⟨Z1327,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z1327,Z1327⟩,⟨bk43.1.2.2.2.2.1,(zp false [9,18] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3075,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3075,Z3075⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1519,(R (zp true [14,61,62] [] 0 0 (by decide)) u127 127),Z1519,Z1519⟩,⟨bk45.2.1.2.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3324,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z979,(zp true [11,26,41] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1873,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨Z2669,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z258,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),Z258,Z258⟩,⟨Z1187,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z1187,Z1187⟩,⟨Z2054,(zp false [3,51] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2946,(R (zp false [5,23,63] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1359 u92 92),(R (zp true [14,22,41] [] 0 0 (by decide)) u23 23),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1571 u78 78),(zp true [19,25,59] [] 0 0 (by decide)),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2456,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2456,Z2456⟩,⟨Z3412,(zp false [24,57,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z996,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),Z996,Z996⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [13,21] [32] 0 1 (by decide)) u22 22) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1276 u29 29),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u127 127),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2082,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z2082,Z2082⟩,⟨Z2979,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2979,Z2979⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1416,(zp true [14,26,38] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,33] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u118 Z3186 118),(zp false [17,57,63] [] 0 0 (by decide)),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u23 23) u32 32),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.1.1.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3493,(zp false [29,39,51] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 24 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1775,(R (zp true [22,25,26] [] 0 0 (by decide)) u23 23),Z1775,Z1775⟩,⟨bk113.2.1.1.1.1,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z180,(zb 57 3 (by decide)),Z180,Z180⟩,⟨(R Z1038 u88 88),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u23 23) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u118 Z1981 118),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2829,(zp false [3,29,51] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z342,(R (zp true [14,31] [16] 0 0 (by decide)) u32 32),Z342,Z342⟩,⟨Z1315,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112) u127 127),Z1315,Z1315⟩,⟨Z2195,(zp false [6,20] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,14,25] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1504 93),(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk109.1.2.2.1.1,(zp false [18,39] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u56 Z3278 56),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 11 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z933 u81 81),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1833,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u23 23) u127 127),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 61 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1126,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78),Z1126,Z1126⟩,⟨Z2034,(zp false [3,18] [46] 0 1 (by decide)),Z2034,Z2034⟩,⟨(R u56 Z2859 56),(zp false [5,9,17] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u32 32),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1341,(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),Z1341,Z1341⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3083,(zp false [17,18,63] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R (R Z1543 u22 22) u29 29) u32 32),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R (R Z1543 u22 22) u29 29) u32 32),(R (R (R Z1543 u22 22) u29 29) u32 32)⟩,⟨bk45.2.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3352,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z983 u81 81),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1878,(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),Z1878,Z1878⟩,⟨(R Z2676 u120 120),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(R (zp true [11,22] [32] 0 1 (by decide)) u23 23),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1191,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z2058,(zp false [3,57] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨Z2959,(zp false [5,29,33] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z392,(zp true [35,38] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1365,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u127 127),Z1365,Z1365⟩,⟨(R u107 Z2241 107),(zp false [17,18] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1599 93),(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.1.1.1.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3420,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z157,(zb 47 1 (by decide)),Z157,Z157⟩,⟨Z1000,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨bk109.1.2.1.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u118 Z2769 118),(zp false [3,18,63] [] 0 0 (by decide)),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1284,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1284,Z1284⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [5,33] [46] 0 1 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2985,(zp false [6,29,39] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨Z463,(R (zp true [7,11,22] [] 0 0 (by decide)) u23 23),Z463,Z463⟩,⟨Z1423,(zp true [14,26,61] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.2.1.1.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u118 Z3199 118),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u32 32),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3500,(zp false [29,51,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z906 u22 22),(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1781,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u112 112),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z185,(zb 59 1 (by decide)),Z185,Z185⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u118 Z1986 118),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R Z2836 u120 120),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z346,(zp true [14,37] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1319,(R (zp true [14,19,22] [] 0 0 (by decide)) u23 23),Z1319,Z1319⟩,⟨Z2199,(zp false [6,29] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1509 93),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.2.1.2.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R (R Z3312 u120 120) u127 127),(zp false [20,54,63] [] 0 0 (by decide)),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 33 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z958 u23 23),(R (zp true [11,22,41] [] 0 0 (by decide)) u23 23),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1850,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1850,Z1850⟩,⟨(R u56 Z2646 56),(zp false [51,57] [40] 1 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 62 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u118 Z1131 118),(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u23 23) u78 78) u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2044,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2044,Z2044⟩,⟨Z2893,(zp false [5,9,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z363,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u127 127),Z363,Z363⟩,⟨Z1351,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1351,Z1351⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,29] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3099,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1549 93),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u32 32),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [20,54] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3373,(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z988 u81 81),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1885,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1885,Z1885⟩,⟨Z2681,(zp false [3,9,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z276,(zp true [11,38] [32] 0 1 (by decide)),Z276,Z276⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2063 56),(zp false [5,9] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2968,(zp false [5,39,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1397,(zp true [14,25,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.1.1,(zp false [17,24] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3165,(zp false [17,29,63] [] 0 0 (by decide)),Z3165,Z3165⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),Z1606,Z1606⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3462,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,(m.conC 10 (by decide)),Z163,Z163⟩,⟨Z1004,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78),Z1004,Z1004⟩,⟨Z1956,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u127 127),Z1956,Z1956⟩,⟨(R u118 Z2779 118),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z325 u23 23),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u93 Z1292 93),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,54] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2989,(zp false [9,17,24] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z478,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1433,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1433,Z1433⟩,⟨bk45.1.2.1.2.1,(zp false [17,63] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3234,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1731,(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u32 32) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3517,(zp false [30,39,63] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 5 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u16 Z788 16),(zp true [11,14,19] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1755,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),Z1755,Z1755⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z172,(zb 51 0 (by decide)),Z172,Z172⟩,⟨Z1009,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨(R Z1967 u54 54),(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u127 127),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R u118 Z2784 118) u120 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨Z332,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z332,Z332⟩,⟨Z1308,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨Z2155,(zp false [5,63] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2995,(zp false [9,17,63] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨Z488,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z488,Z488⟩,⟨(R u93 Z1493 93),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u56 Z3266 56),(zp false [18,29,63] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 29 0 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z922,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z922,Z922⟩,⟨bk43.1.1.2.2.1.1,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u32 32) u127 127),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,63] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z190,(m.conC 0 (by decide)),Z190,Z190⟩,⟨Z1071,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z1071,Z1071⟩,⟨Z2006,(zp false [3] [40,46] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2846 56),(zp false [3,54,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z351,(zp true [14,61] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1324,(zp true [14,19,59] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2204,(zp false [6,63] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z3070,(zp false [9,54,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1516 93),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3320,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 35 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z969,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z969,Z969⟩,⟨Z1863,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1863,Z1863⟩,⟨Z2663,(zp false [57,63] [40] 1 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1142 u88 88),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2050,(zp false [3,29] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z369,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),Z369,Z369⟩,⟨(R Z1356 u92 92),(R (zp true [14,22,35] [] 0 0 (by decide)) u23 23),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.1.2.2.1.1,(zp false [9,51] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3104 u92 92),(zp false [17,24,57] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1558,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1558,Z1558⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [20,63] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3382,(zp false [24,29,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z993,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z993,Z993⟩,⟨Z1890,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u112 112),Z1890,Z1890⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [3,17,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨Z289,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z289,Z289⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u112 112),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨(R u56 Z2069 56),(zp false [5,20] [46] 0 1 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2975,(zp false [6,20,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1410 u92 92),(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3181,(zp false [17,51,57] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z688,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z688,Z688⟩,⟨Z1655,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1655,Z1655⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [23,63] [46] 0 1 (by decide)) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3488,(zp false [29,33,39] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 23 4 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1771,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),Z1771,Z1771⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z176,(m.conC 9 (by decide)),Z176,Z176⟩,⟨Z1031,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R u118 Z1975 118),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u56 Z2789 56),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z336,(R (zp true [14,22] [32] 0 1 (by decide)) u23 23),Z336,Z336⟩,⟨Z1312,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1312,Z1312⟩,⟨Z2177,(zp false [6,18] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,24,29] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(zp true [7,14,19] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u93 Z1498 93),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u56 Z3272 56),(zp false [18,57,63] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 29 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z927,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z927,Z927⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.1,(zp false [33,63] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z194,(m.conC 7 (by decide)),Z194,Z194⟩,⟨(R u93 Z1082 93),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2021,(zp false [3,9] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2850 56),(zp false [5,6,29] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1338,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1338,Z1338⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3077,(zp false [17,18,29] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u22 22) u23 23),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1538,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u22 22) u23 23),Z1538,Z1538⟩,⟨bk45.2.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3325,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z980,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨Z1875,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1875,Z1875⟩,⟨Z2670,(zp false [3,5,29] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z262,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z262,Z262⟩,⟨Z1188,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨(R u56 Z2055 56),(zp false [3,51] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2947,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2947,Z2947⟩⟩,⟨⟨Z380,(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),Z380,Z380⟩,⟨Z1360,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u112 112),Z1360,Z1360⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,63] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1572,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1572,Z1572⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3413,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,(zb 44 2 (by decide)),Z139,Z139⟩,⟨Z997,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u127 127),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z296,(R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78),Z296,Z296⟩,⟨Z1278,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z2088,(zp false [5,29] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2982,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2982,Z2982⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1417,(zp true [14,26,41] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u118 Z3189 118),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z750,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z750,Z750⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u23 23) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.2.1.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3495,(zp false [29,39,54] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 24 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z883,(zp true [11,14,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1778,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u23 23) u32 32),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.2,(zp false [29,30] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z181,(zb 57 5 (by decide)),Z181,Z181⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1982,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1982,Z1982⟩,⟨Z2832,(zp false [3,29,63] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z343,(R (zp true [14,31] [32] 0 0 (by decide)) u32 32),Z343,Z343⟩,⟨Z1316,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2196,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2196,Z2196⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,14,26] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1505 93),(zp true [14,38,59] [] 0 0 (by decide)),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u56 Z3281 56),(zp false [20,29,57] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z934 u81 81),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1837,(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),Z1837,Z1837⟩,⟨Z2626,(zp false [39,63] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 62 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1127,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u112 112),Z1127,Z1127⟩,⟨Z2035,(zp false [3,20] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨(R u56 Z2860 56),(zp false [5,9,18] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z359,(R (zp true [22,37] [32] 0 1 (by decide)) u23 23),Z359,Z359⟩,⟨Z1342,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1342,Z1342⟩,⟨(R u43 Z2225 43),(zp false [9,24] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3089,(zp false [17,20,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z559,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z559,Z559⟩,⟨(R (R Z1545 u22 22) u32 32),(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨bk109.2.1.2.2.1,(zp false [20,39] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3353,(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z984 u81 81),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1879,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u127 127),Z1879,Z1879⟩,⟨(R Z2677 u120 120),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z271 u22 22),(zp true [11,25] [32] 0 1 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1192,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1192,Z1192⟩,⟨(R u56 Z2059 56),(zp false [3,63] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2961,(zp false [5,29,39] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1371,(zp true [14,25,26] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [17,29,39] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,37] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1600 93),(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3451,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z160,(zb 47 2 (by decide)),Z160,Z160⟩,⟨Z1001,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1939,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z1939,Z1939⟩,⟨(R u118 Z2770 118),(zp false [3,20,39] [] 0 0 (by decide)),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z300,(R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78),Z300,Z300⟩,⟨(R u93 Z1286 93),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [5,39] [46] 0 1 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2986,(zp false [6,29,63] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z471,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),Z471,Z471⟩,⟨Z1427,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1427,Z1427⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u118 Z3202 118),(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [24,57] [40] 1 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3501,(zp false [29,51,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z907,(R (zp true [11,19,22] [] 0 0 (by decide)) u23 23),Z907,Z907⟩,⟨Z1782,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u32 32),Z1782,Z1782⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(zb 59 2 (by decide)),Z186,Z186⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u118 Z1988 118),(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R (R Z2837 u120 120) u127 127),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z347,(zp true [14,38] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1320,(zp true [14,19,25] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2200,(zp false [6,30] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z3052,(zp false [9,29,63] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,14,59] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1510 93),(zp true [14,41,59] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2328 109),(zp false [18,57] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),(zp false [20,57,63] [] 0 0 (by decide)),(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z959 u23 23),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1853,Z1853⟩,⟨(R u56 Z2647 56),(zp false [51,57] [46] 0 1 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1138,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z2046,(zp false [3,24] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨bk49.2.2.2.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z364 16),(zp true [25,41] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1352,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u22 22) u127 127),Z1352,Z1352⟩,⟨bk107.2.1.1.1.1,(zp false [9,30] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3100 u92 92),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z579,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z579,Z579⟩,⟨(R u93 Z1550 93),(R (zp true [19,22,35] [] 0 0 (by decide)) u23 23),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [20,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3375,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z989,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z989,Z989⟩,⟨Z1886,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1886,Z1886⟩,⟨bk49.2.2.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z277,(zp true [11,41] [32] 0 1 (by decide)),Z277,Z277⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2065 56),(zp false [5,17] [46] 0 1 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2970,(zp false [5,51,57] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1401,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1401,Z1401⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3171,(zp false [17,30,51] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z679,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z679,Z679⟩,⟨(R u93 Z1609 93),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u127 127),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3463,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,(zb 48 0 (by decide)),Z164,Z164⟩,⟨Z1005,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1961,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z1961,Z1961⟩,⟨(R u118 Z2780 118),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z328,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z328,Z328⟩,⟨(R u93 Z1293 93),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2991,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z480,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z480,Z480⟩,⟨(R Z1434 u32 32),(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,63] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3235,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1742,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3519,(zp false [33,39,63] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
