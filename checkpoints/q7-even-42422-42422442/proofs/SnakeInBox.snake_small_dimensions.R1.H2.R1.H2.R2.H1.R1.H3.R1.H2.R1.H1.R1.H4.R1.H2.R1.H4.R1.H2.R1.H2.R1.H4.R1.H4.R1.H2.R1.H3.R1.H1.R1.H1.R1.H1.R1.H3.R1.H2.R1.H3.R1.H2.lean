import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s28751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 855777391849963562) (lf 57349)) (node (lf 303139) (lf 116557896908816) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 8855337969871575646252) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 1044957720103157796) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (node (lf 128654337392778) (lf 112160387203096) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192783) (lf 123159127523406) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749316948012) (lf 7010429357724455305228) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1187857) (lf 94568939208748) (lf 1187857) (lf 1187857)) (node (lf 99517749035156) (lf 116558836432926) (lf 99517749035156) (lf 99517749035156)) (node (lf 1827033) (lf 9371810780636921724982) (lf 1827033) (lf 1827033)) (node (lf 1876149) (lf 104463134605326) (lf 1876149) (lf 1876149))) (node (node (lf 12282224791) (lf 900825483422728227) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 7527091329569755938856) (lf 69823216705591) (lf 69823216705591)) (node (lf 761941) (lf 8855392028460266979400) (lf 761941) (lf 761941)) (node (lf 3178761) (lf 1044949473497514064) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3473749) (lf 936846584397103154) (lf 1597579)) (node (lf 125906229469349) (lf 1008885487811117072) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 112162266251316) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755017) (lf 1071979319612260414) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885787659) (lf 918841536031588368) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 7084369463003828371480) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858316945) (lf 7527091336166825705524) (lf 114912858316945) (lf 114912858316945)) (node (lf 1957999) (lf 6567779557548658819084) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 13087719478) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220062870) (lf 9150404802561591132190) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 1116998268757737530) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 7010528441314304147476) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280490633) (lf 1144019869408149568) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953567392) (lf 9150449844055423057960) (lf 12953567392) (lf 12953567392)) (node (lf 1843297) (lf 1004380791356112904) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 8707628904894762926116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 1044949469739221048) (lf 13221568645)) (node (lf 1035927981128999074) (lf 7600977371862391160848) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 121509793800333) (lf 139650191573046) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 765699906710355976) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5167751181) (lf 954870333587488792) (lf 5167751181) (lf 5167751181)) (node (lf 16174817425) (lf 9150449835259330035736) (lf 16174817425) (lf 16174817425)) (node (lf 132506252353681) (lf 8855301945472603127860) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341966) (lf 7010564465713276665868) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 8855392005370522796062) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564270233) (lf 1144037459110920250) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 90170691354660) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279072873453092876) (lf 7084234350616960499728) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111747289221) (lf 98967589650476) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 14161117196) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 107763145932836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 129755526299716) (lf 10134610055)) (node (lf 11342766217) (lf 6641584554839210524696) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644899552838074382) (lf 136352327729216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960491) (lf 9127264264) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789811215) (lf 1144021518340046878) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 9150666023434607001652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145169) (lf 8707800028486463782924) (lf 16175145169) (lf 16175145169))) (node (node (lf 954862087049461892) (lf 864791194952532022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959857197) (lf 123156577386536) (lf 3959857197) (lf 3959857197)) (node (lf 1810587) (lf 8265069192104676802624) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 11409817642) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357598865) (lf 8264898028930557345808) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503777927) (lf 9150395803058917769260) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 116009618112550) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 8560090982201348735014) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 8560145027595900534826) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 139647641436176) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 9371864818334892130348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 14161313828) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 131951596797976) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418185) (lf 123159530176596) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 738678309214519308) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389073414974177288) (lf 918841537910636588) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638441930791) (lf 139648580960286) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728711) (lf 8265096208204882935862) (lf 1728711) (lf 1728711)) (node (lf 8121147507) (lf 8707908115977032499214) (lf 8121147507) (lf 8121147507))) (node (node (lf 31337759301641) (lf 927847081589604387) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200686117047) (lf 864783491727310888) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843421) (lf 8265069198701746569292) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 15570567272) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7674701316454277955634) (lf 1089541)) (node (lf 8412526040113757855906) (lf 7379562399781945344016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928820162629) (lf 131953475846196) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129453998121) (lf 15839518828) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 878288798956634136) (lf 11476770955) (lf 11476770955)) (node (lf 15906218125) (lf 9371765728147973521432) (lf 15906218125) (lf 15906218125)) (node (lf 132506252353743) (lf 864790088797077556) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574799) (lf 6272640659568023879692) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 1597498) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813337) (lf 954849988058759198) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 1144024264971190330) (lf 6510288921) (lf 6510288921)) (node (lf 66528440295481) (lf 7674647256766074994708) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972861642219094152) (lf 954873085252239432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 122604673761288) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 7674647265562168016932) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 15838576696) (lf 11074183301)) (node (lf 1384489) (lf 8855364976076177129488) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 13825065018) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 6125057697579801018376) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552868493) (lf 774708756708950046) (lf 112711552868493) (lf 112711552868493)) (node (lf 131954281644176) (lf 9150539907251877609496) (lf 131954281644176) (lf 131954281644176)) (node (lf 8855446076609906966672) (lf 8855337974269622157364) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 97865930522636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 17046683683) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279021593) (lf 9372026940224896368670) (lf 66524279021593) (lf 66524279021593)) (node (lf 761883) (lf 7527172407557188288576) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 11007164452) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 86871082516496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1004396184921784334) (lf 1876163) (lf 1876163)) (node (lf 3260711) (lf 129753378816036) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 129756331606096) (lf 7305658333200028598407)) (node (lf 15637749925) (lf 94568200896536) (lf 15637749925) (lf 15637749925)) (node (lf 8191291231262545068174) (lf 116561655005256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 114358336749576) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 92369915953192) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825639475) (lf 7527046288075924013086) (lf 3825639475) (lf 3825639475)) (node (lf 14295802005) (lf 900819985864540214) (lf 14295802005) (lf 14295802005)) (node (lf 16846348531) (lf 127552744914956) (lf 16846348531) (lf 16846348531))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 3691192343) (lf 3691192343)) (node (lf 532533) (lf 6715425583125804515368) (lf 532533) (lf 532533)) (node (lf 1728715) (lf 8855392024062220468288) (lf 1728715) (lf 1728715)) (node (lf 1148553160883421374) (lf 11946688562) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863954577) (lf 6641602564839673528336) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259986953) (lf 7600878308063751618604) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 116011631378500) (lf 7315693637) (lf 7315693637)) (node (lf 3277117) (lf 7674701309857208188966) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 107763548586026) (lf 1335429)) (node (lf 1351717) (lf 8264952072126085890064) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 8855392013067104190508) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1062965521945559082) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261243017) (lf 774708755769425936) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020201997) (lf 810731499703140376) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418129) (lf 131956428636256) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823917) (lf 87970325921804) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724190736521) (lf 1080958479508570156) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841255) (lf 7822230222052832739358) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 9150666024534118629430) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 801728704534691860) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560988180) (lf 954870336271843392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650863194294) (lf 1116985074618155048) (lf 139650863194294) (lf 139650863194294)) (node (lf 794719) (lf 9150539936938691559502) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 6567788577942053109796) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 8560226096787239862322) (lf 4630585349)) (node (lf 1368103) (lf 8855301925681393827856) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 105565330604086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803303) (lf 7010393326728413020168) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 810737553325326360) (lf 11476885643) (lf 11476885643)) (node (lf 11611218065) (lf 954846689523875864) (lf 11611218065) (lf 11611218065)) (node (lf 132505178579145) (lf 1080962874132086836) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 8707610877302113878028) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674566190327676371080) (lf 13423370312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772715033) (lf 7527136360068471586846) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 1080977167783411770) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264353848) (lf 104463537258516) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 253979) (lf 954876383787122766) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 8855355982071061905448) (lf 55530505183301) (lf 55530505183301)) (node (lf 8302034753247350751392) (lf 87970326142988) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473695) (lf 97867541135396) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 114361960628286) (lf 1006706695)) (node (lf 31338833174537) (lf 6346391613663047041048) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898083468) (lf 16643981370) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 747672308692598792) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7527046280383705464964) (lf 819744752982736926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32439284441139) (lf 6641584558137745408030) (lf 32439284441139) (lf 32439284441139)) (node (lf 942163) (lf 7822347327737772490804) (lf 942163) (lf 942163)) (node (lf 1657386792662138960) (lf 9395699724) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516071190675) (lf 107214463778868) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341811) (lf 98967321215016) (lf 4228341811) (lf 4228341811)) (node (lf 1007691) (lf 8855337980866691924032) (lf 1007691) (lf 1007691)) (node (lf 2056429) (lf 11141382182) (lf 2056429) (lf 2056429))) (node (node (lf 105014166282395) (lf 9150296708473952649232) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912811079) (lf 123156845821996) (lf 6912811079) (lf 6912811079)) (node (lf 1892547) (lf 1062972117136277518) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 7231889380094826070054) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 130857722298476) (lf 40134926016521)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 139651399532616) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 7674485122781442850828) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 954870334661230632) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187605) (lf 9371720695450234617886) (lf 3557187605) (lf 3557187605)) (node (lf 729111) (lf 1116992771199549494) (lf 729111) (lf 729111)) (node (lf 16712098005) (lf 855771899660582926) (lf 16712098005) (lf 16712098005))) (node (node (lf 3691175943) (lf 116559171977274) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 9372026958916594040896) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 1310776) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454617) (lf 9371720687753653223440) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485877828) (lf 9150404810258172526636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908965) (lf 129756533358700) (lf 1908965) (lf 1908965)) (node (lf 3440961) (lf 127554489745446) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 8707908131370195288106) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 7084369458605781860368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181295691) (lf 9150666019036560490540) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 14966669354) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 878301992559493136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234469) (lf 8855247886883911794712) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192721) (lf 139654083887216) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676941) (lf 1044923083876270092) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956873) (lf 1144021519279570988) (lf 9731956873) (lf 9731956873)) (node (lf 855784546461073558) (lf 9371756724247253647390) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002143725928598) (lf 927847081589604410) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130743) (lf 10738630676) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929301) (lf 1080969474624847936) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581121) (lf 7600923341861002149928) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 9371954912317672259668) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 91270471270436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 129754318340146) (lf 4630814725)) (node (lf 100616656707719) (lf 7822320286348798918672) (lf 100616656707719) (lf 100616656707719)) (node (lf 121510062301381) (lf 116560447045686) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915945) (lf 7674485120582419595272) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140957189) (lf 83567380480024) (lf 1140957189) (lf 1140957189)) (node (lf 16174653585) (lf 7379562404179991855128) (lf 16174653585) (lf 16174653585)) (node (lf 132505178579089) (lf 7527136372163099492404) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 7674611223571009454092) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 7822320294045380313118) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272265) (lf 1117009263874179130) (lf 15101272265) (lf 15101272265)) (node (lf 136905708339416) (lf 129752305074196) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671579275) (lf 1144030866671910996) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 9150539916047970631720) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 950357387305697292) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 7674701308757696561188) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 8707800059272789360708) (lf 2617368583)) (node (lf 57728185999397) (lf 7379409281792660979736) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 113262583201856) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 7674611221371986198536) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 954852741804097566) (lf 1171471) (lf 1171471)) (node (lf 100617462112403) (lf 7379454321087469649950) (lf 100617462112403) (lf 100617462112403)) (node (lf 1990867) (lf 9371900851529957670964) (lf 1990867) (lf 1990867)) (node (lf 16175194345) (lf 104463000387596) (lf 16175194345) (lf 16175194345))) (node (node (lf 117110136316053) (lf 1144021519816441908) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840795) (lf 109962437656616) (lf 3959840795) (lf 3959840795)) (node (lf 1827037) (lf 8265060184905422045248) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 882798996190953514) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843104918) (lf 6715371526736136437776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 6715425585324827770924) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 1062965520469164052) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 93469628776486) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 94569476931722) (lf 100065759117336) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535523155985) (lf 131955086458956) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722662989) (lf 6124985642184786214924) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 927820697673220230) (lf 11544059948) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557072917) (lf 105563719991326) (lf 3557072917) (lf 3557072917)) (node (lf 581655) (lf 7822284278442500816950) (lf 581655) (lf 581655)) (node (lf 2040021) (lf 8560054940210190172174) (lf 2040021) (lf 2040021))) (node (node (lf 12282175639) (lf 131952334995514) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 9150395800859894513704) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 7822347338732888768584) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 936856485370658884) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079192) (lf 105562780467216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 954857684640153644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1826976) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 7674647268860702900266) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 936842186350592042) (lf 90117)) (node (lf 319523) (lf 123154966773776) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 9150485875051465343020) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1062965521542905892) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 113259898847256) (lf 1417261) (lf 1417261)) (node (lf 53331750412305) (lf 131955220676686) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429720636300764741676) (lf 7674512144379207122956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 107213926907948) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 123155906297886) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 8855337975369133785142) (lf 1777863) (lf 1777863)) (node (lf 1745077) (lf 7674728318260832927758) (lf 1745077) (lf 1745077))) (node (node (lf 12282159239) (lf 900825489529700416) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705567) (lf 7822239234749645635624) (lf 69823216705567) (lf 69823216705567)) (node (lf 761933) (lf 9150539933640156676168) (lf 761933) (lf 761933)) (node (lf 3211529) (lf 1062963872007028816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1044932977064607794) (lf 1335443)) (node (lf 99517413499013) (lf 1080943082922786832) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772278987) (lf 113261777895476) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642341) (lf 14161526846) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885804043) (lf 954870333050617872) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 7822239225953552613400) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 8264961099116549947444) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574827) (lf 7674584201973245181964) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731940489) (lf 475171) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 1144019866924613690) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 93468420816916) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 1144019866924638272) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 116009215262728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 93469494558756) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 1071971067906097208) (lf 10000375941)) (node (lf 1035920284480454790) (lf 8265060158517142978576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 12885426234) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 1044923083607834632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787531) (lf 1080971123154092056) (lf 112709673787531) (lf 112709673787531)) (node (lf 105564660367504) (lf 9371810764144247308312) (lf 105564660367504) (lf 105564660367504)) (node (lf 8855446076609906966728) (lf 9150449850652492824628) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 7674647252368028483596) (lf 1974385) (lf 1974385))) (node (node (lf 5704425491) (lf 16107724912) (lf 5704425491) (lf 5704425491)) (node (lf 35737953443865) (lf 9150539910550412492830) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711884953) (lf 1117024657037197370) (lf 16711884953) (lf 16711884953)) (node (lf 8255332411) (lf 855774099891798052) (lf 8255332411) (lf 8255332411))) (node (node (lf 1302559) (lf 7822104113566684741648) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 100067101294636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 14966423564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 8707800041680603316260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8707908152260916215888) (lf 11208351879)) (node (lf 15637749927) (lf 7084306412609045069848) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 139650862661696) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040960235) (lf 104462731952136) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 11275624488) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089970077883973778) (lf 6641602572536254922782) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544200349672429731860) (lf 9372026952319524274228) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1085498367919587536) (lf 8781587004781436207116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954862087250813060) (lf 900827140072210486) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 483381) (lf 131952670539816) (lf 483381) (lf 483381)) (node (lf 1827019) (lf 8855365002464456196160) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 97867272749106) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910169) (lf 8855193839290336739344) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 819749694074175532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 14161281080) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 97867675353126) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 8707718980185845383210) (lf 1106053)) (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 9150512896649229615148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 14966620196) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020251149) (lf 136349643374616) (lf 3020251149) (lf 3020251149)) (node (lf 44535388905489) (lf 131955623329876) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726093) (lf 747685508469276684) (lf 15906726093) (lf 15906726093))) (node (node (lf 1225023080250851340) (lf 954870334929666092) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 34638307680295) (lf 6715425577628246376478) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 9150539923744552026166) (lf 2023635) (lf 2023635)) (node (lf 8523817079) (lf 129751902421006) (lf 8523817079) (lf 8523817079))) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117023) (lf 918826688061063208) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 8855365009061525962828) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 15839002732) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3359067) (lf 8560145031993947045938) (lf 872488965)) (node (lf 8412490009117514285188) (lf 7527136352371890192400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 136351522422836) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 15972810835) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 878294296514854936) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 864774695634288664) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573265) (lf 918833285130829876) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 6567788564747913576460) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114909770817673) (lf 12886237248) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524279136309) (lf 1080950779504181278) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 1080976068271767610) (lf 8120901705) (lf 8120901705)) (node (lf 66527500640313) (lf 8560090972305744085012) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972865490711134344) (lf 1144024269602144328) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1663171) (lf 8855337967672552390696) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1044957718224109576) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 8560090981101837107236) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 15972810808) (lf 13221666949)) (node (lf 31338833174565) (lf 9371873810140984098832) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707800064226900869260) (lf 14227767354) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835670185) (lf 738665109437841416) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552835717) (lf 878296495940796446) (lf 112711552835717) (lf 112711552835717)) (node (lf 131954281611408) (lf 9371900836136794882072) (lf 131954281611408) (lf 131954281611408)) (node (lf 8855446076609906933904) (lf 9150485879449511854132) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 855760899175546892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704425477) (lf 17046986878) (lf 5704425477) (lf 5704425477)) (node (lf 94298575369917379513745432) (lf 9372062969021915398174) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 680011) (lf 7600959383852160712768) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 765703206855852070) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777367054) (lf 6715326490739862650896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 122605076414478) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 130852890460196) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3408249) (lf 130855843250256) (lf 1122313)) (node (lf 128104447385737) (lf 6641602569237720039448) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 123158724870216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 127552476479496) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 107213658472488) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 7822194193255813709854) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 918834384642457654) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 1080971125167358006) (lf 2080563219) (lf 2080563219)) (node (lf 532525) (lf 810740295796162600) (lf 532525) (lf 532525)) (node (lf 2056403) (lf 9371900858127027437632) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 104464342564920) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454623) (lf 6715389541134645952528) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 7822239236948668891180) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 116012436684880) (lf 7315693605) (lf 7315693605)) (node (lf 3326269) (lf 104464745218086) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 8560226092389193351210) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 8855247882485865283600) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443753096) (lf 9150539918246993887276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 1062972119015325738) (lf 16040911047) (lf 16040911047))) (node (node (lf 6198790635083801870468) (lf 878296495001272336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234853) (lf 7084360455804573614104) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192777) (lf 136354475212896) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 855771899526365196) (lf 16175177933) (lf 16175177933))) (node (node (lf 88520417992845) (lf 1080971124496269356) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015642841239) (lf 8264952079822667284510) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 9372062982216054931510) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 87970862792724) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252196339615170568) (lf 1008911880586788928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1144019871287656606) (lf 1144006672785031208) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 9371900865823608832078) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 747687701855387684) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8707800049377184710706) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 9371810759746200797200) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 100344827939109294114947084) (lf 109963377180726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 7231754255613330292744) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 16174653609) (lf 1008889885857628184) (lf 16174653609) (lf 16174653609)) (node (lf 114912724066449) (lf 1116991671687921716) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 91268860657676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 7822284265248361283614) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368585) (lf 1144027563506122810) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543862660726840) (lf 107762072190996) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 483355) (lf 1008922877850550356) (lf 483355) (lf 483355)) (node (lf 42336097181701) (lf 9150503887250951602216) (lf 42336097181701) (lf 42336097181701)) (node (lf 1013431976714764448) (lf 116009215295500) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490079) (lf 1044925280483213348) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 127556100358206) (lf 1543577607)) (node (lf 57728185999399) (lf 86871619387416) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 17046683706) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 8560036922513145774088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828891648401546) (lf 878301993499017246) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92484965266054652776169490) (lf 6715371534432717832222) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679955) (lf 8265096207105371308084) (lf 679955) (lf 679955)) (node (lf 1657386792527921232) (lf 7231979437793722482700) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341803) (lf 100066832859176) (lf 4228341803) (lf 4228341803)) (node (lf 614427) (lf 9371846814931498893376) (lf 614427) (lf 614427)) (node (lf 1941725) (lf 801734202898137130) (lf 1941725) (lf 1941725))) (node (node (lf 105014166282391) (lf 9371657637358869921808) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528711) (lf 131952938975276) (lf 4899528711) (lf 4899528711)) (node (lf 1892515) (lf 14966439950) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 7674611237864660615206) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 9150359763266782461976) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535523156041) (lf 113263388508236) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 78074720927756) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 1008913530189774888) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639461) (lf 98966650126366) (lf 3825639461) (lf 3825639461)) (node (lf 680007) (lf 7379562420672666271798) (lf 680007) (lf 680007)) (node (lf 1990869) (lf 936836692953399310) (lf 1990869) (lf 1990869))) (node (node (lf 10268893331) (lf 116561319460922) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244535) (lf 7822230227550390878248) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 7600977402648716738632) (lf 2056347) (lf 2056347)) (node (lf 3252619) (lf 936853186835775550) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454609) (lf 98965710602256) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135164195684672269221896) (lf 900814488306401324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 129757338665068) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 127554758180906) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 9150404794865009737744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291179273090748661770) (lf 100067638165556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 127558314950712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793767399556) (lf 89619861815312) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234445) (lf 9150395792063801491480) (lf 11611234445) (lf 11611234445)) (node (lf 114912858317001) (lf 139654620758136) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906676909) (lf 1062937482385784844) (lf 15906676909) (lf 15906676909))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 819741997492781086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 954868679756480570) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 90169885884436) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122774184073) (lf 1080969471201927232) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592313) (lf 7822284270745919422504) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 9150666041026793046100) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 6567806592340562624548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 1062953972912341048) (lf 9463472261)) (node (lf 127005875314855) (lf 8265042144118633463824) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 78074452492296) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3020038157) (lf 900827138058944536) (lf 3020038157) (lf 3020038157)) (node (lf 12953395345) (lf 7527136356769936703512) (lf 12953395345) (lf 12953395345)) (node (lf 132506252353737) (lf 7600923348458071916596) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 8560054939110678544396) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 8855337962174994251806) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950553) (lf 1144030862041055290) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 130851816718356) (lf 2056315) (lf 2056315))) (node (node (lf 86871821664394) (lf 1144046259834699888) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840344261) (lf 9371900844932887904296) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 1004407179904008204) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 8560145024297365651492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 8781587035567761784900) (lf 9597689991)) (node (lf 57727112224777) (lf 7822131139562495524888) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 116561118134336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 93467615510536) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204107) (lf 954870333990141982) (lf 17043571204107) (lf 17043571204107)) (node (lf 133602945179827) (lf 8855193846986918133790) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728659) (lf 8855446060660679245876) (lf 1728659) (lf 1728659)) (node (lf 16175194321) (lf 7674728317161321299980) (lf 16175194321) (lf 16175194321))) (node (node (lf 810731505810817156) (lf 100066497347638) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8254873651) (lf 112161460944936) (lf 8254873651) (lf 8254873651)) (node (lf 1810643) (lf 8855355995265201438784) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 936842191719497770) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140627843104910) (lf 7084306408210998558736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 810742494819418156) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 14966489108) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 801731996895559718) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128654404575394) (lf 10201022488) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750412361) (lf 136353133035596) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 6272559594774731063308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394321764490) (lf 13087637548) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12148170917) (lf 109961766567966) (lf 12148170917) (lf 12148170917)) (node (lf 974871) (lf 8265006136212335362102) (lf 974871) (lf 974871)) (node (lf 2039989) (lf 97866064740366) (lf 2039989) (lf 2039989))) (node (node (lf 10671546515) (lf 131954482479162) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 819747495050919976) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 8265069196502723313736) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 1044942876427747396) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453079184) (lf 109960827043856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 110514274869385) (lf 1008900880973905964) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 950352990869733412) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 8560090984400371990570) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 11408965674) (lf 155653)) (node (lf 352291) (lf 131951059927056) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 9371846803936382615596) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 1062972118612672548) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434513) (lf 136353267253326) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429734148748914294828) (lf 8559955859918876213260) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 44531361898509) (lf 900814494413422636) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638441930803) (lf 131951999451166) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023641) (lf 9371846809433940754486) (lf 2023641) (lf 2023641)) (node (lf 1117025763797401780) (lf 8560226076996030562318) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 6715326495144419672198) (lf 900827140743299136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672799) (lf 8855256902879259574312) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 9371900862525073948744) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 13959954512) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1071954575231483954) (lf 1597587)) (node (lf 125906229502117) (lf 1116971880478621712) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 116560312827956) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 14966833214) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 9597722763) (lf 9597722763)) (node (lf 11611185293) (lf 8264961083723387158552) (lf 11611185293) (lf 11611185293)) (node (lf 132505178595529) (lf 8855256909476329340980) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856929871) (lf 8707601870102859120652) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715085) (lf 1335354) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 864777994169171998) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 954873077803057210) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363702) (lf 801722101290909716) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7969714099905612644488) (lf 1144021520621748288) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 614467) (lf 7527172394363048755240) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 1004392885984198664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 801730897383931940) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 13959299128) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 8855355968876922372112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629901) (lf 13422362682) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803273) (lf 1062937482117349384) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 1116999920173121560) (lf 112711552835723) (lf 112711552835723)) (node (lf 131954281644200) (lf 7822320290746845429784) (lf 131954281644200) (lf 131954281644200)) (node (lf 8265082710607389065360) (lf 9371810779537410097204) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946281) (lf 8560090967907697573900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3556974613) (lf 16644333688) (lf 3556974613) (lf 3556974613)) (node (lf 66524816023593) (lf 9371900839435329765406) (lf 66524816023593) (lf 66524816023593)) (node (lf 761931) (lf 1144046255204073530) (lf 761931) (lf 761931)) (node (lf 8255266875) (lf 936838893184614436) (lf 8255266875) (lf 8255266875))) (node (node (lf 10551960965571011592206) (lf 6198817656675055681552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 11543199788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 116009215311886) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 114360215797796) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 127557308317776) (lf 11208417415)) (node (lf 128104447402121) (lf 7822176175558769311768) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 112163608428616) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846266603) (lf 8707745983091911983112) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 13087604776) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089971177395601554) (lf 6715389548831227346974) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544182333624451366932) (lf 9372062981116543303732) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056435) (lf 114358605185036) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 918841538581725238) (lf 1237015) (lf 1237015)) (node (lf 483373) (lf 136350717116456) (lf 483373) (lf 483373)) (node (lf 2056415) (lf 9371873836529263165504) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 855781796473192498) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123705863954585) (lf 9150341744470226436112) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 7379517379178834346028) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 116011228725310) (lf 7047258181) (lf 7047258181)) (node (lf 3178813) (lf 1044926379994841126) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 104465013653546) (lf 1138821)) (node (lf 1400995) (lf 810727101656629264) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 9371873825534146887724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 122606955462698) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 878288798419763216) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315234859) (lf 139648178307096) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192781) (lf 136353669906516) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726061) (lf 765699906978791436) (lf 15906726061) (lf 15906726061))) (node (node (lf 1225023080250851336) (lf 1008900885470511148) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 810734798238023710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 9371900852629469298742) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 130851414065166) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428896601853558792) (lf 927847081589628992) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200551833759) (lf 954855485616898088) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810645) (lf 8855446073854818779212) (lf 1810645) (lf 1810645)) (node (lf 3440913) (lf 15973220462) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 8707718984583891894322) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 7600923328666862616592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 139650057355316) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 15973736558) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 774708756306296856) (lf 10403045515) (lf 10403045515)) (node (lf 1062944631225090188) (lf 918817891968040984) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595473) (lf 954862082686664756) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 7010510422517748121612) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 13087801408) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558553) (lf 1116979577060016158) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 1117004865827602490) (lf 5973286937) (lf 5973286937)) (node (lf 1693419988264484952) (lf 97866467393556) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 972865490711117960) (lf 1008918479804039244) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1613893) (lf 9371846801737359360040) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 9127485448) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408159) (lf 8707664933691781955620) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 8560172060188781084734) (lf 13221798021)) (node (lf 22542605918217) (lf 8855446040869469945872) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 15033172026) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 8560027915313891016712) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 774698310208405636) (lf 13087522846) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475229286544) (lf 9150593950447406153752) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 8855446076609772716176) (lf 8855355988668131672116) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 936825693676175372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704687637) (lf 17047249022) (lf 5704687637) (lf 5704687637)) (node (lf 94300641436780481776877608) (lf 94569274638376) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007699) (lf 7822320312737077985344) (lf 1007699) (lf 1007699)) (node (lf 17114816755) (lf 936839992696242214) (lf 17114816755) (lf 17114816755))) (node (node (lf 88521357615255) (lf 711647909854298128) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 113261241024556) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1004407180038225934) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 6567806593440074252326) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 129757942218856) (lf 22541666230281)) (node (lf 15637749897) (lf 774702702684110872) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 131954818023496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 864783498371137576) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579221) (lf 8855211861385427648542) (lf 31339638579221) (lf 31339638579221)) (node (lf 729159) (lf 954863182198292534) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 130851279847436) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080563207) (lf 1116999922186387510) (lf 2080563207) (lf 2080563207)) (node (lf 434221) (lf 7084360464600666636328) (lf 434221) (lf 434221)) (node (lf 1728667) (lf 8855446067257749012544) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 127554087092280) (lf 3162371) (lf 3162371))) (node (node (lf 106113677861009) (lf 774698304637599760) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 122609506451536) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8560172046994641551398) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 8707800044979138199594) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 9150395787665754980368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 9371900847131911159852) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1071979318270083114) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 13087408144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 7822230218754297856024) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 139653010145376) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177901) (lf 882793497290637324) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 1116987276527599660) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322675) (lf 8855247890182446678046) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 900825483422728250) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 882793497827508244) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573028832560988168) (lf 1008913531800387648) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 139650863194270) (lf 7379562412976084877352) (lf 139650863194270) (lf 139650863194270)) (node (lf 1040479) (lf 8855446074954330406990) (lf 1040479) (lf 1040479)) (node (lf 3178773) (lf 8560036937906308562980) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 114361155321906) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 7527172381168909221904) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 112162400469046) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 7674476113383164837896) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 83566776311832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953428113) (lf 1080947480969297944) (lf 12953428113) (lf 12953428113)) (node (lf 132506252353741) (lf 1144013269854797876) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 6567806579146423091212) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 8265006123018195828766) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885013) (lf 1008922871206674490) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543862660726840) (lf 114359142055956) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3959676955) (lf 1080980471888609364) (lf 3959676955) (lf 3959676955)) (node (lf 55531042054213) (lf 8265096200508301541416) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714698912) (lf 122606285062156) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522847) (lf 1071946878650089508) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 129755123646526) (lf 2617319431)) (node (lf 57727112241161) (lf 6715326495137909162008) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 109964048269376) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579047833768) (lf 91268592222216) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828891447050372) (lf 900827138461597726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 756691602709479454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 8855392017465150701620) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 8560145011103226118156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 864790088998453300) (lf 99516071190661) (lf 99516071190661)) (node (lf 8254906427) (lf 11274764328) (lf 8254906427) (lf 8254906427)) (node (lf 1007643) (lf 7600977398250670227520) (lf 1007643) (lf 1007643)) (node (lf 16779149532) (lf 93469226237994) (lf 16779149532) (lf 16779149532))) (node (node (lf 105014166282383) (lf 92368640737296) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302181895) (lf 136350985551916) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 116009215361044) (lf 1990891) (lf 1990891)) (node (lf 3227955) (lf 8560054953404329705510) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736873683535806474) (lf 9371720692151699734552) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 116561923440716) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 720657313635139596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 1080971124227833896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825639445) (lf 100066161770526) (lf 3825639445) (lf 3825639445)) (node (lf 679959) (lf 7527136373262611120182) (lf 679959) (lf 679959)) (node (lf 1990837) (lf 10738581518) (lf 1990837) (lf 1990837))) (node (node (lf 10671562903) (lf 123156241842234) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244511) (lf 8264952085320225423400) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 8265060189303468556360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 1062953976402378814) (lf 3293443) (lf 3293443))) (node (node (lf 864779649745617040) (lf 100065222246416) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527523827993837576) (lf 918828887084318764) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 1310803) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 801734195918815274) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 129753781469226) (lf 1204363)) (node (lf 99517413531813) (lf 864770297587777552) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893214411) (lf 12080070708) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1728568) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 107212047859728) (lf 1138699) (lf 1138699)) (node (lf 15906218155) (lf 9371756720948718764056) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573325) (lf 819754092120686644) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906480301) (lf 10738565132) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 13087703092) (lf 10805715087) (lf 10805715087)) (node (lf 1107989974220161174) (lf 7084369466302363254814) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 1008911876090232890) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 8560036929110215540756) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 1080971125838446656) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028280) (lf 8265006128515753967656) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 9372026969911710318676) (lf 2089183) (lf 2089183)) (node (lf 3473689) (lf 7010528450110397169700) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 12751192120) (lf 10000343173)) (node (lf 127005875298439) (lf 8855337954478412857360) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912724033677) (lf 131953610063926) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 7231790284410349322248) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5167521805) (lf 918841536568459288) (lf 5167521805) (lf 5167521805)) (node (lf 16174817449) (lf 7822284261949826400280) (lf 16174817449) (lf 16174817449)) (node (lf 123709085524113) (lf 7822284277342989189172) (lf 123709085524113) (lf 123709085524113)) (node (lf 1080995317913796814) (lf 8707628891700623392780) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 9150485867354883948574) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272217) (lf 1080987063388209210) (lf 15101272217) (lf 15101272217)) (node (lf 8523833459) (lf 765702107344224292) (lf 8523833459) (lf 8523833459))) (node (node (lf 221205) (lf 5829855753602429288464) (lf 221205) (lf 221205)) (node (lf 112713432342661) (lf 8855446054063609479208) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 1062965519932293132) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 8707718976887310499876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 114362363281476) (lf 11208302727)) (node (lf 57728185999369) (lf 9150296712871999160344) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 123158187999296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 855758700152291336) (lf 7315742795) (lf 7315742795))) (node (node (lf 43431850270731) (lf 1008913529518686238) (lf 43431850270731) (lf 43431850270731)) (node (lf 819754100241744018) (lf 9150341752166807830558) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1744981) (lf 9150593965840568942644) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 107761535320076) (lf 16175177961) (lf 16175177961))) (node (node (lf 954846693886673028) (lf 107214597996598) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 113260972589096) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 9371864829330008408128) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 1044928582776586282) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140627843072142) (lf 7379454313390888255504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 7527082324569524437036) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 116009483894820) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 7010564480006927826982) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 105563317338136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 139651667968076) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144620) (lf 6567707499954620760076) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927828394321764486) (lf 819749701120606252) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170901) (lf 112160789856286) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038938879508502) (lf 8855301946572114755638) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16711852213) (lf 936826793187803150) (lf 16711852213) (lf 16711852213))) (node (node (lf 12282159251) (lf 136350381572154) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 7084369471799921393704) (lf 69823350956063) (lf 69823350956063)) (node (lf 794717) (lf 8855365006862502707272) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 1062957274937262148) (lf 3514795) (lf 3514795))) (node (node (lf 8265006124671624741008) (lf 112159850332176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128107132035269) (lf 1080958476085575724) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876165) (lf 1004396186398179364) (lf 1876165) (lf 1876165)) (node (lf 3342661) (lf 8707664936990316838954) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 7674701312056231444522) (lf 90119)) (node (lf 417827) (lf 136349106503696) (lf 417827) (lf 417827)) (node (lf 128107668906121) (lf 9150503889449974857772) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 1071979317867429924) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741897609229) (lf 123155503644696) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 139651802185806) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177963) (lf 81373255860236) (lf 16175177963) (lf 16175177963))) (node (node (lf 44531361882121) (lf 918828892922937388) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 136350046027806) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 7822338321638029361206) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 114358739402766) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 918841539252813888) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 9150404808059149271080) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 8855446071655795523656) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1062977066146562152) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 11945836594) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1143993478645497872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 123157382692916) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 1071972723750453328) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 1144021517400522768) (lf 10403029131) (lf 10403029131)) (node (lf 15906218149) (lf 9150404799263056248856) (lf 15906218149) (lf 15906218149)) (node (lf 114912858284177) (lf 9150404814656219037748) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856897103) (lf 90169349013516) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940557) (lf 548922) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813353) (lf 900806791725006878) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 1080973869248479290) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 7010564470111323176980) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711134356) (lf 918844288233209928) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614019) (lf 7600959370658021179432) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1004396184519131144) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 7010564478907416199204) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 15570108472) (lf 13221601413)) (node (lf 1035927981061849222) (lf 8265069165716397735952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 13690830906) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 10738532360) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112709673787525) (lf 1144021517937393688) (lf 112709673787525) (lf 112709673787525)) (node (lf 131952939434128) (lf 8265096191712208519192) (lf 131952939434128) (lf 131952939434128)) (node (lf 8855378520966094717072) (lf 7822320306140008218676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946257) (lf 8707664920497642422284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704458261) (lf 16644595832) (lf 5704458261) (lf 5704458261)) (node (lf 66524816023577) (lf 9150666011339979096094) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007709) (lf 1144050653250650170) (lf 1007709) (lf 1007709)) (node (lf 2089211) (lf 1062939682751217700) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399830) (lf 6346391609265000529936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 105564659515436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1004392886386851854) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 127554355527716) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 8781713142954398154832) (lf 13356032135)) (node (lf 11342749833) (lf 9150341748868272947224) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297862) (lf 113263120072776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 8707800026287440527368) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 878301994170105896) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 774706001218994206) (lf 1482805) (lf 1482805)) (node (lf 14564368581) (lf 864791188308705334) (lf 14564368581) (lf 14564368581)) (node (lf 1990835) (lf 8707908114877520871436) (lf 1990835) (lf 1990835))) (node (node (lf 2080579607) (lf 954870335600754742) (lf 2080579607) (lf 2080579607)) (node (lf 4362510381) (lf 139649252048936) (lf 4362510381) (lf 4362510381)) (node (lf 1826971) (lf 8265096213702441074752) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 1062947379332612146) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 106113677910161) (lf 94567664025616) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535120453701) (lf 7527091331768779194412) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 122608298491966) (lf 7047258149) (lf 7047258149)) (node (lf 3244349) (lf 11140530214) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 7674728333653995716650) (lf 1204357)) (node (lf 1466531) (lf 7084360451406527102992) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 8265096202707324796972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1044957720505810986) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261177481) (lf 878294295977984016) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964941) (lf 6715425574329711493144) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 139652204838996) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177957) (lf 801728703997820940) (lf 16175177957) (lf 16175177957))) (node (node (lf 1225023080250834952) (lf 1008913530458210348) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 7084360459103108497438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 9150593966940080570422) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 765699907515662356) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573011789929414664) (lf 954868685058244672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565935550622) (lf 1008898681950650408) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810637) (lf 8855392031758801862734) (lf 1810637) (lf 1810637)) (node (lf 3457297) (lf 6272640672762163413028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 104465550524466) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8265006115321614434320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 12214288438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 720652915320127496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 12953428137) (lf 927825091356999704) (lf 12953428137) (lf 12953428137)) (node (lf 123709085556937) (lf 1008905279020417076) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 8560036924712169029644) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 13423108168) (lf 14027071633) (lf 14027071633)) (node (lf 66524816023607) (lf 1144001175226892318) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 954876376337989690) (lf 8120901657) (lf 8120901657)) (node (lf 1693419988264484920) (lf 9932570644) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1269787) (lf 1144026468625399884) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7822338313941447966760) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 950340894631034892) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440927) (lf 8781451909986754379812) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3342697) (lf 107764890763326) (lf 1105927)) (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 16107044922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 90169080578056) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918813498284261508) (lf 810737553727979550) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 92369580261406) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 9150503893848021368884) (lf 696403) (lf 696403)) (node (lf 1657386792662171728) (lf 1044912086343680012) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 83418980840614172431630340) (lf 98966985719860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94300641436780481642561560) (lf 9150359772062875484200) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 679963) (lf 8265042170506912530496) (lf 679963) (lf 679963)) (node (lf 17114816747) (lf 1062940782262845478) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 8855148803294062952464) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 116559775957036) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 1044957718626762766) (lf 1990887) (lf 1990887)) (node (lf 3195179) (lf 7010528451209908797478) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 130857453863016) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 7822194189957278826520) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092016033906830) (lf 136352864600136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 130851011411976) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 918841537642201128) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187621) (lf 9150359766565317345310) (lf 3557187621) (lf 3557187621)) (node (lf 974937) (lf 1008906378532044854) (lf 974937) (lf 974937)) (node (lf 2040051) (lf 81373390077966) (lf 2040051) (lf 2040051))) (node (node (lf 3691241495) (lf 112161125400634) (lf 3691241495) (lf 3691241495)) (node (lf 1423172670513905708) (lf 7379508369780556333096) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 2056395) (lf 9371954901322555981888) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 129753110380600) (lf 3187075) (lf 3187075))) (node (node (lf 123705863905425) (lf 9150359758868735950864) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 8855256905078282829868) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 127557510103144) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 114360350015526) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 114360618450986) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 819734300911386640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 9150593961442522431532) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 14161362986) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454313395251101828) (lf 810737552788455440) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315234829) (lf 8264952076524132401176) (lf 7315234829) (lf 7315234829)) (node (lf 62127843385361) (lf 136355548954736) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057627309) (lf 936836692819181580) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059469) (lf 1116999921515298860) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322663) (lf 9150395795362336374814) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 918839882200645690) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 1062937482922655764) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560971784) (lf 1080969471201902627) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139650796011678) (lf 7527136365566029725736) (lf 139650796011678) (lf 139650796011678)) (node (lf 778271) (lf 9150593983432754987092) (lf 778271) (lf 778271)) (node (lf 3375385) (lf 8707610890496253411364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 127555295051826) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 7600959357463881646096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 113261912113206) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915977) (lf 76974940848136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 89620398686232) (lf 1155085) (lf 1155085)) (node (lf 16174817453) (lf 1143997876692008984) (lf 16174817453) (lf 16174817453)) (node (lf 123709085556881) (lf 7379562419573154644020) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 7010528436916257636364) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 9371810767442782191646) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368537) (lf 1080980466318344250) (lf 14564368537) (lf 14564368537)) (node (lf 1693419987324829752) (lf 127553281785876) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10671579283) (lf 1144030864524427348) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 8855392010868080934952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 1004392886252634124) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178789) (lf 11006312484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 130854635290686) (lf 4764803079)) (node (lf 31338833158153) (lf 711652307900809240) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 112163071557696) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052578913616040) (lf 7231889363602151653384) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828891648401540) (lf 918841536971112478) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92487031319405306755432466) (lf 7084306415907579953182) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728707) (lf 9150539922645040398388) (lf 1728707) (lf 1728707)) (node (lf 16175194349) (lf 8707718963693170966540) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108257235077) (lf 1116999922052169780) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840811) (lf 105564391079976) (lf 3959840811) (lf 3959840811)) (node (lf 104576584825608356753915930) (lf 7822338327135587500096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 855777398426681386) (lf 2089087) (lf 2089087))) (node (node (lf 8191075032088930599054) (lf 6641584550441164013584) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 139649520484396) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 950367283447365652) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 8707628905994274553894) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532266470469812234) (lf 98966247473176) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434573) (lf 123158993305676) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 1144021519011135528) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 10603675678) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 7600923349557583544374) (lf 974919) (lf 974919)) (node (lf 2040037) (lf 7674584203072756809742) (lf 2040037) (lf 2040037))) (node (node (lf 10268893319) (lf 123158389325882) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956091) (lf 8855247895680004816936) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 8855355999663247949896) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 12751994942) (lf 3326211) (lf 3326211))) (node (node (lf 1008894837821472912) (lf 9664151568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527527676485877768) (lf 927836086473277484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941733) (lf 1728672) (lf 1941733) (lf 1941733)) (node (lf 3195205) (lf 7010564482205951082538) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 130853293113386) (lf 1335435)) (node (lf 99517145063557) (lf 918813493921529872) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 105565196386356) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642343) (lf 1004417078864248894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 819738698957897752) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 7084369478396991160372) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 6272631652368769122316) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940559) (lf 12215148598) (lf 14026940559) (lf 14026940559)) (node (lf 1107986125593821334) (lf 7822239229252087496734) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 1080969471201902650) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 91269397528596) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 1144019866924613667) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575585) (lf 8855301938875533361192) (lf 12953575585) (lf 12953575585)) (node (lf 1826975) (lf 9372062998708729348180) (lf 1826975) (lf 1826975)) (node (lf 3490073) (lf 7674611236765148987428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 13153894456) (lf 11074084997)) (node (lf 819747502366670982) (lf 9150485859658302554128) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306155323533) (lf 136351656640566) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 81372987424776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217707533) (lf 927848735823216664) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174620817) (lf 8855301930079440338968) (lf 16174620817) (lf 16174620817)) (node (lf 132505178546321) (lf 8265006135112823734324) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374734) (lf 93467883945996) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 7822347315643144585246) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885001) (lf 1117015860944044090) (lf 16711885001) (lf 16711885001)) (node (lf 8523833451) (lf 801730904363253796) (lf 8523833451) (lf 8523833451))) (node (node (lf 172045) (lf 83572547584016) (lf 172045) (lf 172045)) (node (lf 125908377247941) (lf 9371954888128416448552) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 1071979316256817164) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 104464611000356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3441009) (lf 127556503011396) (lf 13355786375)) (node (lf 11342766245) (lf 92369177608216) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 131954281152576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 1044909887320424456) (lf 7315742763) (lf 7315742763))) (node (node (lf 17043571204103) (lf 1080971123556745246) (lf 17043571204103) (lf 17043571204103)) (node (lf 1089971177462849698) (lf 9371702681051725103134) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 12544200349672429731908) (lf 9371954894725486215220) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16175177937) (lf 8560226075896518934540) (lf 16175177937) (lf 16175177937))) (node (node (lf 954862087250813074) (lf 864791188308672547) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 532539) (lf 116559507521576) (lf 532539) (lf 532539)) (node (lf 2056413) (lf 7822347334334842257472) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 1062942981286101034) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140077751713934) (lf 7822176171160722800656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 8264952087519248678956) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 122606553661476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 7674647266661679644710) (lf 3178809) (lf 3178809)))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 109961363914776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523123217) (lf 116562057658446) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016382146554406048989228) (lf 666609714423037964) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394254614662) (lf 878301994438541356) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12148056213) (lf 113260301500446) (lf 12148056213) (lf 12148056213)) (node (lf 1777875) (lf 9150449851752004452406) (lf 1777875) (lf 1777875)) (node (lf 1876181) (lf 7674701296663068655630) (lf 1876181) (lf 1876181))) (node (node (lf 10671546503) (lf 136352529055802) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 7379517376979811090472) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 8265096218100487585864) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 13154648132) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453030032) (lf 113259361976336) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912455598217) (lf 1116987273641410604) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876133) (lf 122606552809508) (lf 1876133) (lf 1876133)) (node (lf 3375433) (lf 97867943788586) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p28751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46be037818ea35b0ebc7bc51ab8bea08a28d4c59f070e46a402d81dca353167c1c39191229e06dc01351778afa45da8d3d17702ce21040e387b58fe61ed28d2c587096e16c28d1c57d0a5245dc0c891a19072467e437879a8e271c5c38985dea2cf21fc8b3519d8d66119a8cdc59d071607642b98764a327464c3d551998e9e1d342ef515f81de11a241ec83f107944ee33186d522750b7609d82dc8137427c0c840998132002c04d463d8c7a457a8cbc6ab0d5e177a8cac543034d0c36194830ca31716548c5519390fe20d28b3c59522cd46462cf8387231f06040ec518d8e0e1ce28c5c5a7106a21fc8b3c7ab10fa459a8c4c54322b945d62cc9174a30f06e407381d6a2d7148c267916a8fbb1fcc3ee51858a7e191439c5183906a460643f887ca2ff040c0e0517d8b1e1a4c3aa517b829a45ba8bcc5950e220e143ad51778a52169a8bac5350b0a16ca8b2c59922c945ce1eb8410a2e302f40378e2e903b0fe4400c81d10f620028b1c54322c5207e437881ea2df1604267851d09c645b685d907ea2d7138c0c89169903a21ec3cc5167838e13ec3ad51658a7645628b1c1e302ea069a8b0c6090ec5457e38a859d0c62177c3a786ab0ec545760bc81a6a2b71bbc37b85de8f6720fc3d947a590f61e928acc5890b65455e3989155907a20fc43951538f5621fc3f74f6b86f20cbc7b551518f5621fc3d150e38b32438a8a7c1b903b1085e01c8216a29b162c1dc84eaa2970d1c29781948f8701d43e188770f01186630c86170a3145263908764a28f17642e6805d048545164399143907e1e7a8a0c515081544fe2f7864ea27b17c4327513b8bde1a7a151c115019909fe33480a9054609fa89cc0b10ae9035e16080d381a6003406b51378a7e146289ac66904f544ce28b81a8a2631b742f7860f04c6193a3fdc20f22611f3e330912e8b73183c13190f480b3016410087cf046a16e42de82150ff644ba3e7c2010f861f1443b88790f6e1f3c10a85bb225d1df628185050ef91fa642c87e8a26304ec17e90f28f731ee443c87e0a25f028c13a512d815e09f2895c57520ee10d406a47fb8f9a1eda222c8330ff510de21b84450ae944a65b6835f16d5449e021815aa24b197c3415123853609fa301c6c50c0544861ed8026a23f083c2e685d5048e005c17250c38a6614623e8c04b21851dce3e8877321c144762ea86ba8edb1db400447718ee2002288dc6710ae94466433885287970e9c22183ca8fa721dc3e947a1832a1dfe3bf87a0a22f15bc22646038cb6180c33e85c310a221dc4215115874e0f2a889c0670a3144463048650a21f1824327476f8cbe08143b750f580c6090a3b7c0a1085a1dba874c01702c1215e10490e8908b170c3e2887910891dbe33f88510ede43d23bcc77910ad443643b87c28f8f0824026860104591dce3b987c6a217197c13946658cca199c2ba51098bbe009c11e85df004e1c8c883c18306410b8610485ff0dce08bc00782e0a20b1f1443c87cea1f3097c1049105045617142e390f8a20b002c00682430b9a09f2881c13505a544063e687e4a1ff2f1c15e8b4ca1fb0e9c0268601078d43ee1d3804d0c020f223e6c8770f9943e6121801504f911462838320889711442ae844aa1ef108422650f58f9a09d2879c6e705c543c6104804d0c0208aa877c8530f77219c3dd50ed8bd600dc10d50eb8ce602cc13f50e98bfe1b9c171800f045d439e337827ca1cb1f3443b8850a1c7161429885b0a1c3081402c8234a1bb1e2486dc87f0f5503f6304909281f703ec00a80fc947b1b9c17d8704946f28dc86e90db091211cc5244a37a1c2436c51e8477146d43868708d7708f235f2870c491090a35ca86fc33306922a8286ec497091611fc6c550db9482291423e8a34a1b301543028234969f2d3c3148c02967b02cc2ba4b3b8e161cd41ce886d10de1fc23bec5990b5a1d8c2b784668caf195c56c8b3d0c4e2cea3bdc87110e61dec3be88050f3e0fdc27c8192a1af21c486ac8631009434e2cc8539097a16c232bc65715ba189456d46578c5218ac5a346558cae171432a50d18b3213542988518a19f166429d85b2a19b166424e841d08d142a62cd90a8a19702a414d80cca19319bc35e50c78ce209f2860d0c10d71431684b81df082706e4013440d8826140c20650c3874e13a42fe83caa18319b43358574a17f15040d450bd8a8206aa85dc837217321ec40e50b78b0213840e090b5903e42ce43787a6a16315f40e085a5215f1e9443d8836a157105c21850a78a72128c1eb90a72156104421186090c921aea856c59b07ae107424d8468a157166425190a987ae11b2853c3d70b32128c23450a58b3212bc2c385aea147107422346c18cde0a0235fc6c10b9a1afa850c195213f1eac43f8796a13b1c841ca509b8a8606aa84cc597036a1d040e481ad8eb61ecc41f8886834706b428381a2a12f05ec0db81dea12b1ad407c50938be21932345c68b21231a642ef508f86be0dac5fd508d817a042a845c59703624202844c68d0d36177a843c2d10619421628985050122103a841c52f066a1cc2840c37920f941fe2c8851d0af2169a553caa720fe33fc1948cc2954f2b045538325153541fe19c832d194d41f60b781c6a0f7164424c85290b5541e62bd8591091e14a42d15077814e02ac2ba507582760b82839c201042d) (ReplayFast.packedGroup 6 0x137a2d4c5910b511d6e2ca875a838b165c0e241cb8b2e072a3aec5950eb91d662ca87588ec316543b044618b26118222fc59308bd11662c9845888bb164c22e421984020862109c201042520a641f88288eef20fc3bb4791907e1e423b8c8790ee11fde43c87f6901f218c407478f90c61e3a27ec86f09f9209e437886c900f21ec403480b90f6202a3f6c87f104d106e3f6841a905b1fb442747fd8fda1ff23c2c8330f091f8e42c87e28b8721dc2e1476d90ee1db22e1c8430b8520ae42485c28aaf20bc2ab48299062155a413c82b0aad201e416855689fb209c27e4777905213f220dc807083500263bb8008a5171c2c859c741036a42ca944c605046f080c11b45a38b22168a943c16f038f165c0e345a58b221692942c27b0baa09e4941c01d05c51d7e2ca875ea1071c3c84150818b2e42028b0c59d22c146962cc91a4a46b150c91a514f8b3e453a16ec20f05b945662ce91588f9f08143e7512d841a44b287ac20b21e928f62ff8a3ca1e7083c879485785f6215a170c2fb05c1431e10690c68d830834360422f841208ba116c20904590f0e1d383c287930e9c1e4413f89b604fa114c209045108ae104822a844f0824113424584160912123c20b048d09e610682788b6b16642da45b38b3216ca2d8c5990b6116be2cc85ae8487082c12142418416090211fc20b047d13ae26a84ea878b0e9c1e243c7874e0f1a234c59b08d116de2cc85b687c70ea41f14281841a0a0213dc20d04f509f6106827c88d7166c23544678b36119a236c59b08d911be2cd846e8ed716743b547638b3a1d8a3b3c59d0ecd0b8e10782e285cb083c17242df841e0b7a83ac20f20e9426e0bc909a83bb167c0ee41d78b3e075a0ecc59f03b1076e2cf81da8ecb16743b247698b3a1da28fdc53923f547e63a391f8a3d30e248f4427f841a09fa2dcc20b0b7143ae10690eaa1f30a6487c50a58a72429284bc59f212d4a060b981a4a4ff010404941df8b3e077a93ec3d90a3149ee0e2855308b549e61eb84a7082149de20e844c8f431e844205275a30e009a939c12b0131458638f9160a4e31bfc3799196a2931d1c8a4479f8c561e7a937c68723a949b62cd83d70a3149ae0d381ab02a647728c3c59f230d49a6198816922d547ee2cc8587095e16c288cc591066247ea3fcd1190ff146c62cc91b0a4cf01ac087526582f206a28bbc80107e120162c891768f3f01cc2978349100a13ec0ca879f107e21cc39b4733a3be1cca073c0e701d6009a925c52f069201cc315924aa4c702b40dd5261881a102c2f8860d0c9d169e2c885a6a4bf0ccc3878730900b135429783490c56497c39a84f910e221cc431883f100a1e7c1fa818d075a0504275525f8a5e0d24039862b24bb06548a28734a4b707940d35259883a495e2c3849d088d49560ac91e6a4a7165c0b381c6a4a3124c36851ab841246aa927c6270f5549363a587490bbd200e4378802a4931a3c9245229a4520fc23f9c74722f91ea63f987a8a37f16248df524ba44e0652924c6870bbd491e9218bc6a48b16248e8524386be2f12920c701232d48fe39a886910fb21fc2ca887d0eb5219e2cc91588fab219c3ea523da2aa1cd291dc0bd1c6d48e63a0859507021c443ad52378afa462e3a081b30706462c27884ef035948d638c8738a46702f474b51bf8b3207a48df522380e2488a918c5270e820e0c8c5515f8b3e0f5c253915ea45f0ccc916c70f0e6948ae1d783f8a293167c1c69148a45320443ff44e1899e13828a9c0bd091e3b923f8c59722a51eae2cb839d0fde1fc443f886f0f5621b40e3922789f61cd2912c66323a9488e8ff810d2443200c437878c9803189c3158c00a43f0f3c1fb51ed8b0647b290ec3af07e11f5e3eb8775801220cc3ba51a78afa06c42cb91a6a1cf0834873521b82ce064290cc3451ee1485e0368194a42b27c405e8c08a42727ac05e8be6a0fb165c1c2907ca4230974727520f899e0504271519d87ae4672906c51503491e7686a879ca3fb47f4438520b8caa3e223c9c7f30f25482636f8754902321fc408520780760332902c589032f16640f2853d0b6506360cb84f10319480e2678521029a16042715201817a11e4085514d89aa45328ffc62b0a5601c41e7847f07ed47f6368886190c621828fdc169234547e62ce87150ec9471e29191c6a3eb05d42cf81e103ae06ac0d380e723e947de2c78754a3eb05448ee51f386d22f028f8c74121670e0c0d6c59503591e6e0c78583017a1e6c85981c0a3df477c39851ed817a07028f5c41d0ae9455e05b81088637149c8ab907e86330c6428b831aa36746cc39641ad835a071a8f4c7212395479e0bc8537034d472e2ce91caa2a7071c8a9839ca3cb119407d518f8ac215648c751e3811a42f28f0c599237d477e85c886aa3bb021403e8026a3b7133c1d784de8fb321fc3ec51d9a30221a28ebc3cf104b21fc41284fca3ab1c6c38f85dea3a715548bc51d18b3212ec29c85ae9e830bbc7a051cf910a205e4318816a39b1a4c25c844ca3971d1c3b251c980de06528e3c1470321471605e8e9ca10f1c3c1959086a387149c2be85a6a3831644387874107021d6c8c185a6a37f13042da51bd8a5646ee3128734a37302dc08545a38a4a124c2d151b78c1e19428dad077004d46ce27b83f6a363161c25a85ae908f1f8c2e18859108d)) (q (ReplayFast.packedGroup 6 0x16040d8816717e230245f48be500de063c8cf87af26ed302629181470b024e7c83e4bf193d61c448f889ec919307ac5f888c911962b945788c0518062bba602c58926e52fc60a3858103e62fc460281670a46051c2c4858118062fa45f2806f24d52fa60b381b10a7216bc98384a3038230245f44c038a46051c2c0833518053016393852313d64e94601c70f23dd2fc60b38523028e16242c093ab180a2fc46058c0300de063c3cb90db26322ffa605c1b10a7242942d78c07094602f49588c0a981303848a84c0582ce06c429181470b1216040f9853b25764eb460692151812070443f83af0f46301486d84a3261a07129d6d1f906e24e7c0e353ab8b1207cc448889313de27c49b9c53b26e54c1e9098587214a16bc5f28471093a01bc9838be8981b161c85285af180a11c424e806f181a4c1e1e7930694df29bc5e753a7808a0332537ca6f274e29a29d4c083004d4e9e5e893a3a74641fa9d2c9eb066a27ba9d1c83721724e862c0939ca73f4e5c3d6539d828e138a9cdc55d0b5d4e668f48bd6a72f42e427143298652064290bc349242d4e5696c8834a727127c2355391808244529c7c3ab0ae94df69be85a6a71b01c4086538b8af216929c4c6b308cd4e1e8c9907ea6e71d1c38a87630e721d5437b86ef0c124dca9c2c579265a4c629c1d0db26314e063049198a6ff01bc3129144a6fb0dfc0da883521b64a1a8e9c88323a54dee022822ea6f31c2c39846438c76190c2ef537794e22f8a9bac5f70e094dce33185de905720ac22283b6a6e30384084530d81c23032607c0e1038929c60da930c94df29c45378529181d29c6291851d14e14dbe3fe87c08d6f1adc35a85dea6db17e41e3536b837203c40eb53698c4a14ac3858595082e0f3c3548459102a205c9a588850a9a1d6283ec1b120f94d9e0d881c6a6cb0f8c28c52b181c24ac294bc16f252d4aae2bf90ab2556137a9b1c4df26c3477c396535f8fda20229aec81511064b729a5c80309fa0fdc0b2934a8eef1ddc439535b89fa220a98dd31b03890f0e2fe83c290eb1ed443a5359a15e169a9abc873107a169a9aac177012d3bce0708ef2a6a71a4c34783c6a6a30294066534f86561cc29a6c51308214d2e03581aaa69305e40d5534787ae119a9a2c55108654d0e41e85a8a4df1a3c93753418a0a145c0d2533f808e0f1299ec517034d4cee02393398bfa0f2299bc3cf23394cd62bc851d090e0ebc9535333879217e4226533180c6091a997c62b245d428e24f90a2a36701c431591b2a65b464c2d2532b8116068a994c747264f1c543b15325811606aa991c5030a2a06a2320c6410bbd4c8630091149e9b3e047a6824f1e894c7e28b81aaa63b05d40d5531b89f2116a98cc37f036a4a1a98bc6a908be117427c855303894c561eb84c8a627198c34f53118f4a07028e3c169066a471a938d2710dc520761d7857f103a1382987c0e110dd47be8f784e2a61b0e0c929530b8b2a05a43888777110e1d62984c459239e1d62983c16701c2063c982d19f25994c0e05280d0a603145c0ec52ff879e038497f92cca4d749ac27152ff90060fda97ec80307e54bee11d87230c354a5e0da9296a5db1c2c97650df82ce038486f52f9802e056a97bc8170f614bd69268574a5e710fc06852f18682064427d8730a5df4bac20752ed8d521d62975c5130e714ba6020803b08954b9e2b7844d25cb111c02383c8a5c7010c06652e1a3de480a96fc68b083e111a96ec45925b715443ac52d9a1b646048e9d1d320f9440e2989102a5af177c96ac4230d5a119a969c70b0eb1451695f914524594b4600e815a90030fe440084de827f05f409f52cf815e439a966c7af102a437a965d2bf228a420a964c03b01a2005404a52c78e824b16385875aa5870eb4225522d866a48b2960c3d708d14afe0b4833503294af631291b2a1db14ec2db4183830643b295dc53b0b5d4ae60b381b103894ade85d84dea56b15f42d381b1256720d486d81c4a56307048a8d151038949e60479278a55f460c2d352798a7e192c93c52ad875e138421792ab901e2082954c57925254a9e27090b9254b20dc2d251778afe0ebc8bb84e0a54704e40eb52a182f6009a94fc0b5004d04fe16c813ea53b17f41e3529ba3be137a94cc41d08cd4a5e3a0837f03594a562a9845aa527169485d84e2a52305ec09f435b86b61fb2947c7470ecd1dd63ba882aa51b1c843b2527b8d8a1162935d169031d441e11c9106a3834704396445788ae1fb2918c62507f1488e0268601045d470e8aa85aaa38313dc1f851a98e8e1d8a8d1d2710ec5467620b8458a26b1aa422c512f8be60f0a891c421004d442e01e804109d5440e2c285aea1db05f401350df8b2649ea86cc53724d5431623f9222a16f06048d450b18b22468a3bdc52d0ef542662cf90c490ff133c85b487b8b2242c243cc1b5246121de29391c08edf0a3c3b7486f87064262436c4a52339085e2f6821690c716448e14859841a44d2427c20d22452126101912e90870d1486f483f840e440a419c25521b120c6102910a905f080487641c98b2e0722119c203046516ae2c885aa85ab081c16a42d7840e0b5a169c20705a508d6101823484eb081413a4277840a09da139c20504e50ede1d183b689cb133c27242158402085210dc2010435116e2c9845a89c7133c27144df899e) (ReplayFast.packedGroup 6 0x253c8fe869504120064655871f0a260f1c157913f01261af420884a3116e0bac4ad48b7a3f20b444be8e8d27f222da8fec8fd05a22402655c2b523961d1c3b387550cc647e495686ff28421c7c289850b0b3a47f24a7d1cb0e3e144c28587470ece47e42ce828319564ab43aa86ff0cc650844a791fd8dae1a7c35e84a1083a15d4234941f24c5253e8e587470ece253c1418cab0eaa50a4a12828306a20d5c8fe8291285e3ada8fec283285e3e724a8c49d0b5d253e655836d129e25449124fad83e2219a746c97512ee489273fc97912f6489273bc66305061b5c34f42298bfe08a250fc0c10176287a5c7cb8f0c4e2daa656ccb11a7a34dc5118d2b17cb05349f64b8f8c4e2e3c5bd8b8d0a4e2f92655c3650b1e16247d687470ece1a848e5870723d232b415d82c106da32746578cab16d647f46584cad86ca163c2c4858d1cee05041b68a0d195e32b49f68caa9cef0a0c2c6858906ca50942c794390ac2472c28b8e7703b2078c73f8a91952228346578cad1956051c9f64e77a3d21d1c3b382831f5a16241b294250b1e50e42bb91cb0a2e141474683a103ee06a41338e7718393a363838e8d1cff0bc41748e7e9d1b32745068caf19562dac247833327e63b3436d8cb09d133a341428e889cef0bc41778e76a8730db4a1c51fd8666189c24691fc9f5b47e48f48fad187d48968e587470ece47e495687550dfe4892a12d1cb0a1614143a391f90b3a034c2c79425255950e605d8a0ca86f0dfc57954298cc617eca0e822ea837163437f941aa5c741dc971541ba8520084a0d4befa3d20e6447f8bed11fa2fbc8cb81f10dfe2322a1ad1e9183550c674e8f8b051e3d82175d43106ba0baaa19c35d1ec10bae81e82eb1f7d50c680282eb1f4547f629391fd0e694e7e9cf8734a85f19bc13d542d9f7e0c2c7cc542ba07a0c2c7f354298dfe47529f9c5270c4e48f42d34fada3f231441688c2a844f099c1134d119a2233841688d429a1f2c5c9f98b2099bb337469f82d11a1d0c6e5fd831b17f13b1ea148fad05120a1c7634fad9f5a0a3c75054299ffa3e6c14a8eb4a84f0534399541b8a0a5074a1091d50036506aa12d07708260332a11c663086e03340dd941f03b95086011802523a9507e07786bca83b004400991d4a6631854998541b82b6009c1d384eaa833149c2d3417f8e8e16340bf526b8c9249aaa0bc57b0b4950562bd848d0b49504e07980f1004d504605280cea81f012402684eaa81b091c38f86150ed54dde0b7870f0a4e0e149bb9395a72a169a0bfc17f0ea9470e4139082a377149c24991c32375502e43086ce8a971ec440b87af0b2e03841e784fd0a96116aa04c5310b0a16ca9bfc52f26fd4b7635483cf25b9501e2a884588ddb42243aa46eb85be1bb43758764a80b1924208526f884a009a8a6c5332299468e05e8ed88827010c02384ea81cf4fd4073417f8e8e49bc8d140e781ce4fd40ee81db02fe104a9d8c0452761500e05280f8a80314a42d352a5875e15e4855880b25494ffe3a08af0a7fb15bc22353fb8a0e14542075387a70e4a1a9fcd08322aa2012076c3df01da11a2554cab706fe2aa29d7c70b275d4c3691c87dd26194fde91c8b44a7eb06dc0bd81d8a7e70b44596536fa6de0eda948c1b7252142463319090a7e3163c9f7c69d0ea94fb628e8581091e4a4a9f5c46509914fa601d80cea7cf105c22e52e18a424b82843c6950ea91f6e84387db26314dd62c492ada3961d1c38d93750ea94a860bf92a0a26b122420b83cf226949ee244841724f64ab29e8c58727a14f961b18b2ca7c712ac2da51d782de475a9f0c5210a562b129efd3010b661414283919a8eef1ddc39a53dd8a7212f420853018ac2157c1c5930127b70e2c3b24a4b8b2a164c52553d98b26475a9b9c58726e54f5e29c84bd0b6d1cce290873309c54f563128f88a7a706c492953d1896e16d29e7c539097616da95fc52f00de4afa9e6c06b0815421e0b790868fb71ecc3ed508786fe421a9e5c0ff095603d29e4c049278f17fc11753c5a78a2bd41c18c2ea78b0e041c28af6a78730fc628837f160d4ef629393bc8137059c04d9252a783012c88a53bfa3b21cd29dec5210a5e2b1a9ddc60d0c1614629dcc57909c54ede244881ca76b2b242948d96a76715e424c8af195e216929d8c5fb055608ba9d7c57923dd4eb62bf91eea7570ebc27053a58e624e7e8aa85a4a72f12a42da53778a92151c0d647dd8fba22229b9c4b50b694c361c09086a60f14e42d952e7a3b248e2958c3ed1efd49ae1eb84a50821485624c85a890f7149c43d51f1812245fe0bc90bca2a34e4420450bb828a42c2194c145065130369228589096a1a4c973917c98171a4c8514c098c5639aa5f8c70b17d3059c8594af190fa20d2577d0bb24052b9e1a4818d80da06320b1c58f0d26111a0afc163001e057a53ac48f017a21ea539c147216129be29f8645081123264648bce93e3003404a48c9978e29bc53488c903e607ac4f88ae114d71c2c0d8816723e22f124f8c9f114e61bec535836314d927c64f88aef0df62b8c1b18ae693e31ea44f348c9919247a40f581f314ea27c457887a982ce06c429181470b0249ac271881b1046436c3d4917f038923264648a6897cb053419591ee919307ac0f988c917ca2b9429181470b022b9c91c939711012f9629181470b12))) (q (q (ReplayFast.packedGroup 6 0x1d542c780d30ece47a476c942f11d508c600287470ece47a411887550b1e50bc18d80d30bce034c76c88eba4260c1c3ea835720011f564f680bd17e9179e2f3900b05163b5a2f3c28d052e3ada18dc7470ece0014118942f05d61c048e585130a0a47e48f482bb05821f5418d85e71f7a0a347ce45e78c3a43c41158045007e179c207830704a62e145c3862516fd1f565a6825304aa093c7df822b007e3972118c2310e8e1d9c16bc0050cc61b5c17591cb0e3e1c6c285859d07321af41d087010d3e50842c7841d0aea1c0c46481e30376007c01086b684631d1c3b380050cc650bc11891cb0faa0aec16b8fbe8fab472c38f87470ece1b5c33186bd000a50bc11882eb0e36142c282859d07421c0434f94210b1e10742ba895111d61f5435b81e3004206ea3eac59d23961c7c3a387670dae198c35e800505d61c0434f841d0a16163c2ba941d074250bc118871b23f247a40fb88eb03721adc06687d50bce0c1c4b548eb84123efa3eac5c900420eac00983a70d3e03342c784490936179c183896d0c4a258a2f3d00105163b2a2e0c19d0125006600c801b23a908c610887470ece1b5c331861d0462001417582cf23960c6c1638301074209bc3808703033a00f4a10815c86370a441428eb7024a3d5a16bc5fb283a08aa112c5fb045500163a382250eaa0a748f491cb0e361c7c3a382250eaa0bac15782d723f21a5489f82a70d361a7438187670cc6507488a828305ce0e6400285c11faa3f3c7c7831b1fa117063aa900d06160d442e04005a3d2472c38d871f0e8e08943aa82eb055e0b5c8fc8695227e0a9c34d869d0e061d9c331941d222a0a0c17383990bce1f5400287e791d63eea002c28306ae0014a1685c08bcf1f9c7cc80058bce00123f3cfed0fce3e52475d04d0fcf17b4002c35706de00143f387e50f761f3410d800304ed1f561ae830b0b83256c4ae908885af082c122801b211100162e085bb06ae0dbc3f387bb0faa086c00282d686370d441b785e700721f9c3dd821a844b0a0c17582e723961c7c38d85130a0a1d1c3b391f9073216342c4858f0636253c10e8223044a4454475919723aa1adc89e86590cde0ad42648409146e41441a8836f0fca1f34139901691d70bac4a7821d0b1215dc8e5870723f247a415b829911d60d441ab900c91d723ac4bd897f12ba25bc4bb494f8ea60b3c17591cb0e8e1d9c380894f283a19bc15680430601259e4b389732632236a4a7c2eb0e020c6c14187470ece472c15782b7056a253c156866f0d8227ae01091d4929f47a48e5871f048247e489e82eb0e02163c2c691150b120b9c38d85130a0a1d1c3b390cb019e008405286b7099210244a749578a3a4a4a4a7ca370992411483290171f8a3fbc783825900b10c6e2c7801f002208241068753055a0ad406742eba3961c6c8fc82eb0b1a0c6c2e5870486370bac2c785890b1a253c8e5871f0e361d1c3b391f923d20c6c36182bd04820adc16086d90db62d3438285ff1782255c98089eb142a2fb41688bfa942b28546038ae917ea1f6c5f349eb93da0b444f54a15891e3d324abc95705a22fd44f68bfb17ca2fe24abd1e917de27ac5f38be517d50c6e175858f0b1216342b0894f23961c1c28b91f923d20e644ab83a1055e0aeca1288c9199a27a4658831b13d62f9c5f58be517d90c6e168832b063527a65ed8bd913d22f74a1b91a292af2c4c8e5871f23f244f458a8a1306c6255a509c35106ae40224abd1f923961c7c89e8b1305d6163c2c4858d0aee253c38d85130a0a47a45098d1119ba335c5bc8be1199e255c28e8629091a422466587050bfa17fc2078409055a01ac09680b7142a16940878b738f262102509d1e923f22da458a91cb0e3e44f4175858f0b1216342b0871b0a26145c28287470ece2dcc5bb862b19921c142fe840f081204b49f581df14252dce175858f0b1216342bb91cb0e361c1c28985050e8e47e48f486270c4a2dcc5b88b7516de148424685a510721c142fe882727f2103c3988a6101020c14183940d1fd52c56175858f0b1216342bb894f23961c1c8f48b15171a2e3c65682b517f92c56175858f0b1216344a791f923d233746598bff056a2c525c6d1f923960bac2c4858d0aee1c1c8f48caf171a0cac19f8b7a999b078c0ec4b8d971a1ccc1788caf995e32725c6cd351a6e4fcc5c64cb199ba0d8c58acd2d144a2f9469c4a1399c2284c66d8ccd19aa2c54247852727092c4e175858f0b1216342ae87470ece472c38f871b0a26145c28291f9285e0ad415782b70d82432489e8015001a008405787050bfa42642348471099a103c0358b12994b149c9cf4b69994e2da43138ca4962747e48e5871f23d20904175858f0b1215dc3838b1319620b44628832b285532c62c785890b1a0d8c50b8ced19d62f946774b13983632bc73f8d0f162a2c4c4b78ad0995f32cc6588b6b12de32ba73fd3190f621e3c4f98c21195702f4087496f86664fca175c7470ece1d54175829d285d0bae8e587470ece1d5433191f9255a1bfca10850b0b3a0bac912941b00420eac2ba81bb03c60e8245bc57d27e50bae48d91cb0e8e1d5428291f9129e1c1c8f491fd0d2a1a741758fad055e22dc168897d1cfe23a4746896f065615ec9f948b786c6256a175d1f9255a472c28287470ece1d5433186ff284250740ad84eb23d2) (ReplayFast.packedGroup 6 0x2d420ecd1e90dd600140ec8ffb1e560d4c17c8c1c83b347a437580051ffe47a437580051fc63bec796824f05f20162021c00523d21d1c3aa86eb0b1e16242b0855d2396144c28b91f908d21b5405286b5001600a402180f503b2078c7d8895d0cfa1f9617c82f31e4919f6548821b0fca0d4c3e0865f20561de433e495d9fea3fdc7e68ffb06120bcc5b442d784e617dc16b495b92b60a141488eb492b73e6c1458ea0929f240c7d182911d7d240e14582851d4d23ae14582851d4519b675c82911f3d196609d82e485d73a741488f4885af0a0c2e380050e8e1d9c8f487550aba1c042ff8231285e1bac7634231a3961c7c28987470ece509416082310d7909ce00c800523961c7c38d87070a2614143a3876723f247a48ea86b7232e1964331866f0eaa15dc2c685890b1e1c1416b864f05d609cc17283a1003a003c35a8125085619b43f5c7eb05160a447d047eb9d7a0a14752466d8cda0a341498e9e8d6b0b1c06782ac88570e6415a842a8cdb0e6405b8297055a0b1c215c1ed119109ce38282eb05ce19b413980b7055a0b1c4f587e5113a17ac019821b0f821de434181bf08561b54261812d025e103c9e08f1084e71c1417583990cda1ad436a903705ce09cc3f285e30cfa214c3dd889d042a1fac474c2591fb522767d383531f351fae12782148fcb40b41a98ffc84e70dbc3f287eb0f9a1de433e82731ff919f62f186cb0cf91b568148fa91fbe40c47fc824f06a62d5235ac4c9024e0ad44f58ec106a63ad2336c2831d8e0b1c0928f6885d70e6417f8a3d07420bac15a81ed024a179e4648ec9052e0a2c7fe42eb858e132411182a5222a102451b8ec3037e3ca216bd1cb0e3647e43a3876723aa198c3aa858d0e0a163c2c48561232e1adc00c80050a26145c28291e907320abc15d84c901a60e8416b82e105fe099c1348411035228dc4648ec3052e40ca16bc3a101a619bc331866d07320b5c2f38ec706020bac0aa88c88bcf034c264824905ce19bc33182fd05ca007484a81df03ee06a40488a370d6a179c36a889d052e0a441a98fa0913b3b8444dc28d1d711b560698a1f14263b341848c2e8d6b1b5435a8bff17ea2fe43ea8bf717f62fcc29092a48dab034c8018eb91fa6401c18492128d6b0d4c7f48fb900b23bfa175c3991d8e0c0446481e302a203ec94f42d78732005c1728ec71192078c03f80fb00d1006600291cb0a2614143a3876723d2006435586b50cc619bc4ad8755281a447c2c4858f0016005402e82bb055e0354264826304be10447638a371d8640a47fc82cf86a61f5200cd1cb23aa1d1c8e586ff0ece47a4998871f0482503415d82610016005c38083a12396145c28291f9244a4dd40b085610352077c0fb4005a39647a4002895b11d624a400c4231822a049c2344019a3f21d1c3b391cb0e3e240c002831b0cc623ac16b823105d61c048ea88e912fa39dc8be8a1512f1001647587470ece240c331823105d61c0c00282cf23961c7c38d87070a0a47e48f482bd05761c0434f80190b1e503435e89510daa227435b820912f225d444d8971060215e424c814112ad22764b9897f113a25ec4bb8521093215e49d283051fd523ae3a387671206198c1188005239647a44a7801911d650344ae494f8e020baa16bc7470ece0b5c481c2310e8e0bac381800523961c6c3b391f923d21d542bb85890b1e1c044a780d315d22c4c4f687d51202240c5fa8bfb0d6e465c24784c91dc92c4e17580050e8e1c0c57487550b1e47a48fc91cb0ece08c42bb8589059e1c044a788eb0e360e644ae820b12b6097c13182bd060250341d093c10036232484286b7099628dc1a8905095d300143a387550b1e47a48fc91cb0ece0bac38182310aee1624380894f01a623ac2f38ae906a2287a574c0050e8e1d542c791e923f2472c3b382eb0e0608c42bb8589059e1c044a780d311d6158438d85171426082c998895b03be0af41d081f704be098c180940d2782006c84286b7099628dc77082931d45284e758828d1d51253e475871f0e361c1c28985050576256c4ae89eb129e0b043278a130cf62e2c6968a158c4e3fc24a7c94f1fad284e6958d3712f625e46a18d3d0a42030435b8d3108ea4a949558d27075a103c096840893d70aec5f18b4d17fe2fd45fd833312da0b045fe496d8a4e12349d2494f85160a341428eb11f2e01144a7495d86ae0d447e7495b8e3e0902118d1e904620c2c1a88c2e929f0aec11547e792b625748ea46d592b62574848431b8daa44fa118c23106361f9c3a387670cc600148e5871f0a1647e42ce86d7285e253ca0e80190d3e27ac2c782bb07421af420e857520a619348568963839e25b24a7c5f10bf6258a3f3c7470ece0bac00282e7073250bc4a785f10bf617e43f39008929f472c3a387670cc6006400282eb0e3e1c6c28591f90b3a0e6436b869f0b1e1c0c4a78a13227e193415d83a10d7a232420e90ad03c615d44b6c0ad01e9253e480890321210c6e118800505d6472c38f87470ece47e438088eb129e0c6c15d82c1227a284c5e2494fa3961d1c3b380050eaa0bac38088eb0b1e1c7c38d91f90bce034c4a7896d01aa007c8cb82bb13d744f4115896292db179c8e5871f0e361d1c3b391f9002201148cb82bb227a258e80482851f75253e010801301a923ae106866f13d609f218dc0050e8e)) (q (ReplayFast.packedGroup 6 0x25c6130805d12d7185412149698b36167c08c80fa92cb015411b495d820203ea4adc59d0b3e0e5248bc37f18a524562ce859f12272d545b38383159d24465c48ad506fa2e4a487c59b0b3a1b5c35f490d8572242e07d8dd291eb23d45aa49098c0e08d2483c59b0b3a167c5848c8701c22822482c59f278924062cd859f15ee312407089f691ff02bc36048fd836215f40e048f98a3a4e2a47ac59d0b32167c5b38acf246e2d82479c53d0b6523c62a1873891df19a414e912c91d31ff43c348e7828a0cf485848bf825a16da456c53d03de4692455c3cf08f6116a451c53d03e2069a44ec03b02225042447c88f1aee11ec6c54891891a2242449c47708fa35d2448c481092635ca447c475090e35f217bcf191e920bdc7b847e58d620f7423347db8b1e4bd23eac47926e11d9e27190b523d91b56292847b0b49180e09c80ad004d179e2f186028aef06041c381e703b90c6e4428887102e20f422c84ed0b490a8629b808502ae0692139c52509262bc2122c0410be6100c1e340d18cd217ec150869e80330a7c02280d4800b47a48fc874723961c6c00280d10032172401080250bae004c13987550b1a16242c78705048a0af415b82c101aa08ac13e82e506360c02122d1cb0e3647e413980d100321d1c3aa858f0b12006c002871f0e0e47a42f38245227a15dc3b382b51282251c0108013019e1f5447388f511de1b5444747d58042004c06787d512d622644b286270fb51f564b789428ecf15dc00985d7004a00842e480d5045609f41728ec71226245c47f8b4d12de243a2f3d1cb0e3609cc06880190e8e1d542c6858f0026175c0128021000a47a41cc82af01aa0e8413e82e50bce034400c802523d2472c38d874704e61d542c682af0bae008413e82e50e3e1d9c35e858f0026035415d85890ac20e9c1d5801b000a144c28b8ccd01ea11a42669085012209a485f831b9d8e0504484890b121e4fb444942738ea6472c28287d51f5a09cc068801907561d1c33b85d70042172400d87670d421c7c28991f923d20e840f681e30dae1a7c157831b0d7a03d423484711286008400980cf128e0b5c4b489ad11e6229405e862706663b3a3eac27301a200648e580130bae00942e4871b23f247a417287e5255a1f5434f82a702ba0c023f2c0d10032472c2eb870328351f563a386d70ecd1cce3998fb31f2a094472647338e66092c12b8e528e67397c1268fe484e71a743a3917d0b3a034400c83ab2396142c2ba8677074e004c01280210ece1a8428291f9074209cc399844908e2251c4a082d712851cce09280cc8dd723c446d88a3135219f44d84699915622a445f88bb111619f607090c485af149c16b85aa8857218441d42d7a81620ea139c86703d606ea068c0050e8e083c104820d05ae09cc33e80d1085517862c6858f22290346008801f01a21784221875484e7472c38f91f9055e0adc89e827285af0b5c15a867d91f20b04106820f0bb208240118011003e172c00291cb0e3e142c28b87470ece16744ad85e10eaa1a7c09294228bc3004400f858f01a90b5e8e5871f0e8e1d9c8fc82d70bc21b6489e45e1841a083c1048005055e0b3c215c95b11f10b5e106820f0412001413982bd055e0b5c7d5902b1ff60a141a9890085af08341048011003e083c00282d701a2256c4488907017a3b2216bc273041a082410780052396144c28291f923d20b3c4ad891511fa24443128905214a103c842890d00d622b429392ca859f004400f80cc84e70014106820f0412238c139889d124909ce139820b041e093c4744273841a083c8158ffb06a624920ecc4872549035e5bb862516dd010e00780ce8033006400291cb0e3e1c6c38387470ece47e48f482730b8e17c437f82d70086035c21581d921120abc15a87550d7a15dc2c487010bfa17fc15682cf0faa1bac3f285e10d3205344ae867d17662e0419587328cfb02f44f089e50cfa27624aecec520ea3a123f2cb7113ae1f6e05e8ee88fab3f847579075037e3c72375c5890aee1bac6148a05191631e45f28c908dd71bac6468c7b1856281c5f28c928dd71f5419987db0dd6309ca138c888fb731d4a138c208fab1f543758ee91f8e328468382f3037e1cca3eacca31a120cfca1346eb891a32941258fc68dab02f44b68eb306123b6235ac3e5076d1a665dc8baf17062ed433ec32b12d917864f18bbd176e2ec4247814d12ad0b3e3a387550b1215842ae80050ece472c28985170a0a47e48f486eb0d82003400e80af02c2077c2348471099a103c03582cf0bc21f947d845e195a22da473f8b6a859f0b3c4748f90859f093c1298fa483b31d1c139842b059e0762215c58f0d321d52167c27305ae1bfc21583a084632d346008b4f1831076613982d70086076438086ff000a47e48f4839926ea0e8446481e313d208c476487d524261f6c5704231980e305c4f78be51825076613991cb0e3647a438082de81af1d1c2f880050ece47a48be82bd056e0b045a687010bfe2f04a1786eb01ae3a8444e87d481af0bcc06b824f2045035e7ee8fcd059e3aaa021c747008645f415b80d680870b5c3a391cb0a0a09cc37f85f10bc2171c00c80050e3e144c3b391e90bee1d542ae85890b1e1c042fe85ff04620abc15a829b0d7a1bac0218465099a103c01d86b5003a05847d881d920563f74793824f05f2) (ReplayFast.packedGroup 6 0x18ac1fc4df384120c026f3c1411a1d2cbe1c193fe964718949a549dd8c4a189c4ee49d793ae2c8c5974ddf8a72128c8b94b3b86fa0e742788b3a9ba7105c07081c525ee116a6e5d0db2302372a43ec54726891fbe1718322873b1c2c1be839d0fe21fbc2aa887c9b9f14e425183d70812104402093a89b970df4962855524a525ee297897a9b93105c1e78d2a9b7f1c3c3858d009b6f0ea426b85189b5715ec2d14da98a6e054c9404d738a4235ca6d3c50526793696107820b063d3686281920c97e702345f98b9296470dd45914a478822102c2f9c5f3222919e62a081a6885f405c1ab903480f712442468477148d01e6267857f100d000603c800100f50ec62448679076210ba397c72f09de1cda6bec6a90ebe473c9f34d73a5361cda6a6c179264934f610e88d386021b9c17248d191a2234c0134d3582ee02040d24d2d894e4b02695c70b0e821aa49844d278b2a4604412854d2589344625585b10a06141c234857103ad343e2bf93aa96470dcc1bb8b228fcf1c843f34d078afa4e524b7c70f12dd33b629393ae865305a41944ceb8a5e485a66ec51f276d336e29792ca99ab14bc8a24ccf8a4e4aa240ec51f1039333628f917692b719a44ad497d86f625f2447c891111d224e24088928b8300f42e049578af2255a659d3bd2769106e297922c874b0e9420d46418bfa19024a8c58712a100660548018844f00fc113486d8a5e4f8210bc59d10d90806100821699630a7442c4caf8a3a15e495345858a621612656c53d1f5932960f593de99430bfc9e44c218b124aea60cc74106ee4b1260bc6a9280e1d72603c46d08d60f7c9374c018b46124c41d88610da52ff626a90c297f711ec1e7845897ef017c1fd83e297eb07840ba81ab230e47725f9c5d10b92194c5d7864e97df022c3284bed874e0eac92b4bdd8756175c1d485d109562f725f3c3a7075217442e48539097a1024205808f0c9d2f9638a88f097c712cc5b84be18e164ffa5eec6bb08cd2f6e35d846e977b099c1154bb98ae61d52462c8c50c4a22ea4b6c57b12d92ece2bc8af0975f12fc5b84b93874e0ea42a0840e91d74fec85e466d91d619b25c7c3830eb62e3627d81c69717004c01080cd01aa12e40b1421184220a4c3f54b878b3a135c1d4897f8e4225fa5bfc49f02c70e9c1d5816296e30e9c1d4808d0a82102a537c3a70756163c349844e93df0eac1d4938893230e9c1d48a6e930f09a45a7497f82f214624b4c1752329256e14e869e922b245417482ef1f6924567d782f32049243e4c383af1321213e054884e884b03a42128468921b0f3c2c1852d075e051c27091771036204493d45858b0a13aa320c4e9079118e631c86408cd7182433585de921714f48ac45b98b722f32483c59917a124164029183247124062cc859f03ed20ce2d49193039116e607089e68ab314bc973922c8797011c2fc83ca8a1f28bc6ac848b1a9d0d6e1ad855912b60dc45bf8455120a242c2dc850f057a0aec12f883312020a146e3490186a62402419c59b0b3a1afc2cf8dc91c2a27bc48089070d520e0c57f450f86b6256c2ac837108aa241448585b90416143c288831d05b62dfc48a8969121a243c7068dfd04ae20cc12c8da71c1e451c4bf490f922a243c5b8828506a60a2c48081231b6d2dc64f582850b361674703828d06a638146298c490dba1aa4627496992b60dc4482850f0a220bec18e45b98b36167c4b480fb057624545b890f50b72171411589ea96e3166c2cf800b001a03fa487c90f16e115661ad88590ab12e166df82911c0d15662ac85650ea9256e4ad8e2496ff0d6c2ce859f15c22f5c1c18bc496d709e413d800d16d52dde6f982931bbd20ce14282931c25080e101883296eb004406a4059850a01625b8ce19051a38a25b7c5ff04550896022822496d7171c1154b69815209e25a7c5f5162b01141154b13824207ea4f0c39913c12ba608e80fa95bf183c120497f8c1e17bc4bf4ad7836a494a0ecc52b03b109ae2fa826b15ab00fc11549eb93d637fc6d4825b1c352b463c287be9523173434f4a37818a009a4b9c973166d1dbe2f4876e942b197c13a4a139006487a4bdc16724b9245e30a8240921b09246e58dc704b2095c6e789ad1b41242e28785110641115648b897a86b70d6c22a859f0b36243222ac35b08aa092448582cb1ba604746fc490b8b36167c15a890a93df166c2cf8a05160a0384641435b92b60d6c71249ed95f2316407089f88cff196c33f49e386fa0e14618435b8b3616742cf891712f60ad415b8901120e1afc1c18aff06b62c1248bc59d0b3e245c629837d15ed245e2ce859f06ea0ddc58449058b3a167c4828b09122e31024adc9e312b527ae4f5825d04ae38024f5cdab04b236924f4c03d012d279602e824293c70e7c6fc49ad80ba23d6307824288ab115415788f492231c4494b445592b626b448889e108aa379a4d6c2b1135a37e24f0c9ad1bcd0d6e3548e2c86b30d641ad49d98a4a35324ebc37d06f60ddc58d49b186f2310222ac59b0b3a0ac415c812f023a244435f8e211c3e373422a8b5c935b16642cf81fa92ff090c00d85de847b009c11e831e922316742cf89110b3a167c4bf8ad707062e8a4bfc59d0b3e0dd41bb8ade92fb0e141c08b2492f716742cf897998862be41c18c6292ef0e5418e497580aa24224b9c37f1a45)))) (q (q (q (ReplayFast.packedGroup 6 0x39454381ad06be3502072c1b10a56218c1af883521b6460407291a714c2071c1b584fb156e2ad453688b511724b143af86950e7a179c7b740e586be03947f74d05873a0f94393874707a21b0c3128f89108b45848494797838e13ec396464186be31321e9c6a10da10f46682835f189d0ec61e983d1076221121f4c04b0c8106b60b3852b0b2e1c2c1be8dcb035a21a43cb854f0aaa0fa439a4f6b892616aa682c2bf174d340e281846887d3452c96283e926b521d6845887523792eb6312925097574a742754ba7a4322e961af8b5494c320d441c90db104e489c0e3475b86be314a2a3c70b09a61cd42a3935689a71c2c91f44d18e8e45842f88652835b0d1c0b3852b0b2e1c2c6e5837d035a21a43cb92530a9a1cd48a58fe10f5d0cee19d8345068e29821cec4d309a214f4485858921a60e740458d4d03860e4c0d58f6b02ca33a49458d04873b13442c484d30a7a16c4255847121a63f5c48588ad03621d6c1a288ad12163f5c2c490d30a7a16c423884ab03621d6c2c4853d0b62434c7eb890b07391d6e5d68ba7174a2eac385837d0d521d7c4428887102e1ecc3ad919c873b14f41ce812d26910e768d18b3b073a340a8d1c1b10fe2341285ace471e9209347a84cef90d2151c767439d82de0e72268c4d3209a13441af8541011a4d240d88cef065e1fc2268d04d06be134c8bb84d1185d0de61bc8c2e93630df44d84b3b8c4e2cea826c35f18893f5e2c491e095330dc41ba8fd70d4f456428291ca8d4b0da454c44d3a16a116a268c5272099116e1af8a7a87e3189c36843b38bfa4452072cfd7234d038e842845b09a2134c1d883f10d4e1a9407180e50765465e1b69080a32722b462e43e78a42133c396900110d221cc412883d07ce16928bfc13101b207140b291e29f2f1c9c32a8d511f2e2e521f9c3cf08e60fca8bbc08d22fd45ce0a081a2a2a332dc5b68909193d1e763ce921e87670ecc3ba40ff8842107407f5147897e10428a2c0c1227f0ac45e3512f8e4e19547c491218c4a18ac5cf4d819b02124c23d8d8e9b0336042408d78a1030ae45e34ea1867e42026d3c1790346369c75050a182ce42840e249098a564cba422c8451211447e05e83af10fd441e9998448a1eb021c0aa81a28fe30de40b787f0a1bb0e547bb50c9818604c27eacfd50391431620e84a10899430e2f6821aa16b0d1c7b8509580c603d2848c413019d1df63be86b3095215742af84670a261d8a842c473266d4206315872ea0eb0ee404684b324c12ec683a8d770c562ec283ac6270c4a2e92828d2fd107141367de886910e6436c41e90810a92169a81bc0e118911cde312852b0e6d203e244880e951f0cbc19d8347151d40d6662832b1a0140ce313862517293fd63c98822904333cc1998b948eef0f3c3bb480f8afe0ebc3128ff48eb713e40e34431903620848c0880f08621d6a818c09124d540b6391927ca057442c0d44ff58a563fd2814c747071e1d92812c06b0345408e0bc900b812242fa804c7010dea177a803c0e11505400e2549102a00314849b14ffd8e160e0c3a092c51106209c3964ffb891248727fcc67b178d3fde29c84a30b5d3fd626f88212172435443591c09fe3189c3974fef86fa2a327f6c47921553fa61d78fd28837189420d4fe5875244827f1c48b021d3f861f484fc9fbf0d0419a8c9e9fbb1e240854fdb89460f5c29c91511bbd1cde41387369faf0df46294fd5a1ba042a7e9cf79225e3e023bec6b309524e5c3be85ae9ba7165c6e944f389e6201a7e8c7210ec5374e20b80e108f2374c0e284f31f9f201c3d64fcd99524a2c6624fbd8e1e0cbc3984fbb8e8e421a7dcc08f08213ed620b88110fda13cc8ce4faf9f5e34741be8d409f5f0dd41c18d6e832b01cc0ca4f6d8c563db27d6c5c90ba2193a7d5c5d10bb61c946db4fa98b9217443264fa7a77619325edc5d10752175c1d58bda9f4b172c2e9864e9f4314848f744318aa210c27cec2671d6d3e6e0bc832094cb016c07a49c394ca01c44e14f978c4e3e227cac04d26413e4631283af1ef53e3e0378e469e9b02647234557882e0f3c27e85569e571c2c3a08383247d3ca68b0913c845b0124116497b80da25ea793c0491d093c963138f6c9e3b04ec1714f078e461c748444ed78e163b5c9624eff8b96176434f4efb8caa3db276bc627277d08fe11f824100ca1862059c0b305013b3e8c092c49d97420c43a93189d8f0bc48134ec38a0a141c18f4b839d860d2419a8b8299ab01b43138cd49d8b1b0c31380d69d8729941998aa28473141c282831f1b4a08e21edc3db0106103a760c0e108b53af61c18385142d3ae61c4928c9d633ac47b74eb78bfe0a9458a4eb586923dc2758cf17031639120bec319064205f41714eaf8bfa011c88a431582ce303a189c31506261462755c34916c13aa639087689d4b14042ba4d7f8a4214ac6bf4ea19b4a4772746c475282d3a162fd822e9cff441c0134e5f8bfe08b272ecc9507063132729c7af23a50f7e1ef846e9c9b1d1c3aa4e2d8b360f5c5fe4d738c5615fc1d78d72977f4a2c5df42398472009a228c50508a138a612e810c9c430e0c9634e1ba02e0a348344e158a4e169c41c8827233e4bc2709c40f262a1032707c3d708493836387934e9c0f0ebc82e4e0580ba025a700c487075e4adc2d24dff88d611bc1eb84cc9bfb) (ReplayFast.packedGroup 6 0x14ac69180e506822cbc5ec85371a82243c48590e31b7e11c425585831bfa092470a886910d621c441387d92302202c86a80e3133e4da44c48cf7131a05bc195838522f2349c187875f0aa21cfc39e83b0933f394c67e40e3902236fc29589a3133e35c46b28d730c4a0f3c20b80e29c2b438c238890b1b7e14dc3818e151d4246f49b4832b19ed3a8667e816f261a347a70acdbf206a46f46b84dfd81ca0f9439386551ade0cfc7b64d738b2e34048eb8d649adf14ac2cb8b7d02de34126a0cb2f1a4603941a08bd91fae33ec0b78d411ade4c3468e4d4181ca2cbc7eb8993132a05fa691c0e506822cbc5ec85371a9a339c6918d59172e242c7eb90e3067e35746ad847109561c2c39b8d55102a220c96e4d23868214dc6738d4d01ca2cbc5ec8d231ae6350487184710956318c62f936918b135062958d409b970f7428c4d739a460d0429b8ce70a5635340728b2f17b23f5c6a0cb9d1ade0cfc3158f2b1a39348e1a080e5165e242c62e4ce781ca16344878ce3a1a631525ecc5370b1a1c0c65f8cb912163f5c86990e3198a330465b847109564da465d4aef95de41fa39ac62b067e1cd25d8c0e511712e6e7508e0d16f92cbe2d0890e948f14840a693ac921f0b6c072879e916b32ec1b18d188f3f307c1f9c36318850f9e1998d7285b7039462e82db116a0d0407283e707e6022c3cb43f381ca315c16d88b50f3e0f9e0728c5706821c0c1f283e7010a0f14045806b0a560394243857b0b4a20e440183f3075e243a1f9c52b07f20fcc7bc862b095a2e62487c52b1ad61c2c5978d1a87cf039462b852b0af6121c2d288370f4a0d0407281a3028223f40609080873b141498f42db957622d429583e506821c0c07287270afa169c41c882705b624241ce83e7010a022c1e28b97173619547c88b9e87cf0d0438180e507ce4cac0a08c5b266a315a1f3cb97173645cc99a439d857e2d5a16dc57d116a14ac2d3883910060d0438180e505b633e467a9335075e121c0a0932b16fa18ac81283f885b715f445a852b0b4e20e440183e506821c0c0728597073a01ac04582db121e355c6ad8bb110ea0fdc27c84f707cd243e2958487121e18941fc83af18b5243e2958d69173e0ebc6fe42db8e060f9404283c5011601f439081791b4a1d1c3b18f7f0d5e243c121831f05b649021cec72101ca0e7462b879f8afa14ac2d388370f4a0d040d1814111fa1c0c1f28155078a039439393351ad218943cf8d6907ca19547bd842d18010e763a3839d0ec522d60728c5d01ca22d42938a471a0e318a523c0e506822fe40468541269230c245cc5270afa169c41a90db1172341c98c8d229173340491b8ce6916b03945fc8c5d116a0d042a0808d0e8e06c438180e50a4e15f42d388351076436c4308bd9117225bc943837119c643d48f185150a2e291c3b584710d420ac43678ff918ad338e0728b5691730d040468541269222e25ecc0e518bd2e9e1b28bc6957f189c9174abb81ca317254cc17302a2069245cc0e5186122d61a0808d0a824d2438181c3097e40a42a0851326820554523479fa65605045ec43d1875a05042704341974e0f449e8834087a3039462e8805106e42e42be8a990a5e4e741e846a786ca34721e8c0e518b50d0607283d106822aec2c490d315723f5c55f9409101e2af21a0c0e518ae0f441a080e51fae162486986a718aa059c45a88b9075e12243128fd3121a12ac3cf434187a21a9c0b380e5068235749458d168683338c1a083d08f3f35949458d18868303947eb81670d4e165c29790e3095614c42c4879f1a0a1c0c1a08fcc9a0b2e8c5cf8b990e162982671c3d10b12434c5fcc0e518a91a9e297858921a606c4072874722b21a9ca0485b50a0a0dc4255876324a61a843d687b12172205c5fc93a11aad2fe62978c55210a357c5efc1471a1d2e9e0728a7c87a303941e88a7c956f41dc06a4341868205145d3921a87a32adc1e84ba78b0606c43cc87a5228a070255bc0e515322adc40288370f4a2e9c5ecc8fd05622f1c1b280c11a2d2e9e0a38c5a956f34741b2913e9533039454c8703183d1e5e1f2912e87a30f44072852f02ce1e5c54c8fcd156e051c38188b4956f059c0d890b11f5e026a1e8c0e507a23ad45ce43d18e8e0f448d34a9982ce0d0485d8a6d86c634721e8c371251a0f447b8463b8b1e12cc04783b90de6103431d92df0c85298624491350d52105c1e788152612153427e48b99ae24a2c68f48b59ad64a2c68d41498af2052470a4875892612346a4484388f6358a2fcc5f922291eae3d58a63067e2a4a3d5c34106922db23cbc16706922e8c9458b8887a3210c531833516f90e7615c942f0dae2f1c0d6cf61051a3e2a072c39d174e06b41e8836906d61eac07282b117b103961ce8ba701ca06b41e8836b06d2353429e8f7107360ac43cb8bde8f571c3c19788748d4b01240b041ad838606b47b8839b21b906b61ce8ba701ca0f441b5835f12164cac0a087030562423c5fc849312ad03965d380e5068e0d7c1b582b114d903961ce852b036234140728a99035a18943d541ad95323f5c45a86a5036214ac0d6809b028a338a45aca991fae2a240d8852b035a026c0a387031b390396682839d01ca3dc41a38fef150e1e5e31281b10a56218c41a883921b6209c3cb40e5974e03941af8347057e2ad2072cd05073a)) (q (ReplayFast.packedGroup 6 0x151427681c925ee3b025b7d2d916dd2e7613182ca973705048b74b9986fa459a5c6c4830b52268c41a4b81a1b646043ae875f0aaa2e325b7c8350b51277e4ef806f175118de31b8738965f46840c74b2387560e9c2274abb992e1aa464243e787ba11a21efc41d07bd0ec61f383b11aa10f9e24983e695334d0c4434a478bfa111a4d1c81121b603840e581c909f24a524cfcfdf15260cac55049958a2a0c824c4d03f07da411a31fc4a71c1d18ce31f863293070ebc91849778a824fec0d446338c66177a4b0ca010932322a487c4d7271d23b61a28ff0917312642d54843908628a424c8d508d9b189436648ad889e112c20e84ca915705e44bb4843892a124c51847d98d2612c42234797841e37ca3bbc081217d1cfe20e846a8e6f15e426f437986ea0de239ac4db09b20b9236ac649081118ee20e93928b97166c8f543c1878213aa2cbd049051a4012268c0e1262d10c61a493f2877f0e2453c439d80de4af21a0c41d09364d1a16dc06f02190696241857b0b4a20d486d8811027d066e39083890ed104fe20b80ff81c24c6a072c349066a2e02071c72701ca0d0407188ad034a0f9407f813f00d6022c16d8995132632fc5ce862b067e0efc1ce819b0862022c86c84210b2e3bea1cec8ad173a0cfc315839d0863359c90191df0e5d0e764568b9d0c56163c29b84eb075a0e741e78d61083a165c3cb43bf81920db45e342db877e0b6c1a0813f0116021403580ff034a14ac1f280e30b1e039439385cb0caa4484268849308622bbc62d4431997a41fc21888390942200c90f8cba8b97021425c86932672112a1dfc0e501c603245e380ff06da0d9465442db868204fc04580ff034a039416d8341027e022c07f81a50a56038c07281790b96050431d879707ca1c9c25c86930b2e058c225841d084243641df85d312a623b44c586530c560cfc23d90408c7702dc15045cba3ce0d022cbc58f23990fd623d90510da90e76295872f21ae0fd209fc34101c622b455d80e5034a14ac09f839d068113466608aef1ad10ec6249884285b714ac1f2857d0b4e20e44138b9b22a104fe15f80e30d2612e407f81a50a56163c07281b10afa169c41a883921b62044413813f0262113406c8415083a071445584fb19761cd45cc413f834a14ac1a080b7027d03fe1a080e3115a039462e83410762022c03580ff01c6069429583e501ca1c9c16d8655224215f42d38839104e200c26884931f02487c2508cf712122e621d8c34101c622b455d8341034a14ac07283b1073b15f42d388370f4a068c0a0839d11f9134667e8909173d10c61f28f81220e124c23d841d1ac50ec607f80e301ca0b6e3f988b8827f45cc15040ff8682038c45680e518ba0d0407f808b034a14ac1f280e301ca1e5c04580850e06163c25c869302c60ec4883844b0ae210841e485cb05b647740d0813e876302dc06480c3054205046d382d916de0c0207fc34101c603948c980ff0682068c0a081a50a5603942be82a1073b1e5c1588bc7052e0d9468f8625180103fe1a081a302821c0c0d2852b07ca038c2c788ad01ca070c3f980ff016e3174150c57d26b223f207fc4b9034605540989107054203fa1c2d36109c50a861ce817900c60e5419041a5834a038c5fc84b306820a841d841a5834a03941a0919301c506960d8834117f2023407184b3070a1c9c293857d0b4e20d441b90db0f4a06940a088fd016e45fa0d2c08d0a822a642598be3265634d40d28da102ca104420581c51f4a0ef406c90c9004d0f9e2408d4a8763150404681a323c614540b9840b077a05821c2c341070a038c45680e50fe62ec462e4385868205e48f18bf885b74d248ae808500fa054401384210186441a150c34101c622b407287270e0614dc15082db17f202345f184b307724984205863b07ae264c4a9899912c2262c293870f065612042be93a485b70a841a0853701c61c9c6a6907505420d0429b8d4d01ca3e5a150c3410a6e038c25c83850e4e03941a080e305420b6c4568d4f1aa64ddc67942db857e12e40b186930a6e0b6c1c2c08d077245048f142db9306134493842a181ca0d04071858f0e0612e434981790542465c29b8cb712a602341dc8da90816111c2108fe481c70d040728597165e038c1d8852b05b635646ab85890a7a242c7eb85b1099e35746ad847109561c2c6aa83cf0d522c8c9ae42db86820b6c29e83b1121616242d884710956160c07287371b7e3f5c29580e30e7e18941f38d6f0eee4da46af8cf726560ebc1c281411a1e451421847779ad635943ec932a87cf18943bb93691abe0f9c67b47779b7e14ac2cb8d6b1a023594267816f06661dda39fc2db0b120d0429e85b10956039439b890b1b7e3f5c1d8852b01c6165c6b48d7119fa358c1c2816f079e0f9c6938d051036379c99542db8e6e2cbc07180e505b632fc67d8d6706561c3c52347378762038c1a080e50e6e1cfc2c4853d121616c46a6847109562624487862526d2357c4c6d34922ba01ac0a08cdc921f35a45cf890f1ac526266b58ba31aca243e8ae862b0fb30f3c0a08ccc8e7f0ec40718b2f01ca35b44078d668e6f2cbc0728fd718b90ec6072890f0b12338a187c50d02ee46d2071cb2f068203945ec8d2319ce038c6ac8cf512163f5c871832b1aba356c23884ab070a1cdc6aa881511060f3c60b40e399ce) (ReplayFast.packedGroup 6 0x16cc5ea86fb23e51cae0c38555073207cc0f588c913ce2b8488181670e5616cc5ea881d030e15541cc88c9220611c40f58ae10362059c0f989e70a7614b4037875d093a1e6c5e5481d830e15541cc88c9028a1bf45e0475d93ce01bc2968167179a303c97f854b0c3a46322d9c1870aaa491c1cc81f303d623244f38ae12206059c2d9872b9792128c2578bcd038a2f2a2d9c1870aaa491c1cc88c9220607ac57085b3178629ac9cc45b38aaa07cc4f3806f03d62b840d8852f066a42842dc84a926fe2f4a2aac55514d21cac8fd8587179214b469a8bd327a216cc2da89e70a7611c424e806f17aa2f3431283cf243e1ffc86d881121be2b846a082c88e5733f45e5855514d22f4c8b28bd519f6279c248858928124c1c5e78bc90c4a01bc328c147103915562c488f289cb19443278719226d1016092811503ad0d86077857685bf31342728c930aaa139464982df06c22f4216fcb6105be30ec1c48c950e821394649839f1a0a2a1c1c38b030e320dc415a82b7140632440368ad71c8e1ed404c87eb111214fc532875d0e721a843548405215232021b0c3610c7b1bec61342df89ca324c18186fb0dde309c16f82d10c7a2d8419390268c7b139464985558df6309c157836117a114560ba81ab17ea046495144e98db218f2272cff1073e139450182c1057632445b0833f06920ccc3138c27150e30ec1c3838902f249545818c95189a478c5fc8ffc89cb1394543833518760e1c1c48b03192a2fc462644e59ff21394581838718760ccc5b082bd1922189463580910aa913967fc839f06e2139464882b71fd11396395861d0c4e18945b08c6b012223ac2a081a3217a0eb43e884e90282145464484e50822206c238849b134632027fccfe9073e0abc5b0833f06920ccc6138a87187649541c3838919122c0c64a8c4d0a423ff27f8c39f1ee13ca63a38f289fdf09a48d54fe997a23f861b28c4c9003122c1d788008d5b1ab49a34fdf8be223c27e9c1e51ed92ba60ea8ae89f9b20448c084f7a33a13dc3ac4faf8e16168a7d2c17906393e5e81e82f305ea3efc1168f309f230cd48de4e23813238fa11fce23047e3faa59dc34516751d3603382428c7b18f43a693269f03149c9578c1899df05dc04090bc981b149c38586250b4633bc396419182d20cd40c84a47896a1a4c2c48755181a15bc5234f7b8a1a13fc0d443f58a4a0f3c1fa4f6fa2162eaa5d3c0c50196009a415c3a3105528e61af8ba68ee71dcc42449df8e2a1da24e1c9c313be01cc0368a389387270c5624f6d8a7a16da34fc2830d3d20be149882e9e9b197c13b4f2b88de131a78dc0cd014e075a74fc015001a025a3f5c015001a024a33fc7eb052e0a3474f42d58d8e19fa0a7c135029d08d618382d4800f08d400382749df712f4762c5390b5d3b060f788f29d6b14b48e44ea18a823f9401380810815394e080806f1e99012e02584489c2b0e2c0024e1380b6500a08dc11b1c1f06dc0eb4dfd83ae016c4f44df383e223ca09fc81121b606c409f4461895611826f6c17703c203ac0eb4deb834e4d540d14d7d88ee35f26f3cf7728663da26d3c289224935fe70984cc9ae735cc78d82f11f6135ce17c82ef1e5935c6211846e9adf005c00e80f89ad706c495985a89ad306c49c34d678a4e4ad2419c1b11065359624780bf11d313b42dfcb7302150b5688687d312ca16fc16a40018bca0fb400088e9076d168e29386250b4645543964d5d83c605d438a919a8c0706ac0d3805b007a180a664c4db09aa058206bcec501ae18ac6644d578dce0b7a116c2ff0459080e2f28203076e1fdc3e244f9815e0a021fbc4f109f20fda6a5c52d09f206241fb4d41994a07ac5eb8d411a6a2f4a6a0d409179e14842c49307179218945e28741151e2f0c19a838109a534d69b98cfc94d734d45ea8bc703e229ac5344d35978e14ec2c485b303e21be44644ce397a22f0c5ea8ce315c1349e6f58ded0ae9348e68f91831831347e29385aa982f14bc1a38730951f0e1c1d0476b8c324d923b0c399151e2a9a338c67104f515560ba81e3217903fe40890db01fd13b62bd848f0b51116642d8865102220f42d485ab0a8a13b422c42db892a0b6a2a9c7210ed5117622f845d09ee4b6a230c0ef182e07a42ae856108d214540eb41cb8396072427c84fb0aa6155423091cf0ec1071607081b1038a1ec43c792009a2300ac2f1842d1a1f0fb41db4d0582f2426c8c48719246a1fec13689ad063d33f67eb89e71796034c8e24cfb8b122f4c67e8bd71796434c5e484890c4a34145e684ab19f534162448dc9178933f65e98bcb121645643a3858928124f5c43685050b6a2f3c5e4876308e212ac31283af0d422f3484283cf245133ee5e48bcb21c63fa45e74cf7a3ea06dc5fa4ce7a46e2f12671d37717ae338c002409b828e026a671cce315c215f45e2852710f22f5c8f4937d1785338e1c3838b178a2f0c5eb8cc18afa21da65ec1e302f242f404490b6996f15f42d349d78c8a48d22a4c9a3106a15224d8c9b113ad305e0f48d10980314749dc47378a3a1cda5fcc5271afd19ce28f8d0e816719cc05947678b021d9a5f1c52b23652f6629792f0917f07cc45f454b88fe152a400c51f1001243623b890c976313dc3b04ba9883e19d25c7c50325d52e360da918121b61d045c7454981c2120c5c685ab0a92))) (q (q (ReplayFast.packedGroup 6 0xe2c1b8894b123e249449789450e221d0428f858124722bc4441893d104e14f448489df11c50f8e23d817503ce478c03e838707160dc41f1894b123e249449787110e82147c2c08af102ea079c1f18543035622fc49e43e383ce05d4193847b23c601f41c3838b06e22f444908929129a24c438887410a3e16045788cad12810c9e03e84dd02ea079c19383e30a8646540d580850a2a00940b043e380fa0e1c1c583e3185e314c6288c1d065605346768cad18990f8e03e838707160dc41f18c41187e306c3a08bc924050f8e1f185dd86c630aa1f1c32706c624741f1811b184d0f8e03e83630b020e2c43b8c2c864f01f41c3838b1296247c492891b07c62514290832687c7008c008807d09ba05d40f3816123290c9e91c91d91c19053e1b18c2c80fb01f40f38175230e0e1c1c5837108f6053c29283271872323c62587110e8215f4578432788f6079c0ba9187070e14dc4ef81a70356056416e83e321b2247c49288e3123604b419343e392520d8c48e414fa3c624bc49890d918d101f60f3807d029e50249eb8c68829f01f40f3817523c631aa03ec1e702ea461c03e893d12824364644407d87ca167c1c5838703ce05d429e814f08c206ac03e811b0ba6177449b83e321a245d4392414f927245d47d5411b83ce05d429e81ab0236053a5facc9b22ca325223dcf3d17ea05d40f391e3058211ec633848118d911ee249847b19052fd6238817503ce0e2c07781d70ae206dc234846b0a060ea41ee8bf50bb20b0435d4f3d85be11c47e94f17989a3c3e1b18c2685a31c441689238908b1d1c4224eb58d52412a118c2311f1121ce1e7847d0d52501c969487180de189424b91bd10e221cc86a91431fd1303e1a48e608fbb29947c6430d801a08ba168c7dd02d20b4418647f1865e1fc22a7c4850a9d1f5623c87d48a9f0df40e544f38d524b4c22ecd2b09e622020e5c6a908ba03840e541c582ce07122a5c1470ce513f62a584fd0a9e303a464c1f507322322758c52d235d3aa61c68ea89d3f038423f83cf02ce4c1475a4e9b8b0e37ca74ad40f278d3a46296806f25fd3a2e2d0855481370d1c04d476ba2261daa4d6c14700de19cc7fa8caa8c8b19142a188f10a26102420886f90dee4e42132c2651359302e2c78c0a8cb31b9c32c4e458e2e18c439c4e419e823d8a303c0310c0d277e0f693248ceb1aac33a4965811607ea193c2d1064e408248bc71513be4e043b2409b8362148c04d45178a520ca2120c241122e1c7c8d441db83ba076c28b857327b5200601080250376243a3cac4a5268d19460398650879315fc400420583e64f8a0c9d1690325053e0f78f6c826b12d4881402d808e44aa014c28d1eaa19dc1028f3d1c8a00b47ac814f07ca081479e867705060924133825f1c823d2c01880551d3600a2016c2051e7a0a0c300802d177a3902016cf55040a3cf402682830c0208bc17390f10492053c1f28ca105f63c3c7a9802d031604d412f8f4b00aa3a5211ac1350469053e1028f3d050625947208e8b0492097c7a58f551d223d64300804d045e0b9c0268601079213741f482fb1e1e3d4c016818b026a053c11a87949d23081479e8e8b04d23d7412f8f4b12ca390402a8f5504920a0c01883ed1d223a6e1738ca105f63c3c7a9818b026a3a5603b82350f013a4633b820500523cf2745c2051e7a19dc722ceb7286108de02a860504aa08da4b2c2051e7a0a0c01f867704ce50c409189649a23005406649659d3e03323fec263236d0a8e05282a2840b0a247b04029850608a465085ff278e4dec1248029009a00fc7458e451fde097c3fe8f5f1e2e3df48138f871d623d3c10280a10746181402a80770f0244343b68965026a0c0c1708f668ffb0a3c7878f591eba3d547a583ed1a22062c02a87878ffa1e1c03b4e8b84920a0c73a8e9b1d2a38bc7f7825f0bd23a647458e9107da181402a818b0f0701dc3c187870fee20b41db867b0c593d1e79e828d1e8d410614982851ebd3916722828f1c812ef601f8bbca07f01049b6503585160a4479e502985163d82813cf8707da3df2812c28b1eb9403e14180d29ff30f9404a427784ee17ac8728da69fe307bc0714fe987ee3ad2782d0f5004d2e061be8b8088bb1ed444487b1102e0384354845c9d9f14fc9774e73a542146272cc721064138e638893fe9a83051c2704d3583e6433a3b3c1470a461d9a3eac0bd027e1e243ea4d0f8076025400a80ce94d716040a381c08c97192c5354cfd83d6219a67dc583017a3fb25fcc06b217d2f462a18cf6979b0f941d7848b1d2e4cfc7bc4087810e06a208dc17503c2461c08d91dc8b7f16fc2d44bcb882e4d7c8554bc99d9e206a535c53f0821299623286be845b17fc1164849841e082c18c46078bca343a003c6070cc2001a2ded10d0f9a43842de8848947f06c407090a093cf279c782475f8e161d7a4f3ce3907da3c0a4bfd00f07da39624bdc58b0772111a479c091217923ae081818e8fe306c43f8481d89b20b8a3cdc05d13d10de61bc8af506e62bda3aec59d12fd16ce3148a3e86bb310c57c837f18610c2e1ae830b185d0c3e0b9830e8aab2f442d98a690a7a15542dcc5890b5d15562aa81f103ca07bc29e8ae113ce1e6c07d85b9059246c45e580d30eb91e6e25482c88ebb02f473945b38b662f42395c627069225ea2d9c72b178e) (ReplayFast.packedGroup 6 0x24bc2a5863d14f5152e39383711146152c32248a393ee41ec41c91c3185d152e39392c71146152a497cc3b189a32545438741258a22fe8e188828af305a437c832798a21c0c2ee41698326046c1c3838b02d2324461e8c4f19160c9c64b83630df630a2193c57910ee32620b4c19300fa0e1c1c581691882282464a8c8f093214741938c9b11f220e44138abf16ce0e2c62982af0ce70d945eb43278716314c37d814e82d305a4339807d070e22fc49b892f064d24de24c86fb140d24be49792390df63142497c887107a23e437d8c8c917f01f41c38371117e307460d8c2513e61d04388851d276522fe1b1807d13ee312c24c814d12ad1e661b28bc28ce7064c16f416983261e6433982df00fa0dc40b48c4b14024b1c451d18320f505a6385872700fa0e1c1b8857902d21d0457884990a9505a61c38c2f02d20cd4539467383261e641c383710ce630bc6268c4b14f615e40ba896f16aa23cc6068c44910b409474c47998a4e1484644467386e24b1c443883d032601f43398c8911722802339c371258e220c41387410e16064c03e83870ce6280c4fa89bf0af209cc55f817513f623cc4ea467386e24b1c441882703260e1c3cc85810ce51e6624c849718762a1c6358abf02ea23cc5b0467386e24b1c443883d1106209c3858193070e169461d8a87157e05d45b088f3114631aa0c9c1930aaf14e4433419386e2064c2ab838b18e219cc9638883104e0e1c6198cad210629fa339c55722ca31bc29c8cfc8aaf16841c5855717ea0e2c2ab807d141219cc0c9879918fa32b44978a8c8f330e2c2ab85870f3237cc5464799870e0e2c2ab8c410236326403e937f1411155e3398193023601f41c383710aae30f44fa84970a3e0f948b28cad0b1230fc53c85b5258e18940378883104e200c4c1921f186a127445f45578326046c03e92391106467c3cc8a0522ca32b42ab8c968f33064c91c8883104e1c443cc8f91110242e40c987410ce6147c08d91650b1222142da849d17be31ea3ccc1932472220c41387110ce6147c3cc88a38c4a1cb23ccccad22ca2a2a339d4090326046c1c3838b191630e46478673195a2a12339c7112472220c4138f9122ca32322abd2bf1511064e1c38c2f0236313c03e89f710ce14f429d853914f631449bf8c4482370af42ab811b03d64f3c03e8b55032629ec0ba8df30a7a15840d58dfd034d064e03e855713ee046c0f593cf188a01c4a048c4b26e6311c1c38c2f02d20cc40a3851f032619ca2abc11b03d64f3c03e855702ea37cc451853d0ac206ac0eb805b057a27a22abc11b03d650249b993cf00fa0e1c1c5916519fa16249cb851b0b6a11c42ab8799151a29fc5408a85150616543a081b30afe02f41d784cf17951e663cc8c3907c632323ccc1b3126e31bc6198c7118ce31948e385950e82105c03c8798926f051c88f8c3507c631ea2abc9f5141226fc50089fb13fa292c4ff81690e821c440d984cf0b02155a497c1b30a5a0ebc05e814710fd247e48f8a5f00de2d6248fc06d00e229fa08dc39f023524261b28a688237046c4848c51070e30bc7b882bd06662d52484c11b05be0e1c1c5837112120adc1b28bd4921315f44718c41057a2d9c1998f7091c71d049629183283118f653c863d1519191662083e3193518f66608a8a8a9727d46608a068a2f0d945e743e3866a3dc208dc11b05bd0b461b189f2823701f408d86fb05a23c6437c815e85a31bec15e81750a8606ac4b48e45007a1bdc37c8161002e008c01281b7012e49340eb917d1ade1294322411b823605044b486f90df6145c0a381451849046e15e807d070e27dc6178b550df2312c08d8141028e25a453d411b9252249437c8c4b0afa4fb4623917d0e96456c93487170c6223c453d407d80fa046c0f3838b05a232542308cfd237e321c29c853119324f446388c8f121a31f2168c11b03ce0e2c1688c4d08c246fc62486bf189e1aa47c642d180fa046c0f3838706e20f8c8b28c3b05a218f21f1c11b05be46fc230874100fa079c1c3838b06e21afc44292c507c6220485c8cfd0a7214c49e88c6d1916152c63c488587161afc1c38c3f190a2aec67e8e2b0a3614e498583cf18dd0f8e1b892c511062214413881727ae4f4445f83e3186a106c63248bf986e106c63343e38d5244d46198335209501f608d807d03ce0e2c53d8a8d150e1184541916519fa46fc2c48a8b0a722a249e885b514fe2a042388dc882370f8c03e811b116f29ec28bc36314ed046e1f1811b0716201428a8839120a467c28b8c1c8a2b053c62943e385760b0437d811b00fa0e2c1b883e3151631444828c9a87c71c3c1f18a8d19322d9c19a88b687c70f8c6608b5487c7149c19993f907c511ee1988f7087c729ec5468a890e823b5a08dc3870236306c1b18c2e82370e1c08d83278df630fa08dc07d070e29e41c58c41185e1d041b892c5110e20f4402407d870e0e2c1b8807d064e11ec1f18515023630bc6208c3f12421d04385852119ee14f45d98c3a82370f8c23d817503ce478c03e838b06e2046c2bc851d117e238c71c8c5111f220e4413890905762d52471c371071605d40f391e308f60f8c08d807d0af2147445f8c9b11f220e4413890905762d9a45fcc711c72311208dc2df0a2a0f8c0ba83870716167c29e8fab023514561f1847b02ea079c8f1807d070e)) (q (ReplayFast.packedGroup 6 0x5041b1895903b6193c9338b9283b7408c69e419b8a820e9c1d48409081602447d640ff976627fc07f82bb17e503fe07f8bb301ca01e42d084c30b1e066c0ecc59d03b1066e03c89350afa149c03e84810b4a20d48c080f7129903fe5d9893500f201f424081ed1f0903de3a092ec80fb03944a1407992822ecc65680e500f22ecc009802511862f2c0cd89b502ba26ec0a38bf111be07ac547807d187a0e047984079926a2ecc03c80e5195a03dc2eb85d101fe1ae40ed89b90e161aa45f48f8d03d6236a0edcbb3195a2f2a07fc19b176503de5e588c080f306cc00984dd004a03fc0ae80e5176627fc49a85d70ba2066c35c807901ee14e48528cfd117a09f446b40f79f5203dc0a388c7118a2f4207bcf371e76189435489aa80f3066c26e8581082e11dc07b8079102e231a0cdc5890b32255a03cc5890b3214e45f38cfd10020c4c39d874700f2231a07fccad176503de2c9874109e50396072894117660b0444a857d0a4e03dc5d989350906169441a90db01fe066c0ed88c71c2a47a445988a883b715f429384830b4a20e48cf8837217220d486d8a4b03b64e844dc41db80260094010801b1c2a47a446d91c711a1066e2be85270906169441a90db03b60d8c525858d033614041898e150e062562189c94b11c1076e463859d0b1a076670a894a81ff03dc457857d126a120c38585270b4a20d48c087410eb21a8407280f710821e4c41b90b9036603fc0ec8527274224e20ecc533033503fe009801b012a03fa0cdc58d074e004c0128bc909d503fe07f806f126103fe49a8e6908ae131406c915714dd03de07b82c1176503de072894101ee2ecc49a80ff0336076c1b880050afa076453782b71715076e24185270afa169441a89a311ae2a045f088e083b326bc43c88d68337066c5d981e300f9066e4ef8bb281ff2ecc07b88a101fe22340f1819b114e15f443b86991131066e010801b03b503fe2be81c310f22a0445340f781ca24d407b8541033606d407f85270af621e40d28e8d114e20d45c388c881ff06d420b88a5017a11e407080ff1fb9066e07b854103361b54446419b81ee1504072819b0daa23720cdc19b01ee15040098021084e033c49a84170b26176c26b80250752149c2bd8e8d106a06cc05e8db51b620d643f68e8f06aa0b941898e9283372ecc0f18365056e232a07bc42701ca2ecc49a80210036131437581e301ee066c44688d511ba02f40ec84b511b5066e0098021084e033c0cd847901c202f4738419b882e229444f857d0a4e21e474688a7106a436c408931917f62264350819a8dd7109c07284c5126a0e9c010801b0dd6222c0e180f71176229444f84752359222e37584dd084e039426289351116269c46a80bd1799269e5d98021003605d407c807d03b9076e1c580f903b5222e1d388a5113e11d470346eb884e039426289350dd6222c49a80210036070c07b88bb114a15f4293847510f2169445388351762232686d9319113122ee23c8ef2911724d40728427098a12d4375c0130042109c06789b3140211d491944b581ca24d41d385370b1a13ac0a086d5111a11e425a46d5976627fc2cf81751c2a3eac34cc38713bd12d60d988dd017a21ea072cbb3195a2ecc07281f31fad03960728bb3126a164c36a84b50d3222a445e88bb111606cc2c18ca503d6105c46394090e82230426783af15051a6636a80130036025425a8021019e03945d986990dd607ac46646eb8026006c04a8025281205743758a0122e226a2375c3a7028e3c5473a83af017a227a34cc8d7134e22840f58f8e84fb2fc44d740e597962ecc15e85d10036090c00985c9056e08ac2eb802104fa2bc40f981c30daa1a641cf84b5019e166449a86eb1192084436f8589000a16e440085050a0e1cec1908079134e03945dc4af183862ecc0098025279e50240ae82c1057a1bac34c81471e3122ce98c88b31496226236ac3a700260ea400d85390daa12ec5784bf583c22f7e0ba91e297ab033c8e24bd18d5241ba5e5c3a7002600942c28bc98e06056a5dcc8a11d3e235a5d9c35f12592ec626b83a90a6e1d72578c09308152aee6508584953316742c48747240a2002541d35f19f51b561d383a90a7212ec36a44b5874e004c1d580210b0e46c485284b50a62441c22386970199116622c86d095031d1c2ce858f100129ce28e8e0088bf03843a0848508bd292e0da831493ff0d8c37d891c8cff3d841ab8f688423084433f49e9953248e24efc0210036078c0ba80f903b925a69969366911315f42c0896888af164c6d68e3b08ae39ba03cc417036a164c2bf80790f621eb453888a6902f26e44dd890d13551ec60b38dd288bf1ed444487b1102e1aa41c18bb108bd074e38a81d31289260e9588f8892d31be44d941d3a3f2074c8b24957994a252e3a38800928b166429d8db69147174400d88a2927b41047a3493787160e82497c14f0741228e15d82428c8b15ac2b285188c7b15845dc457981c21e24900454b8b0e16ba168c1671d21064e2be93f309f642c20b4cf33037e3b720a7c39f00f9046e024822a80fb064c08d8387071615e403e8c91187a313c6608c9880fb05a40c9857900fa0e1c1c583710a9605d43818f17029e30bc6298c1d0e2215f419593f323762d544798c44829f0b442be85270932169441a9181258e053a2a5c72706e2) (ReplayFast.packedGroup 6 0x963308975220a09d2009c193004a01e40ad84ad112a127c499801307560ea401080cf017a02544a686b3251e11bc0ea8e9c812b056c085894102c6251c04a892d08e2348c4944095804a01e40ad84ad112a064c24f8933094a24c400980210036033c05e8e9d03c622bc04a83588327058c4a3810b128201e4012815b093e24cc2bd84ad07560ea4010801b119a03d423786b303c9058e085894100f200940ad849f1266129449884710df224e41d78caf0df6053448e415b82162504012815b05ca251c4c88931090e06ba0adc02511062534085894102b624b40b189330af6064c4a385270b4a20d48c08c191251064e012816312660e9c37c89911272064c82e415b83a6056c0858941004a0e9c0b1893305ca251c37c8991127224c41d78f79195e07b40a388ae85cb042c4a0802502c624cc2bd807907560ea4234815b01de233444181e5929a21e449441d380f20eac1d4846902b603bc466802501b2042c4a086c302c624cc243893105ca26440b38d67128d06be42a893282b7042c4a08895004a004c01081631266033c8a9410b804a042c03c84a91841042e03c8025200624e44a385210952058c499924512620ebc2bf84df217221ac411877f0b1216bc29e88af0efa253438583a720ba492c60b848b11ca24b415d8894804b01e40858025126612742c385b500f2042c0128933093a0e9c1d5858708920ea486681e50b36135c00d811312c61d1c2ba402583ca042c03c859b0b121d1c48781af004a1c5461081d30df247e44a284a3119a24e41b88165126215fc28f81c7075e1eb485c84de804b042c4a185d10b92251c01289390b7e16e429c815a8b7f251c01289390216250c03c85d10b92128c0adc9310c9a18941d785be804b042c0f283a7002600942c287031532056a2dfc3a720bd0b6e3128e4283cb01e408583a90756175c2e886bb08ce128c498888d112a006c00981e5115e02540378079093a24cc44a80130042033c91d41e58216223403c83a90756175c2e886bb08ce127449988950036008444c80f5002607945ea410b82162302086c3ed1ccd042e085894100f20eac08688cd05b6129c6968b7101b222bc26ec52902ce4ad216dc10d119a042c2e885d7128201e41d583a905b61aec4a68467094224cc2bd918b12510b6e4a089311286124c08688cd021601e41d583a905b6128423480d9117613740b3816f06e222bc49088a311650b6e4988943128224cc4638daa821b042c03c80ef1179042e46088890ba217244a18941112a16fc49886f110821e4c41c919f104e126445e80d9021623ec08689470c9a189416d81e31f110b6e49888af24960abc472410d9282225449886f110821e4c24c810d05b601ac0e088ae917b385444c48899286250446085bf12621bc441a90db0042006c07a88c3113116fe4a088951286126403c83a7075223144a3853f1192036444488bd0b7e210405e87931266043424d93cc9193250444a88c100f22264856893309da231e41a90db1185231646089411286225424c8d1f106a210486d8793118601e42eb85d10d7622641a080d9211a24ca461ce1523d224a44669319124123065d98928917b16a44a0435d86f20d72101c031040500060188000917715f46b545478a4e151a100c03904011d3e28e93a2832314bc0c846758e9e19d2459c1791cb122a62918d40914f1c547ef48a58bd6369a450c57b14e520be29193a08d5b0be4417442388461ab244fc589272d22665ed8078911b2f7403c488b854a261a112c2ab0449220e4f7807890f72fb403c485596fe01e21cec52b0739214e42491089067165453044d1890a13421c2c5210709205e2c98fb48fb311dc6e447ab8b1e1f62378c5251ed51ade294921a86770cec3d544e98b12421a22ccbe5123a246c6568c2708b213a461444598e2a46a45f288170e2a0e2460d8c1d1aba2bcc0da891b123a0dc430e8fdf08b21adc3789387184911663508c230902116240bc7151fbe2f9448e891b122d200638b860f11e11eee2be89688f73123c474475980764d42375c14715391b5632f86c7888a215434142018bda4dbc10046b98722053c1cb421b8bd641ca001c85110a61f343dd8a150006086a2c5cfb304aa3e4a1e0c58b07811a66730824d1f6d11d623a8a488bb71ee41a545019f1a3e143638f8a89bb15f441941c18a86078c98e40b98b0202e40a581c0898b16242da85b90a7a07d225ac36b1d15115e28291a8821702ec085435980de38da18dc815110621ca189c1f327ad072e24281ca839306c40e442e5915e250c5d7893084fb15ec20b831b1f9a1d6441a84ef0b49076e42087930211064e1d7893080f324a44ff8079128d03960f9940880fb20f4a0a4079926a2ecc03c85270afa01f424085a5106a20dc86d9181217203dc07288af03b64e840c941db80f22ecc2be89350a4e01f424085a5106a460407b858d03b225320c9c9b91c2a47a44b340ff8692064a072c93500f201f42408bb301ca16842eb85db004a008407f81db23d2076414082e50b1e132421741db81fe24d45d9807900fa15f429384810b4a20d48c080f71072200c45383651232076c4d591ff055e23da0edc93501ca01e403e857d0a4e12042d28835230203dc07f88a706ca24644208793036616844ff80250ba217240cd84c90b1e1a7459180b710f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c2bb473f83c605d42be82730a4e1c44443883d0b4a11c40768bf51b0103b68c3841d01de03b444c81d708d21cfc0db88cb0c261aec2ec80268e2348e461c42738e82078c2be8d0b1b360e04388827317be360a46bcc751896250c0e0875911b2235c0f18a8e91b30d9415b8c1491af235c15b836517d5235e2be8877056e0d94609404b83da0e1c8c888e9231e15c404280c700951d664a68b0085bb12644f441c191ae15f44b38a0111b205d40f18a8f03820b743ac8e9d0176304460a849913d22faa16ed16303c62a3c0ba858f0df61a742b982dd0eaa075c33f874b09f123664a6858f0a8615f45a08b4511b2236c24c836513d22bac58f869d02f248d438c87550c8a17c4306924c92cf0ad4473896706ca2baa4b3d23706ca3052473c1ed0df6239a4a6d237191d235e2a18e4511ae259c91b88d90dee25324b3c855136e23e43a5917c92c302345f748d7a2c6070401e85431c8a167c42a86fb1992058401181b711f21bdc46b494d90aa49348be49479a164c645a14943989625644a18947189647a463a8a851916323c4028741246e20d441c8b012302209c401894b191a4b4c97686a118fe0d841a08a0112c20e746344943989631d44ac894b150a32342c78693056e0af448e8bcf12862d7a4a5c3630df630924a3cc4b12b230e44a3894b150a201441a90db26323854580494b929a252c61c494d95462b2c6608ac8928f30e44a68715150a0d8c402883521b64c6437d8747128d258e2c7869d1c9925661af8c5a92af4c64580494d950a252e4828c8e928f4f6c588494582ea453c782443199d613ec21849438692165a4a0cd370582346a49cd04505e60bd47e2822d1e6924d62c485b4849f093c728476b8ed61864392445d81ee105c22e45858b0a10f48814933a1e635ca19bc337068515fe076841d0afd0cde19d8339066e299a1a1c33b15360d0c66149318a6e13542098ab6925307b4995492185d20bd4796457f8016005406a43ab8a06141430d43a987520eac233807885cb15fc172491d90b219c43aa40118022008c0ae8796803f007c5ba49199cba2c0a48bc56f0fca4932487c01d001e03523f7c5cf0e461fba47dcbc506c62f0247cc5431c8a456a22cc45914ed23de00b800b02c123a6424836100f2039a470c53711c11d6601d87591e35239e0a79163038200f49fa86f902c1239605881d691c3163474a430d84f609e42e3830c91bb30741c08c1a91af107c3ed48d5803a003c06648c582ce239a318c63122b51f762ff937a8b7b1c3c2d144578c1e279446e43e388ae219a1c4c06b19550d36314922a85b70d3415782b7056a0b6c10a434d91ae235401982b7055e3dc41d0838907160dc41a684990b7a2b4c1208f51060e3da437d8add1e520f8c7c48a4f05f60bf432b8541034d16f62be85a9106a2d549c18b52869b30f456d81b1270e1c0c5db422382ce14a43dd4215855e2d820d3c1a702e6234a019c2af16aa235c15788e511c200cc24c8b6080670abc46a83a109da0e1c4708acf06060dc417382b705060e647b88f8500663e2c10a8f4904460a64462867e842b17ac10a87bd0fc60d2c1a68167234e2efa019c283054e0aa414e8f491d3a3d8433f803304260c443db8f51221a1f342de80070fba3bd2472c2b70de30abc5b1454980de2b62276c3a106e20ad415b82af13aa2d8c5b3814f16a62b3c96c883511c22d8424c86f109da15247c28b5916b6126c5ae48e1855e0ad415b82db93aa32b48b282db16c9237e1b791011e9923760bc909b217a19522abc4990da50b6e5b18557013219545ac891f05b5235e15a82af13a9010e00e804291ab0abc5a888cd85e223343fd82f6919b2334178c2f105d22354179822d1e7d0bc67b18e4105e208b478948d59ec60bd478845738ae615849f748d18b9e4472466d0f3001e2312042c1ed010a068a3bbc1770eed22b634e858f1159232e2b88561018e12840778449008204c2292c839104e20dc85c85250e6e0fb4396436986d230720edc1db11f123260d481a302ea07ea463c53b12a11b1e2f486c70069231617d8e5e806b17a401a83b688cb119426342878bf60a9c5de843b054e43ec8788269082102862e28a90804b028412682870049230e28c811d1bed23062c7844c917b0454a01464f8bea09a43274487890e31e42498c64890f121c24789fa917712447c248b38eaa163c06748af94024dfc59c48a399664ef428e85231599225681e8a7716a20cc460d488d80164be2444c23b0641220e0a68145157921ae00692d0864705e43b58322906337b493a482386163d4240ec00f012d1f260f691768eff17c439c477d89b62072330c49d083a4b9493b45d785ea45ba2e4c50b0a1a0c721fec56909aa156c7ca90fb07fa11322dfc7e30f9115ee02085f889af0f9404c420387da080a231c4631c060a346fd446385260a1470843a789fe3a921a1c34316f10d662e285c70d7508ce05290948043125424c8d768037006c01080f483a707541cf810b03aa0e7c1c781d5073e04740fa8ae9046607ec29e846323ca05e432281d285cb147c8ed427584ea12442468a3a84eb28d424c8d748467075408e839f098a07ea0f2c55d08cd074e1c78fd1072906be00b801d01e9064e7918e5b031640120b1c02f04262b4403b415b8ef21a0a085d09d071d025611991051061) (ReplayFast.packedGroup 6 0x21c6391851290db3f942084849a0ee4242289c5130e3a4b5a0adc15b0f810ee634984b1077225ea25cc4b921ed21162cd87231b950ee6210914d077212c40a98ea08bbb177462843398672328a1e0c157078120f66b7909690670f748664825875a3fb240cc35f144d20561af89f69027013420647118a0e075a230c71108c1203624589ac901306c40d98b2c8fb3150481847bb92ca4992045c08b24c90dce1b98c408f6b03044fe4389891e0e223d8c013004d1dd69ca8c2e8eb30dac921474d8e323e9239fc4f7063d1c4637d83608d7b01440b1467f9ae2131a330c35f144505a61d781688c07063c0838a6a8bb30ebc82745778b0e19821fcc4910a3e01c431483af195648841fc451ba41e0c0228bc49d253113de28c86190e990dde1bb8c4c86e70dcc629437b86f629e2279c3cf08e63332043c155010d13be24e927688c30d7c628445d91660ab222cc36b248d106e36088ff11c90c9654b83251549105e2c48e4c87ef46649934273837e09ca1f1d0ef11490d861af836886230d7c61742dd9d62125c6a540f3a6d603cc01340e783c23534281932b011605e48c390f502a2039c11c8027062203ae0758068835706ac0bb427d8e82165422e41ab86be312a0bbc03318b5047e01e90e9012d03b67c582a91d3901f60bb81aa806701f41608a01023e03b40198c75017a078c16084ee810b055404240ed989601f40768365056e2baa076c11f01da32b44a68c8881db01f41608a01006631d42c191e901da123c2d4883521b64c6461c40ed87ee047a03ecc8b1896047c16e803318ea01f45008cad036603b48b1814104fa070485791ec84fb0d8c37d8cd281db09f465680ed191109f670a8cad092202f40d981e31b32070441b88410f4a1e4c8f6814104e7499c0d1407d823e0f8c16e803318ea0fdc24688e704fa1c4413988870a4e01f213ec7410eae31d41b0818904fa31fa1fbccad19110f8e16e8e15191d0b766258b01023e32b416e923719110b76645811f18960b74500803318ea2c042488cad030e322464791e9000a30e41b8816f0f76149c646836306371bec22c42dd86ca0ad45e74205894616da0c4cc8f05ba31fa08fc11f0b1200cc63a8399040a32940f58cfd22ca24d4983851b08e20f8c5588d3b1a723494385860308c225046978625063620cc413880307ee06248de43e3806631d408f83e3237e280405e81eb09dd0f8e0d9811f0b1207ac983803318ea160c1f18a01017a3a740698d0f1c8e0abc4e143e383d6329423086bf18fe24d42388593082e323c3a082dd1c56201c409888109ed0b763548c8a840b15dc6258205023e0d9415b8e8a840b2a1408f803318ea08141f1894b0a2e323c08f8589006631fc7fb82dd0c0631a216ed1e90b42322c16e8c8d1d9630e21f1c03318ea0814500858308a60f8c279841b0e821ec437d8363162113ce03c8c052652174c2ec86bc87c700cc63a8205140211e420b80bd0b0613cc1f1841a89e711e420b85930e821ec45a084f31685106e0e28b4487c716242c191e91c9a19dc2198809101a436c4138947210630e2102c58903e634d49eb820507c6106c6c88bf1167d106e3a085950b06105c20d8a711bea3f3a20dcb4116861f6459c43e38b1208140f993d71a6a0f8c6c88d931b1e35e442293d487c707cc2c493d71a6a323c1f191e9000a1a841b88c69210a205440c88270f6a2b5c61c8b4108362d0a301cc75140202f40378e9d1a1e391a2bbc1b103662ca20c6c33d0319156605e87b88a9b37fc26444d3825e0494772411f9896252c625811f09a513be74e84ed856e034a269ca851912134c646803318ea0d944518bcf056a280464581b314ea02f440288410f261234647870b12da062c08744d3900a20e441a90db23d23854002894706e2469c8e18b1e87ab127c60585fd122d00ce625803309de291c645438194260c6a019c03309de0d9474542dd87aa2c7c4578b42806700cc74d84ee8067258c647842700961534019855905ba47ec3a084ed15922a8c562886d0702189426982af170513b6213804b0a9a00cc2ac82dd1ee20abc2768b830662342a16ec1eb05ba296c4888aa285bb0b7448881672516342a16ecb1f05ba22fc5a14559958e365c68485590c4e0abc5da454d8aee00cc547854c8aef13bc01981eb0a9b323c54285179602059c9458c8c80671bec01944ef884e012c644445f83e64f42019c2b514020d8c01943d5958e07ac52d4033884e012c6698cd9152a161c1ea8b1103d647ec8678cc719ae1c2c438834900650f561c1816727a64a2c22f8cd7118e334216ed3f7163d07765c68835117213c427790b282e315343a2877502e20f5441241c18afa4852025cc4b12b2250c02581c103c624da0e0cc751896012c8f481c1191a218c41a90db12ae30e20e0c6fb000a258c9948d57285e0e7c33f411f856e145a025cc751896250c0e088d70eb205d40f1804b140203b46ce89b9136e367c24c836510c630544208793023e0e1c8c88cbd27ea07746c280d90c0614141b1832119b2018c4a2938d1775047e6cf8d9d0afa34344b7803281db03b46468c8b0afa0e1c4248013197a3ebc63440ed8afa03b443b8c3881db342c16e8d9a8097078c0ba857d00961cfc6ce8d0d1b3e149c07685a51072209c55f82bb177503b66ce8471090203b46c9404b8096)) (q (ReplayFast.packedGroup 6 0x14744ec4639802618e23fcc495091e3522199c333208d1fc698c8c3e873b209c401839c85b31c3c16c4155987a33cc3128cfe811305e40aa808903511f9e37c88828e5306747b7461780de3f8a27ec9b10c2d0b461e7847f0b2614bc0b380e11d3e0b44966872909f91f5e03784971cd1017e02f90cc8703189423e8380831f148c0a3818e8f8f286455f89da8f77021c50e477b810e28a21bac99f154d06161ba8c6280c301840c246178c2e25cc680461793c6185a392c4970c4a01bc3bd91bc8c2f25f458e40f38302369407981d68bb3123451545bf8b7e0d2a123c43f0bb101764f2861700ba23d412387248f6711d452643f78bee0fda3c8c479091e35823b9c1111c251db64478d871b1a11cc6ca41bb91aa06ea2a8c8910aa11a16043899282f705ec70742cf802a27c2052c2ab014a4bca033c2cf0d16034a032c60f11ea019c0324247a46a20041234681801634422ddc6810b761a12183c3071415053e0a789c8853f02a414f93a68ec71d8c5d491d48ecb0a949d3475f810e27e23adc08714611d6601f8e5e819b0a0c066407580aa01d239ec7c70e063e5229ac5350a7e43ea39dc55f222d13960438c5c80cb019427243df89960f7c26647258e7214fc04c403b824600ec7024275892e09d22a4c91f0a9226fa031c06311790cf619d8337067a2b02374c6e90e491b46141827a8d9f167c73946afa542077a34dc183063d19be28b850312a101d60158074800f1f340034661820203d2320c65f051e1dca1dbc66f109d0b5616a80390ff20eda2f3cf950e06488a2ecc1270552034a010c48f004111d623a8a448b0717ec1538bbc86730a64967432d86124a22192c325065a0ce2166c2830599081629c82048aa3224c6bd84891b1113162628c948a9f270455c807114c5151e2a38a5900e2293a2a4c9fb00e627522a3c06d0a91144e059911a89df34840718b2489c714f40ba925a89bf0a0c16444c58d52320225acd51075e356a230cff7190d116e26a884888b32a8467f8ff114310de61bc89db00e628a21bcc06f00da2e5213ec58308ee09f21bacc5f0d5231621b5c41d12f50da661486a918450d860438c5a86bf12942898e2c868f125c3684345810e317a195c0b725850c460438c1e85b30cac9704273810e29f2073c7231111021e043836081371c0c3a781aa810f021c38183470355021e3ac82d905621d640738087073207ec22d82d906d2026c357883b10c21184188827306e20de41be837523e231146298c4f0e8e2eb4350855284e7118404d852706c2116c16c857d0d5e20dc85c821d0e06039c043839903f60c440d5851b106a436c1b481b110821e4c0e3816511e60d7c6228c4f13ee124c139431185660b6616c809b06be1abc41c882708c22d544768c4e85b30e6422c831106c21bd422d817905061a541a287210e8e369416c8762868b0da404d857d01ce11841cc839506d60d145b38f8116a90dae0d886af106a11841af8923124e0dac629431181361abc41a90db06d2422c188436b86fa2e645c085470e7a179c81d42d38fae0b4a1b4c35f06d109ce3fd827322dd0da60738af6865f14dc3dd91e685b31c0435541c9811a451a073c45b0392026c230857d1f020b641b48345065e0dac00989f7124a2d540738c2e86d70da41cd836a88673ebc622436b88c20da41a286af1072209c41b880b106a46042be8f810a4e1c2c3af92c506d6154439d8b55178a0acc62793f10932311c05e84330d8a1cb21b4c4610d5e20e4413852726f10b66230857d1f020da2144c15105b24a420e4c09b0eb60d7c8a48c2f0d5e20e441384610a4e3ef204dc641010f0a240d5834706be11841cc88a9010e3fc453d4087902a22a426f837d08c21c2c3ab81b105120e640e4854f167606ac04d835f096a0d8427184ef189219840d881c3072a29ec623853d02f202f424880871faa03642628c45078a1762330c8a90392137c2308b3b174913be2c085210b121a7443d8c49093a10742778447016e031406583ad10fe05045aa821d0f2e0c0499c82d9200218746e744e391520d7c3f88c2e898b024485341c986be313c25a835f1152137c1be846103860e6426284e90e764b1444387b3206e0722262c4a90989137e40a8661051206ac2c084610a4222a40d881c30b120e643f8875b0e8e1314238835f096a1d5433b869b0d1a1ea43f391a90eca1a841b886cf1166216c42e886510be436c3d290b90f22209c0e493670172137c27180df01b613ec0b583a3037e1cb4087862500ee1e04491876c8cc322fc40c88730cc1206640c88bf8b1222fc1af84b51f76313a45fc8a903860a24230839906be351469d9245148e14842628d2918fa11c425480bd075e4aac69948b3868a493a457c47d0da3189436848a986be22a49028af691530d7c14481ab068e29ea439c5891f7612d21a3c581068e118204dc09b08c10d1e0a3834722d613ec7d0477f8e062bca368c6a90da2216c408918110e50a26381836080070a2400143a98752301a25cc0c309710cde1cc83368227044c9a842ed8e321dfa11ac2ed046904fe23c813e806b10b401a46b38b0222a21e0c5370781108e25284228d5f218c23046ab8d5e1aac35980790bbd08fe712823e91470f94729439d892e0e72187c511061d0dde1bb8c94846b094411a47f18fe21182168c47f05a1) (ReplayFast.packedGroup 6 0xa6408480bd0de21564753825d0d79042667a925f172d03ce0aa85b281130ca42d98015004e021c3f9814a809700542d9852701e6009c19480871432218c41c882706ca2f1c159925f13b500562d98527028a050c2a080f3004e06cc19481750afa021c1448089229227e4431883710821e9485c879306ca2f1c00a8c57017a123c8f6814124ca1ddc035810901b224b40879098802b15f421384b110aa012c0cd80150eee0f44750419b90aa1a5451b84b110aa448c46041438d021c0c1948361010e0ca40a188a118a9050e04383290286315a0b8c087065203cc4fc41558652021c0a5cc63198230c20a1c329010e200401381430296107424f869318164cec460414b865203cc043857d004e169c4fc8365178e20e44018c5518b247fc1598b5682870ca404386fb18c1043e1b888e318c503ce0138329057228e206ec36312a5009e04383290b260ca40438c5f004e050438180cfa2de06aa013c14502ea033c80585b30652021c0798087065216cc29380dd028a05d4067900b004e218c41c88270f8e0d9441d886110821e4c41b90b9217e01ac38181ab07ca126429387370e5a1c3c5be83f10f3e043a013c14502ea033c80585b30652021c01380f38c4e2d5a013c087028a0ca42d98727019e037414480890eee1e5c01388631076218441c88270a4e0864396870b18c5009e2388499090203cc0cd8a2d004e03c485640f38932176206ec14517ea033e2d98527065205142be8087019e05040ac81ab01ba210c94940dd81ba0ca41588a3881bb051404383290b661c9c43281e12415033e2d9852703660ca40a2859f0afa16842c8808701e6055442185a5106a20dc41c87a52172209c0ea87970e061d1c0d584cf019e28c44cb899b1aa226741b280b9178e08741808c010e6e050c1d684b5076a163c45680b7018a032c0a58c3d11a61cd438781b70e5a14942e585750c42076c6b1841501ba201c3a1817082970e3439082891cfd033e2d981450e0606ac26780f30e8e0754124857d0a4e021c19481551086169441c8827106e42e4405883505ce06cc0c3859f0b4216441e98c010e6e052c2de8365178e087418088d30e6a007400781b704361fb420a85750b1e133406781bf1dc9086e1d180870e861d142ed861f0c4a188c4c085c310561edc21380bd10fa086c26680cf1d45176e1d1872f0e5a1c3c386895f19e60d2c1da88468b7b15f4043877b0b7a28621e9d14901e507562be85b30a4e021c19481551086169441d88611072200c41380f310ca075410c872d0e5e1c3c4108a1917c62df210cc3d31d5107562be8527010e210c2d288391006209c5188d5117c62e7a0aac5b3065221fc0a240f38652021c62f8145065216cc393887f0afa149c04388430b4a20e441380f31b7e1cb42d1815510ee354a079c5a1065216cc293814510fe021c421857d0b4a20e441388031112092441b90b90f4a0b9c0d9818706061e5c4fc8365178e08743818701035602e439b83ad03aa133407989a51f5e26120eacfc5208a17b42ed821881e70a240ba93f10d3a15cc2c788ad0ade493422380c501961c8c11d80e70996009c07981d507ba01fc0344889810e2194396870b1466354c5f18ba290ff1c9c04381e1265619547c48865a06644846a8479f8da6196c363472986c6331442e8c9e8d03021c19485928b670ca40438c610652021c37d859386c6307a1f9c9dd0b650ca60a281e3125d09ce71b8ed104ba3ba20a2c14504e6021c1f94273828a1e7a0c6c5d71e5d0516139868106521ca40a28363100a20e42c9818d055e21920c6c8051072467c0a2818d104e0d8c5ec8b9090cb20140a2836d1072467c413836317b22ffa2c9d19f104e2f6451243298b260ca415b876d886223ea194c593065210c415788fa88630d9460e432986521a0439485930afa201441c919f0eda30ac2188b508e531be4432432b865600ca194c2730b2627ca139c87f11121ca404382730a520ca440242738e5209ca444c59306221ca670a872890ff452439443299072467c194479f8b260c42194c32918611ca62c987290ec3021c3cf47298d02164c3b08515100a20e48cf85290e520d8c1948c2e8edb313c1b18c288ec3079c54747299836241460e4681916e164e2c9809b04e5164e34082b70b251a0644486808d6741e45b986f0865742e43d28a6b06561aca378c48f19551a064848a7a8b27385437845518a6e1ca20c2c6c3030906ee05381ba867b092419e451f8a3e3fea1dcc85507710f561ea917c86eb1d841ba42758aa21db208bc10104e9029608b80a4839315040e4457f8afe1a02001c5eb000500ee130803a87831c0c47041718b2605c20d3d15d034d0ee61e083b887ab21541ea445788ae2b7a36ac28f0da921ee0c388a2850f0a1c7ca46c7885a1b1a439c2e711991bc6439887b10fe1bec378888e90ff079c5478c3d1932241462746f1992e281437888051072467c573814710fd223e5e98365189d21ee5448873911221cc4478a8d137e1c2c53d836514d20abc43d488f8df62a2a439c873056a29a2444c70310c921fe381803290f7070441c88270a4e297c313872c90e70d9453d48658e9e00ca044c5410111217e2be936709f6168a3cac41d0f2921769579238832b14bc1a48194909f021c59b48498906355240cc087166920560fc8f769003))) (q (q (ReplayFast.packedGroup 6 0x123c05e81a527da31240a084ed188e3b9425283c302d23112087c70b07aa312424180e10e621cb471482bd16a9037600a8af7009600541b282b715c1026e019851d0afa169c41a90db028a00544048143021e026c06e87f1029503769e180dc828700cc0a291e91936043e28e857d0b4e20d408780f7971a3142025c04b006614742be85a7106e42e407b91e9000a0dc403c9203032200cc28e857d0b4e20dc85c814300f300141b891e90066051400a80791012052c9c38363194d050e901814e81ef00cc0a2804b0a3a15f42d38837217200542ee920302e22bca03cc01527ca2c5a025c03322de03dc6278033010a01e40d880f70296012c0a2814318a5052e8f4800506e2052a0a1c1410a3a15f42d388351022436c3ab84d102923144624817902862d548118432828712640a0851d0afa169c41d886110821e4c41c8803104e0fc40a186a1188a0d0485f8389188d03de03c857d006614742d3883521b648dc98c80f7187a47a464c4143892a2f8a07bc07900960214019851d0afa169c41a90db263220dc3d28365246e05040d880b910821e4c0a2819b01ee47a40028963187e0dc461a936710be05946198389217d03de0a080330a3a15f404285a71076218442087931072200c41388372172051464d8c4102f203dc63e814316ce408c4078c7083372f5c8f48bc282870fe43788bf918e103de5eb8c9b01ee0abc5b340f7884e252424c851d07e2189c2ab865b0e6e2f8c39685e90e1a1c24415407980f20054582819b013615f400a81a701ee050c8f48af512de0abc56741a7833600cc28e80150afa258c0d340f7810a06cc019851d0afa169c41a91810202133c00a85a10b221d0407b8afd0fda4b4c57f80bd082a1a846ff80d90f71069e58485a7106a46043a080f725a62bfc35083411f5e2bea04dc145021d012e04280330a3a15f42d3804b036203cc08491e9000a0dc49c38a788097026c025419b802a2b841b28af6832306c49c38c1a831b01740d44175961a2c2c42e8b1882ab005c40e4145806645ec042803302aa05d48fc8371063606c428e816724a60514111417582aa1bec0b8cc1d246e30b20aac0150df62bca0a5d387185d05263ba8c52828b051c3d687af0f4a467c3014109951a48dc53d40f39072467c41b87a5106a436c0d8814702ce4ae44758a6a81bb4e1c6894089841e082428d4085810a022416089f681130214019808901ba00141b891e9058206cc9c389f481bb021404482c102950226042801505822722042c089006603cc04280dd021205140d88149000a0dc49c38c9d15de33c20a4d1e90111051600a8b2b139a2c34596814d05b2333c58d84930289042600a91e9000a0dc40848b0d14ae052459640dd811202143a380f3006600548fc8eb906e203744538be522c205544e68d69142d05560f689611736068a06ec03302be0374084c1b102a902160798089006615f40848079036241fc41a90db010a47a40028371270e4d9c6788a17187a059427d81ed23c6168c67440858a86229c8b7814113ee02140f682b5125208ac0d3410981e602240198109036247a4002837102ab469c9c38a9e821300cc079801520fe20e48cf808914ae051c37d8b2d032247a458d40f3811200cc079810920fe20d41b190db263250d2084c0f3011204240198015029e055416c8b0682ab47a457a414f802a2bca084c08901e600548fc814f056a0d8c1b28ae281e7022401980f3021241fc41a90db263247a461e4109802a273c15a836515d903fe09181a281e7022401986fb01e603fc83f883521b64c648f4800506e24d9c0b289f503da0ad48f182bb06ca3ca411840ff8df6022400a89c923d2005415a82bb1e522c1c1b28ae5169a189c19940f381e600cc83f883521b64c64044800506e2469c1df40f38df602240198015021227444de814701fe03ca084d1e9006600540848147100a20e48cf81552232064415d8adc82ab00cc0a38015164203fc15d8ad2821347a400a857d14ba29541b28a5112de0abc52740898212314c0848c4f011204240aa8c5102e205d4019851d1a0e27dc3e48c2e82eb15f42194171806604243a78a7a82ab042403c41458f922c9a084c109028a052e91b8a08828b0ad491b8672828700545844109821200544e4410f802a2c1a084c2b5002a0d9457040f386ca271415789c6811300cc37d808901e604240878a27196a07b42eb8f70821f00cc28e8d07021e07b48bd8a0c821f34147b885d71939042604486fb006600548bd8b0c81e7022437d803302be037483f8839233e29ec0a386b70bae307206ec01514ae2c340a3818c81131bec04492370a29022600a836315e501e600a8af680970054529402782ea07844184015810e0ca46218329010e012c06e804b002a16cc29380270652021c1b28bc70b1a01e47dd857d010e1ca203cc01502860ca42d9804b0b3e051401383b902e21bfc2c68863106e202c3d284d50a8206cc0ba857d010e40b403c80bd23da24b41b1814106be13ac4128cba80f3021c1b18cb880971c0c00ac5b30a4e0ca42be8087002a083c104898f10c60d8c41b89532172146a00ac6810b66149c0a183e5004e0ca40a28187010e0b9c00a804b10c620e442088270f260d945e38695011203cc7dd87010566157437a82170d5601e48d4870723aa1cc439686750536) (ReplayFast.packedGroup 6 0x32147fb816518de066c63d4169995a2a2a0a7ca070137045c00480f703d632b48f482b7055e0e7c0b4814f013605ac81e8349159d05ae0f5891302960d2404c87eb214a4fa476880bd15f9026e07b811723d2002465681eb056e0abc0b4814f02d62fc40d8816d0322026a0b6c223122505ae07b811723d2002465681eb056e0abc0b4814f0b12026c297806d02960d2451f84610131053e5298a8d029e0e0c53d41698b4207744e441658d3a1274881832a829f1c2c2c4816514f64a2c544814f14fd05968528ff7200e21bc0d38ab4829701b4607409b96ce2fc45aa40098012026c0e140b995660d8c54b409b81360adc64882af0172045c004809b14060adc0c080f703c6167c7558e1d16c201b43138e61208e026489e84072059036e92686ec8173002404d821701ed026e1948008810b14dca078e5e80130024649811723d2326c0428b06801303dc0fb81170136052c15b8a0301ee07dc581870b0b2a061c1818399036224fc49d8c4d19222e34710928b0e8221bc98788690f46216c44384f109ea05ac0b680d901b6320478782e70e0600cc2c080b9105200243b884150fc2059463b8dff09221a841f8834b26f105966408427215a0e940b88c6a8297045c8f480f703ee325404dc117056e01e438191e90036052c0b4809b15e60d8c57b409b8e16218c41a881121b61c0c2938179036248dc04d8925189e05942688b551892070462280911c5a42fc7838141043629d462341c18afa3eba0b4c863106a0e244e4414b80f21c0c28a41178296070408b80f703d62bd208bc1c1022e0ca461d4117822e05a20e0c1750296045c07b81c103d62c1c07b81eb0b120adc0ea89c9160a07ac584833526fe2bec7fb86bf1d6a2bfa0eac0f703d6294a0e0c11701ee07dc0e081c38652324a0e0c1c10386075415b8c9119aa08520eac0f7022e0ca40fb41c381ee045c0fb83291405070607b811703ee0ca4543419b80de125c655414f89e20e320a5c14f022e05d415b8c3d055e29e44fa8c3f18822fc40a58b7a829f045c0a78a0715161ea41938032829f070c08b8175072e066c19a903d06fe053a0cdca8d122229ea0b4c1f701ed045e08b816901ee078c16d41718cba1a8c24b86cc82d3045c6568c3b02ea045c6568c951222313208bc0f703c632b408b817500f20adc0b88af4822f32b40ba82b703aa05a408b417581ee0e7c002417182e22d1c1208b4882e315f40cd849902ea2d2c4f4817082eb070441c88270e0615f42938e0d02e9066e4e889cb13a621dc4e64165867e05920b4c57d038220d486d8169187e310443c8c2e82d341f498c8c52822f325c1998c3c821305a451040f781ee0e848b282df01ee1be403c40f7925e042407b82b70636045c2c49307055e026432a86570335045e08b80f716050c6e08b80f705b732b4581424199822caa08bc329022d086e24d836a822f03dc15b8b05022e042407b8b0701ee1c2c03c82db02ca0cfc3bf411781ee0adc58280f7160e03dc15b8b0905b60abc3138f291f11042607b82b7139204246568589260e0b6c1d082af0caa26fc1c3847b043630f41f990468213280c07b8329139103de07b83a10df245941af40f7821203dc1208c93195a16249838a8b055e21ec63740f78212045c15b8241193603dc91b88350382350a120ca070213045c15b810904820c6c6488c4f195a2fc4544431b856e3262120c1090482045c18d8c95189a2fc49458a8709e20d845b091f118d60e363128ffc86c3313494584f10c4e3ff218dc2b70b124c1c16d82af063507765048a0313ee32b45f889be82130adc08b8241071a0e8c0849237189d042629381dd117220e48cf836100f215f408487030a6e30749a48873012210ca1d1c079022e0abc439870318590e3608b8a090a4e0e2441a8cb687132e344fb436182ce33ac16d4333a6ee3262120c11703860e5c1d041d593ea280c50393771411045e8f482db055e090408b858903a9045e15782db056e045a0eace4d054e075208bd1e906c20cca010c021022d0d8600286f906bf01e416f433384823ca47c483319ee2094c7a84117822e361c2458d8c8637189c90542d99fce395412b8f988513144c140424b92423b1c797407d80fe01f2118cebd1391088e0a58c4e84370d241988a1a84331c5c29f8636842f078c54341e18496393a0edcfc7208e095c73541d59ea23d240e3c24b1ee1069e5568d7d155d06962b5924d0c261b3a0cdc5471cd506460b38ceb213e071a0b8cd4719e2350c5128d3f093200542be8b6f165905a61b18a1082cb149c313923d1171053e9e28c5282971c2c395414980f2280a0a2c4871405050e1ec83dd098d035e49c80d68037006c44c40d7a0ca035c5bc8ce10c52332a087c52902ce1e84a00406980d21ec206ec52902ce2cbca004089888e09fc2244085a46e314203cc0850066051406e808901ba0214019851d0afa169c41b90b923d2001403c837124060642044c51d0afa169c41b90b9106a02249018c2d01372e3460e40898a3a15f42d3883501ee33941b18d46810b0374042808900960adc0d880330a3a15f42d3883521b6026c0a593190f31026e2be86730291022604291e918a6012c04291e906ca0adc5eb40858afa00cc28e80850b4e20dc85c80890096026c42087931072209c41a810101ba06c45c6810f188e)) (q (ReplayFast.packedGroup 6 0x70e38a87190721070634a8078831b021c0c641b58ae601e20c6c18d125506be36f80fe831b246c1068209041e063417982e91f61069e2af93fc833700243b64191801221620c6c00900f23edc142900482ff051435c4175873e01920b6c543226623c208bc43f0a95042668d8d15075e345a07fc2ad042201e206bcaf718a60df4621407980f21be406b80ff1d16021c6718bc680f3021c5e380790aa903fe0438bc7028a155206bc0150aa9034e0698fc9051a3e8a069c28505264072060c087125502d6894808702e901760438d5880b312042468c72804f26844c586a91331009601387230b9e05e4381805900121f24012805d1e3a0c7c11d82c680bb1f240049023058d009601380590f92051400484d50a6e05e481685670ac616742cc859f108a174c2e680250e0616341dc827b01f6246406980b500ba13ac0d491e707fe0e7c70f81091b9a04146dd405d8e46174c2e885cf02f2054c78e823c80b3016401383d90b9e17442e685d30c66072426a853702f240b4422859d0b3e0e5407d84551b9a27844f6405980b2135429b8179004e40b42ce859f0e46173c381805d1e3a22aa02ec4d50a6e05e4816914d1bb6028415481bf1b85016626a853702f2009c0b6902c804f14dc2e780250e061634013805900ba030406b8f1d05c62eac0aa8da903f6003c16540d7804a05e426a85370e46167c28c83e1004e016404b80c10e06173c78e81a881830164013805d02f21c8c06082c305961a5426a8537108a05b419140c180ba016401382c300ba016401382cb0b1a3eec1ca920502e1017602c80270e46173c01281790a6e1c0c06b839f01824d2402e8dea81af051465687030b1a016404280270a6e13540bc8723004a0c8430c860f1c0a27ac5b040c1873e3c746f540598e46173c0bc87030476039c18f8059073e3c748f3405982f2030438185cf0e4608ec18f80591e3a0cba060c70300b2022e043801514da32fa02cc72302f208ec18f85cf0e06434402c82671e3a4c8a02cc5c50a6e13540bc8845004e0164159808b0e4643443098599277608ec18f80e70ba617442e785cd0e06163413780c11e3a0b8c271801d072a0a043a387628183131c2a890e2811714dc34e84c70b710166391817904760c7c013853709aa21142e7870300b235bc1714059804e0b2431a872302f208ec18f8703250a092429b80250b1a01642758bab26a6022c2b2917c811714dc26a85190c26163429b84eb05920f04371843d0422490c87f4059804e0b2411d83c10c6a09bc3918179063e1c0c9428249033a3dc47a48f511ec23bd41798058804f1c8c2e781790a6e1c0c013823b01ae022a013c1790a6e135442287230b9e1c0c2c68085004e00248f48cad03da0514160934923ce048c06080d79e3a0c7a060c6bf0c32241c5c284c51921009e29b8027018200942c68bab09d61c8c0bc80d726a6045a06bc7550c8a063439d40c1824a03fa013c7030b1a05e42e985d1004a14dc26a815301ae030401340d78e461d7430991a88183030406b81178d3a0b1206bc0c10df2163476086550a6e13540bc88450e06130c13a80d6818316340a98703010a0ae40bf92470182382c14882851b8609fc70c40c182a605fc2c6875105721a4c92386dd0e06021442c8931018204a408b924682ff17442e9817f004a05e429b87030b1a1354013c7550c7a15940138619072a1fba061c0c3084223020c6c12d025e36820bec08716ad05d61b18b8882e30054272402582f2163401240c1810e0db45b68cb9018238dc753825b1dd105b62b2858d0ea905a611d8ec2828b01e4381814502930db42184145865200248f48ae119ce2f5a09ac29105163e8a08bcf61035a0a2c142868f1d3a2c547a440f780120d8c1b68bc4804b14dc01240b981761ed204dc29720d1019681a8e8880c33d247c582951d3901763cd831e804b055c8154009856a0022010c0210289006e9e28aa8801f04d45234009801203dc00785990a76006c38c86fb05da1ce437782b700c9006e00486fb0012003c07b81eb056e0e7c002801b055e162429d8cad01361be40af8d5700661bbc37b824b00ba036c38b82190e720264888860d022e01843aa829d054e0aa405c93c5047e398c7df9057201a009476c40618ade191423781af00c1045e05c93c5029102e658c87a91539017645887a9119d003e04d800901ee045c37c871900660adc157839f0df605a40fb859f03020c8418e805d0efa13dc281853f21e6005c007883d212e25ac99c80d9017205b426680210a9239a20b6d299115a11c48dc40b98f161e3c85c883b20fe20bc05c416b8be21ff20b4c6fb0e32150c0bc874d06421bbc78e818c82cb15ac2b293bb2499045e00486fb01ee0e7c1578175001205940f186f902be355c125811711ba22520b2c0f7073e0abc0ba80090df21bdc03c89191f2e309a0a4c36920ad045e00a8cde81370adc07b809b0012045c37d86ef0a761c6439c82ed0b3201961cf817d055e01943be85c8822f03dc04d81eb0012045c1cb82af029e1be429d8cad0df605220a7c2311411052611f903d1aae057c1258307205d045e2c48cad03b21bec37c8d57180a057c12588968137002437c8148801303dc08b91e9001207ac04d814f02d20adc5838c9b02ca0e0c62841658b12314464b8b8d036a29c40e587890f5a) (ReplayFast.packedGroup 6 0x8c42d281e3000a05140f981eb03e211741f0825f006628f418c8ed9029e4f1454687a91611051600480050b4e1a7c333853b04620ed40f185ab0b06097c15d845d1dda3ba412880090d923b647688eb31dca0c242a68d7f02ca051406c84511aca30ea2d5c0090142193c29d41459406051400a814e8a7706440f1853b0011169e00485fb0322078c29d45a5996200240f185a08b4740a474b45a1a0523a720f1c009201e078c15d822483c709fc004900f024a078a2cec9330425165670b82851c1110de39189950c350c3e1c4830e837706ec21b45939be20a4c6ee45919f4e09ba2bfc3ed0c0e00c43c34573861216fc196455f9eb60a147a245599e8a0a4c7c140698a1a142426d80688aaf155c14682931f3d155e80a82851f851556770828b202901ee03d8d268aa30a146ee454f8a9e3aec14b90188a9f0a341458ee68a9307641dc80d2826b04d4004453f8cce17dc34f451b8b12146a292c2bd046214fc00780091fae24d48078525035d151e1468eea8a7f0af40f9800f0012403c1188525026b04d429dc9031d7d04d609a80088a4b16241f9800884f30cdc1cb913904f1146e1cb87548863173421844f79f160a4c7a444318baa13da109c43104251456007900e88f7171c23d432d84a60cb2289c18d048100e601c90c2814b011405240118022063227dc797031913e610786e700c10266159809889ef0ad427ac2410ea90b6e35890a324da172c1dd82db0dd113ce14080fe86f3021c1bc44f1a00e294a276c12901310f4683b83d086f30de42a744eb8aba340a274d00f03b10d0e25485b90a064b5427c84690ade0cdc1c64217842e0d0a235c46d08d6140c9cd433d84da0464165421785ce0cf410b44e384920b2a02fc05b00bd13460ce81fe8637167c18d4215842a3d82262c4c5145e124464844c5891e123451844b5896a35842428a2e896b12642408a2c8433021c10c431182a61ec2109c0090621081687682050c9900be0178212894b021c654436f810e0dba24fc5e30c0a0954316449b810e3472075c2ad01d61ec2194c3290d4d121e2f4912488571b4c21585aa88f7173420f827a861f0e942234283a2da1cda111c283044501e618780788013002403c447585064c0a237c283240d019e141806683770a0c0dd446192c601e222fc2832275117614185e687830a0c1e040ed81da01e222bc45d00f111569f8807888670a0c55b441585064f1a203c283121d007e141801e87ef0a0c2bf43f385062472050c28301410fc614192e287c30a0c55d43d385061f721e8c283274d0efe14188d487730a0c5b441138506044a1dac28326250a8e14182a287630a0c5de402d850600b21d2c28324450e8e1418fee84530a0c1144397850619c21c6c4e900f10e261418e8487070a0c793437f850621621bec2831dfd09ae141826a86d70a0c5a7436185062daa113c283044d0d7e1418ca086970a0c964433f850644b219dc28321e10cde14190ea86670a0c42b42e185060b82197c283218d0396072807886571a3403c42ab855601e2153c2a700f108be141822e854b0a9403c42a9855201e2065c0cb00f10a6614c807885370a6c03c43298506423a062c0c500f1087610e807884570a0c11542c385060b0a162c28305890b1e14182c684f30a0c13c43278d1201e215cc2b900f10ace159807886471a5c03c40d585060352190c69100f10ac61588078863b1a7403c431b830240b206dc0db00f10326064807884a30d14004888e846308c400485ff04520b9c58a8ad50e061bec51e8ca100f20c4c128828b037e3c8a128c00900f20e6474e8ebf1d0e3b44764839f051a062c1ab8ed91dd60c1441f87d30fbe0d2c139825122623aca189ce5b051638da0b2ce371dba3acc1018ee8800f443400340138026059206dc01301b5069600981a4861f004c5d3430d8026504a183c01307ed019e009806685ef004c34d42ed80261aba16dc01310e10b6600986308593004c48b42c1802623e215bc0130e250ad60099248855f004c80442ad80264a8214ec013061d08e600982388307004c0c14295802619aa13dc0130fb509d600986428483004c926423f8026456a11ec01323a907b6009885283b7004c84c411b80261a2a072c0132111018600985de809707cc8b2800900f20d941608061023634c4072803300960b0408d8a89028e0c4c15d8c6d192e2d8c315845f09e631e208dc31305820aec07281f322ca24d422f812d1c8e0f0c9058f7f07da046a030c1f300c1046e5ac862718dd0186255893480970aec0308cad16c20b0408d804a83370bc432c82f682371c0c07bc0f703350186004806103da068c124811b0582076a08dc5ff023505d614b8ede80c3048c12481ed001201e40ba8061286208c60048b6a82eb160c0f683a10246002442c817483af075c1cb41db8492078422b81db0462096412d8e60846348447db4223a1ce03fa10dc087166108661d88d4f1ac211f46b6421786760cdc5d042159eee208c7b44211854a097c58a41e185b21a6412881e083c700240ee807882eb00240ba807883b3076475382971f91076614981d883bb3d241428f6083b30a4477541d580120c320e5c00916d101ee03d81cb03aa11e42418d8c83ab1ecc03dc07b03aa12042428a4283ab01ec52084991b11072e6ca8475091e362a0e4c0291f05)))) (q (q (q (ReplayFast.packedGroup 6 0x74a0e1c26f0416022a07ac1ff02a2022a06bc1390046136c213831d01fe032406280170276028c2cf847b026e002437780d709a207fc0cf82c1059618e41378619047d035e09d86ef0272008c26d859f08f6005c18e80ff018a0324004817b27ea500c0e1839107aa0b2c31c840f047608fa051c00903f603d41ca8de701ae3d5c7a18f751de2197c051827680070e4c27e8f571e863dd47b288a505de000a0c1cbc902b9030638180c102f200440c140c18596082c18f872301820aba105c20b04760aba0e9d093173a182c18f4095844a3c8c124826904be099c7978f371e3e38fc302805504520a9c1528f391d0e190477780951e62074c78c409586a60c2404a422984be3c7c1338e3f04d23cdc1128f23051a0a2c79c8e870dae17ec1da84270886080c7994225876e0a64743829719623ce203bc37f129d00c61708009006243e420940318012094c0188273052e097473640318012089411b82971cda41848368ff300620fb402a8229045a01dc17d8f390f0208d481c42e180120924134825f00ea094c1128237052e39b4830906d1fe600c41f6805506be15fc03b8f39017e1e0411a83fd20720c0c17042379dba3bac7748e371d6617a41f6803100aa18143c14225801208dc14b8edd1dd238dc7598055044a3a74196839f1db108de736818b06be3ce203ac0090042109c1bf83131d7e40448028fd9093e181c02a80750fea15fc8868335046d05961458164893f406c1458ee88343021c29289f8812700f40d0809288ef1b6c532442d8a0e43f47ca842d17f911d6640847718ed0a167e28285202d114604388b4889f049427b429d853a104e80e82971d7d0a761458546849f14dc209829c845f08bc399844f049e392a227c25b0b1511360438184835b04bc0d6425d84ba41b2224c1fb1ec110ee79c8f3b0d8a3cda014c029054d10b6282934c881f0bdc01e826e880b162427a437b8aaa0a5c44d42958be20a52030c6f30dfe01820abc1570a6e01f2147ce57051e38ca03ac5e500e90c2e73e8e7b1d020c2c73c437394fa0dec1b9422f8e66096411743d180020f421bbc37718b90ff601883ed00aa1f0c11b4311802a31720abc1570621086e40c848d04350f8604384b486030c046b98c2880eb0fb430280750c5d0dae0ff81ac86d30fb483240b18f6202c459e40258dfe1bcc012806080271bec0c68543246a1bdc0bc801308a90d5e8529259093a440c99d431986e2154c1ae423d8cc608f2072c6f501c900fe01f8812860f2c946908b89143a345433e8d1885c7011423a42cd9ae60c0410942ab8dca144c0128704854701cc4df41059dea041474e42918f220172143cfc505223b92135d055051a4032129d049052e3b42125c7f90a1d08be129825d1c9108963e5882d0f8a1fdc1f686070cf6127a03ac3ed109621343fb87850c0e02fc03a41f78152035209ac00903ee141438d871f082e008408b837f026a082408d42119e120a3477c41f78012162472691cb00420dfc1cf8935087e078e0f18e9c83e713c44df41e3a05200220dec2bb201d050e093900e814b050c30d402984d20b12000c1bd0b06078c15385fb045e0114112888b0422029401482bb057a0a8c27f8021022e109c11282491ef6135401a90fb0ad2142423481f30d7e38540fb8de91baa368c6f18dc51bde062c278800083e71364284850b03e5029615385fb006a15a4284843f024e029436f8e771e5500a611781bd0bf6084444582a7041215b4285850d06660c7c135824b005210141c7835d1bc909ae26c85090a161b5c30d82b4849706f4153812509bd08be0de82a7196209aa0f1c1e3037907ce30d806683c70d7c15341bd8ab615ac3aa4035837a00d40f981e30a1213fc20880350c020ec20f9c4d5006a3e5421d856b23ed078e26a8f950ad214242ad84ff050e0a9422641bd89aa00d428484ff050e00d444583fc813b142427f84b31f7100d60f982ff0a1213fc01a840f1116027401a84ff0a12102c20785ff03c609a437081bd059a04bc6d9829705c637c20dec4ff0a1200d4205840f0dc209a404e81e3058e00840978df1052e36ca04ec55b0ad60a9c3aa40358b0617fc1d8824b03e6087401f82fb03c6082475b800905ce0f9401a8db91b5e36f41ab8087037a345c117809d02521eea04ec4d50012021c68d84db0ece2aac04087b1013a237a01ac035037e375a01ac2ab0bd210b436a803485c7256c153828b1c2d0aae6de81bf1bb1092e14c8e1683e7135426d86a503e508be6d981bf1ba907ce26c84db05c6092c10941e383e6078c25884b30ad214242ad84ff045e113c1558583081d0aae1348231059909ae70b828b1b8108be0f9822f04d20daa117c50909fe3e7420741f38ad2156c15282a7089d078e2b485090ab613fc22384490816102413582aa8323021c549402989aa403c213819100520f2c2fd8de91116160c1088def1b46080c6f0419183c615440c841e38b2600a614f80291be1064613f8e16828b0a2c7904021804206440f1800906ca051415d8231129d051650f8008804314ec01082bd0461008629d82090b4e16940f1800901421a7c1da82310cce051437c830708ba00cc2c182bb04d23b3c37d8b8f045e0e0c005800d02da07cc26680211d06119c7668ee305ea0da437541f383d630849e5867e828b16941cf853b0012) (ReplayFast.packedGroup 6 0x6e002813500620c2c0a3801b14a501fe0a381f280eb3ab47188ed304063b52033c2090d7e2344419811a80c700141d081f1026a03dc2cc82090012072c08983bf201e161c1e8870304820574031843f022e009c01c4063800a0e8407b87030066429409a825103d607c400485770d7e10ec2cb80631cde3c340c581f280c709440a381f304221b147854031801202ec0a74025852e4182002c063004a0024018829d008a10541188005037900c603181cb03aa0d6c0048271000200941b08279043e088413382690bc200c2031c0250a92002201dd01705163b92012c021084e0024012823104be099c1348249000a0e949d8816500e90096004802106fe004a002c0090b1e0fcc00240238dea090408d91f6800b004c11882bd04ce0aec12f826900460e7c00280250df60024145828d00760d4c6268c5113ee313c293849908560b5c31286a10682311201dc42700c50016011839f000a004c11882690df60af4004825f0576099c213802505160a3401d80639cc6414c7f590551db2110c101904e80770d4c6268c5118a631244fb8c4f09061aa416b402585ce08c41248399200a406c7ec8e5b201a01542b982ff0325008e00983a104620d6c15d80010012163c01187471c9a0e2c0dd81e280470e840bf82de8027004c0ee80028027000c4a78003004a008c1ad858f002604941df88d30ea216541f84013824a000c00980230d26009437a806300760d6c2ca81ba80c70e1c0f3818100ce039c163403b8ea2008a009c0250df6004a01cc6bf0755004e01c80030076004c9e8403b8652253c0928087002a0d942774039806e137c001403780061a4c0694027883a0f9a012c21306da000a011c0d30005004e092894e800f021c4bc40038b1e0c743aa8749036a1184003800301fe032c06280c90012109c011801306ae00941a9849b002a02d2012c02300123e8c791901d05f217ac35687bd0f821fa43bc836f0b761a0c1a8865b1ffe407c107829520361b2c012847705da1122009c31d000e000c07f80c90012109c00980271f463c8c80e80370bd61ab43df87c1088a1de42dd86c307c2009421e84cb0d6a4042013c00900460d4c05a8009002a126a009c427063a000c003858f0eaa15942b581b508c203fc06580c5019200240078585214a0d1499d81a7002600e401381df08ee024c06b808700120612013c009055a174c04390c1004e035c0494039801207d47a480cf05f23c62009c00908c2109c18e8003000e008c2c78197002613f2011cf311f7e403401190548027000c27d858f032e14f418e90a501fe161499d8009001e11841a287550e9615942b581b5000e0324213801302f206a401d8f9b0e0e1c8c86082af2126024c051843b01ae05340c440078012163c230807f000e065c1ca4007863a118403f800f01fe0d5c85280030b0a4cec00483450192109c35f80ff0126035c03180391e7210ec452816b10a23c7c003824d0492388a031c0091f823f2424386c510a23f1c0b58f9909c6001a01cc2f90046418401c87b70f9a1f3c78580630ee63fcc0f0800681af3f2c83880231e75024e049901e819f3dfc7b08f8b007243bc24340b583f63d8478c8f4900463e2a049cfa31e46404480e86ad0bd2196c0ad407f88c200240b88394804b405c7e290691e6a008e1f186ac8007000c011831d01fe00940659205030501f60d5858107090096001800902e1000e012831d01fe008c06780090192000c065818300fa05841658009019207ec062815680fb0c7407f80cb0046060c01280cf00f20024064800303f603142c786fb0e021bd417e8cef016a01f403f85030472024c07e826f0c2a036a049c31d001203fc06481fb01260f7c11981fb071e0852049d299012502d6012831d01fe002405a4025863a03fc01180cf00f20024064800303f6032c012818319de0fa2012c31d0566033c00480ff0192000c0fd80230196163c06b8161224e084c37f819b0862009206bcc0b063a035c0d3917c81af1bec15987f3001207ec25883950ff6379c0438306819f000c0048685063a03fc01180cb030606340a08159019d02d606482ca811709542bf40038012003c18e8417068a008c07f80c905960e5404586bf01ae000c0fa8199033a14f405a87fb0426021c0c28914816b1d243a5856b063a105c00785990196031438086fb03da42943b5859080071fec18e80ff0046035c3a580cb000602d40c68161004a449a06bc31d01fe031406580c908ad022e18e835680470c7407f808b06ae008a060c3590d7618440d240a3894a021c5078451161e4c3c6624023814604e401184db0116166423d800902761d8405ac31d0012003c07f80c90196031406040a38012022c007831d082e0d1407f80c90d7e0e4441e84fd0145000e18e84170012109c00140a3889a415a045c4610115024e1ae838f04323dca045c139027604dc26d8023002e0c7407f80c5019200242c784270146167c23d80d701160acc04980f501f220f40bd839103fe067c39f815102a60c5c38e87050be208bc05a40f58b1e002418e80ff0192109c0628017027604e405180d70046136c2cf847b07aa022a049c1370272136c011801709a20554049817b0962500c16d8794811704dc09d802305961d5437280f527ea0e440e1826104da103c39182af0115070e16581c304ea)) (q (ReplayFast.packedGroup 6 0x1437d82130df2035c0af864700360a740ec8397044e0d7c8be816d013d006e1e9801b01a5001600286930d0e070437d8213031a1be406b82c1013f0d9c05c809e800b1bec0c6868705b21bdc15b86ef056a1a4c0e086f9035e3abc13f80d702be39dc36f80c505820a148c28b8f016a0d2c00292fb092a0c940d041af8df64ec20d4c0710c560f220d3c5410169066e4c18e4681c70944071819a821b043482c40d7810e0ae41b280d6834b1bec06d41a19312398208fc087023d015602a866c81d706e47f280ea82fb021c0be419f8a12136413a841080b3016423a413b810e04ea085d0a501690026004810b05ed067625f80b483170fb405a417b810602d20a9c3d70169054629c80b4829f3b1405a411b831605440a7849902a503a620b85f7239608f494740a782f6122c04381528133021c09040638686018a04ac2b30125018e04a806301fe12a400780fd0b1216e444f85030a7a04942338159201e1b6404c40958b12025410484a9071a17fc164409989524aec06d82b3012616d47fb8fd3023613b460480b4812b029c007819d01d202540ce80a70132018c25482bf0232047419d8ddf0b6202d4281819f25aa0cfa0cec4a900c60264053800f05c60674371419f86f6153c1f583ef051e39920cec33905390016002824a800f00140034171800a05c20cdc005043500a600280288333001418c4197800a1d820c9c005067906460028216831700142624189800a129202ec00500b90616002881483070014427417f800a0dd20bec005030905ee002875a82f3001422c416b800a0d72085c005021505a60028dbe82cb00140fd4161800a24aa0afc0050585057600282ca82b700140fc4159800a07d20abc00503f905560028d5482a700146ad4151800a35620a7c005145505160028d5e827f001465d413b800a358209bc005158504d60028cbe8243001462b4111800a317207dc00514f903560028b32819b001457c40a9800a318a053c4a900c616bc28180fd08d102668e885f509524aec03182690ca603f43f24095808a0352031c6dd000a12a400780631bbe02d488186d708d6025408e81a10b1216bc29e8087035629f44068d1706ca070204ac5b70b6a140c0f2406380c612a40078095014e0c9c19091031fb6160c04c84a90a7a3db42d7819d0aba0b343f284f8814f160c36b84a908d623bc4a7409589521b5c08c846a80c712a40318111024216dc27585b480c71454154400388aa000c14d873a806b00d404a8047014e02a4031833a815302540238693089e02a204ac693006a159c2b685610269018e15f80cc806b1a4c04a83a501f6018c21c803506b604d613c829c81f7018c39d917c812b0764031c4410886018c04a84b901f60cec092832f127903ee15f80958886003c07d8601012a0a7c1d88133800a0d7c464836a812b03ec14f8094823f001462c409581f60cec4458535074a110c21e800f075a0d7c17d84e726761fcc2a086e304be3b0c00283910b2e0254135837706e60e6c63082830316336c67c40fb8886011c054d0cb01a5018e0028443086a10f40238441074e018c28484db09aa00d423180fb041a02a416187b12676020ca0240fb80c603ec01ac4d5006a43ea07dc443024a164a031c443086a11042e5857506b60e94031800506b60e94109859f01f60d9c4f68dd10526371a08dc0b500e20a8a084c00502361bec10982b9056604240ff88728213001415982b90df21bec08d815f0426003c8b28c21248a0f0c9398379010e220c71e83630211046e15c81330df60acc1098759023e275c08d411f8df61d6408f4133800a0acc2a181c10df21bdc37d818d1c8a024c20288c9045a23dc12181e0823f1be437d8155023e1bec2ce411b8102046c6ab8d72823719642e082f0813f00143f381ff02be39d2028c1af0cd9012604680b480573dc40158f4905e6084a015c02b05ea084a015c005031a3c640af888d10d60124a0487b1026604ec7b4820705d205c40438191197e255458785290afa0a848d384dd01ba00ac182835100a2027c1694117881a02d2089c005010e346207ec55d0ade1d5207ccf891f0a0fac7bf40f7812202d206dc08701b503c68fd80b4818303c420e830d09b615d423d80c081eb04fc2bc40e789a63e140938e9c81c7001407140db800a318206bc0051885033e002808718850316002875e816b413405a40bb8df6052205ac00518a9029600284de814700140ff4093800a05f2045c005062101fe0028b1280eb0014148848f1091019e0028c3080cb00141624063824a2dda02ac12f00c9012e0b98151035100e6002808710e900ce00284e4806301540454021837e1382004c38f000b0014025800880370e5c13f91f7201d0026010801b0012034c00483b90062008600d800900ee008400d827f002500c600481d9003708c400280f70442006c1cf825f057a09a40188209001216244338935260e141428380330042101431e80a5066611940b481d68067008c24e8038806304d4002401b8012001407b8221043e09a413382bd04be006c1bf851a8037018c00283a103d6002400d80fb1bbe00c4010829c8063161c4a8849d083a14c4883401b80c6002414e8005026a008403380050cde429421383a103d607c407b820900121c0c011803321f610dc199835f003601d4780807f0289) (ReplayFast.packedGroup 6 0x92013c1590b6202fa012d03f07fe00042bd832b003e06343e886f900c200940bf8026804b14cc26a831b004a023c0c880279f6e3cbc17c8212804b00940ac90e2804b055c01540238b32158c2b285670b36240403d401f84ce1cf200ec0a31f0900660e6809a8003006400080d702be0074104826904ce097c00f829f201e1d94349800f006a02ac22386db026645f42ff83ab0481007e012801f0076007c00086df0539007e0008019072e48240008337003a035c012801f118217fc01183a5009a1c0c88a402382be09a4013826700ee062c05a82970219007e012800101ae057c00e82671cd209a434988ef08ba015200ec00101ae009400c83f3006e403c0284001814a00040118025003a06641bd401d8002008c0d64001804600040098029003a000405280230026160c01284b3081a110c01d401d816a0074011802504a2007c37d80db0c4a127c1239064803f008c03a8000803b008c00080130b0600941d193b1074a007c05a8039003a008c00080130b060e0c0d1802a803f008c000801307460e2401f84b30149007609780a4800305240348001043e0192000c0690bf61a7c000801906b619941be80a1048201142c1801d003e117429c80690bf608ac134837d0b0610349fd83db097a022404d835f12ee056204dc1cf03a2076a044c019260d007e11580bb01b609a4011801f004a02d41e38039098e094409786251109007603485fb045609a400c800106fa028412080450b06008c00f8025003a02d426183c70071007600c806900020df405085fb04820114011801f004a007426480770bf20f0405185a2803b01a42fd822b04d2097c34f800100320d6c332837d014209041da85830112007438181b7027204f47ca801b001225dc0c2408980d217ec115826904be1a7c00080190cca0df40508241008a160c01180eb011202b405c840d026217e41e0815a81130df403485830bf608ac1348fe501121034216886c811301a400c800106fa02842fd8241008a008c05c4045808a4ec41ad843280d3008c012894f048e0a1202ac0c500ee062c05a810313cd009e0ba9062803f007c011c39700320dfc3aa401f80ca029400c8055022a049c00f80d1083a031c0098027061e0884011401f814a015409383f7022a166c00c8407003e01a400080450f620ea421984250e961d1c1ee86ba80d301540528127024a00942af4055814a0194012806904d20152034c94f014a01a409684a7016a04bc25090fd033501a6012803a807300e40c5828b12fd00e676f828b202500960348039004a003c05240258072009405a8069018a11fc24b8495003232443498035214604ea01cc025016a01a40628039004a02d403480c508fe122c24b80a700c600b2034c069004a035c05a82510912026203ac029002501a603a84710a964f44281811d219a01a203ac0d7004a02d412884931fc101a601280b501ae094423e811e804b01d400c8efb00ea035c032808f08e20094034801304d21034044844301360274856409b80ea035c04d8250813b04742d04089804a01a4009807501ae0194047847104d210341d280d104a2006404488c1218a107c15783d927ba026a044c02500ea035c1288019024a045486990ad013501a6012807501ae0944032808f016e03442388019066e02241de80e309fe14342858509013a067c46182630cd2030c03440e3803201d406b825104f202de2cc859b06b602da068c209041a004a05bc08706da04fc240813481373f842408365022501d60128471014a057c34980350c921eac225840d084211ba012c025013601d4012815f201e02fc04c80c508f2123c09d87d90846028c368943080eb00940af900f018a02dc05f808700ea1f641bf80a30b4102fe043811a816f009404dd245014900c62428491005b021c0aa402580323bec06b825100320164012811d1a5a14fc07e402581ae0094032825100b234b42b8856f0ad20f5c2cd8471011e49e409880db005a038c388840a804b035c128805901de0194071927901b500662ae858f0b120064238803101ae094402c80251a5a457c1eb811d0232038c032864b01b500c62c6858f00623e5400c84710b12031401c80b500ef057c1338269081900e624a848b00b900c600c85890b1e157401c803100ee04944a788ef01ae094402c8d2d004901de80780768073006423885890b1e1574018803901ae094402c8025268e34b473b845f023217f42064039818a403c4a788ef020900c600c85890b1e1574274847101ae094402c8025268e34b431f81150445009605a80390912017200cc019016e1d4c0ec8753013600642c4858d0b1e3e54068829701ce04bc062815f014602fc134825f030e41b47f98025006239b2073c019052e1d4c7c540d1825a099c0af40b9825e168204dc019016e163c04d82870076034406b80b88137026c00cc58f01ce163409180b5267e050c82e801903420a14445858306d239a20d0c27f003341a470d829300323f120ccc1250391048e073858f201e163406b8127024606641e5840d111617bc4ad82848333403c0918127024a0664206888b0ab1066680781271f2a011c0fb855681cf1624073819902ca3a720ccc0870b12022a0c5cedb1c6a3b7c206818a82db05048f6810985620312069c4a30169027e0f780c48037066400340058212))) (q (q (ReplayFast.packedGroup 6 0x9e0438003229202a400a80fb01b6009c014803510cd00ce00d80d3006500d67c781508053036c06780030b12000404380fb0a5e03140168251006a16c4014807301d500d60d98003010e028c04e8033824209f408f4027810e000c8a480a90b12005407d852f00d6009c062802d04a20e0401480d7023d00b604b89348053021c001853102ee140c1c0862519ba047c09080892199009e0358087000645240548001002a03ec2978181004e140c298815102ee02dc406821d00f60484009825108360e0428b811e804f219c0014015a40a000e0438111011603340018121019e48dc00e80a88007021c0888003091e1234003c08504a1000e043802d010e022c06681b1022215f42d488370f4a000400380932172000c07d82e501ee05b40d180b50211001e003806b010e0444045800301f600a40bb8015034e45bc043857d0b5220d486d80cd028249940339319019d00562be85a9106e42e41724007810e04442be85a910821e4c37880071cd2021c088808b000603ec01481771f0a109c024807f00aa4cd41d780c8800f021c088857d000e094405380a1023e0fd41d7802c800f021c088857d011616a441c8803106e1e9400180fb019a00a4003817711fa14740a0802700ce00541a681a6804f15f42d488370f4a23f40a6821312de069200ad26501224572003c087037e00a48b781768007021c0c38033002a15f4402815b106a436c0138093019a137406c8001000609440588035024212347c2808f0136001c06e81bf1c5d001e0c38033002a056c402883521b6009c0498087019a137406c800304a200040588035024212347c280730076047c0198187002a056c402883521b6009c0498087019a137406c800304a200040588035024212348d38371036215f4067800702d60d5439088170d421da201ac087002a033426e80d9014a00d40358073007e02aa01ac087002a0334462821302ce201441c919f0afa043c0c7834901c605da001c087002a03340d88085000601b418a86b3023e18ec0904027806600540438001019a009c016c17700531c0c0cb4027900a01dc08440038db6000a002c26d0161000e000802921da3e140028251000600b40138032805b03442b78068800700141288499090a124409d805d083a01d41528002805300a4128802d006a3e1415986dd0db2024c7c58f8d00823d2402880591efe00dc72382571ee101662f5842905a901460148251005a3e1401a80411e920acc049808500e2391c13281c71ea1010612886dd1f160acc04282a505323a740828f61020e1dbc7238f7f0082016c0308036806b021436e80ad04d213da016c02904a200b40288059006a045c2138085015a092413380e709ee09fc175405984a23e247c283230dc60214159809300b2391c4b8833080b3096c0838f49054a3a72028c02904a200b47c480db01f218ac01a8094805b00a412880851f0a02642478479010e0444031811e8053036c7c28001126a00a47c486cb0c4e3e2c049806502121264248805c805324d400086c31f0a00a433b806500b203b48988051054e00b40a9809308da064c85a40ed80523e1436186770be20004887802d81da042413681071c8d00a62f880011bf237dc3618f850a0203f431e8609221e04240418499090a1244016802900b90146361849700a2000408440eb8212024a073cf7f022e099c7a481dd0401013600f814e80130114004804c81cb054400d85b08177107405d40e38dfa036a02ac04100a903160a880c481af02742d840d18002029403a40c9837e3b6a063c15308d9031601185b08187047c04c806524ed02fe02685f3008502ee0a98468817304047fc40618202018205bc10109ad02d60808164816304040ae40af82020562056c10102bd02ae09880c4807f00fc062403b80760312053c19d0189012602480c4814b032406240a3896e0312050c4ad0189027625580c48137049c062409789820312048c12b0189023e09680c4811b07a4062408981de0312042c0d70189000e03280028107034413d40818002039203dc001056501de29180f280eb01944604069a3ee0196000831c80c30f9404b405587ca0f12028c3e50ca9013620880b4808b102405a4043881602d201fc4b3016900ee25380b480730eec05a4037880602d2018c3d9016900ae04381608053018c1024027891a0262012c0870199008e05a84bd0189007e25d80b4803b0004230401b895e02d200bc17d04a100260208009002e18047ca90fd0bc21c0c0488084802f0024122804100021f442fe929d0bc24454046809107fe024c00e801b0382440c05f80171f89007637c87030556355c166401b8e060634040801b003a19e426a8511049e05cc05880fe803b02340b8816480370244046924502b9005e822825920c9002602083b3002e0024014824501ae04a412880930df2036c0c88f24802f0024014801f24fe005c446859c801300040128041003e00ac159858d006e0ffc011808307f6100413080c50052002407f845b27d22274021856f04a221ac23490f3006235cc21781888013163401184d5031a02cc3e8801d0f620a043608289036e04f43a5801b02b200240138f72803b1bcc06280af250611a418080312206007201bc025003e01041e38d0f059e171c279402b80020ac2014c0410e060eca012c57b0e06) (ReplayFast.packedGroup 5 0x21c008801301b6001c0018087003e0b4400b825100c600b200bc01301b6001c00f82d10012061c0578003010e125c7c2811f093a0482009c003000e00240c380af22c900460788120800f000c00c809f010e03ec00880030032027c003808701f6002406680db004a02a2003c003000e008c6104007800203ac0098629000d004e00c802701d6000c04f808701f60024066816700260484239801701b6194437e8176802f01cc296862b0f3a0652009c01d0006009c007801304a211f405184530d7e005c83540278006006404f8087004e03ea016c00f02a900a60a88153017d009e0088003023e02740018087001203340548c2101b600965f880ce803f002401240118006006404f8009010e1c0c0668003035620bc40d90db27a60dc400880e88033000c00f809d023e000c0438019004e242c07d40278032000c00f8023079e009c04b825122ca036c312852b0012021c4578183026e14f438181ab099e147c4c687ff02f205a40b793d88033000c00f8023004e025c128809d121a06ac29891590031009e001801f0146026200fc087003e04840018589005a031412884891f09007e001800f0b0e09440728f8508fa047c20e80d08033047c1288003010e02a48b288af01b5005604380fb02ee203409040138216000a004c0150df61c0c06d8009010e06ac07d8c0300cd002637d8015010e03ec0048087028e1c0c0bb4009819e06cc0438003229202a400a80fb01b6009c04680090b5a006412880330e16000c04387250c4a0d1c009811f0f4e25448f681208033000404380fb000600a400c801e8013000c013808d0b12000400a80350012013400cc2b3016d002601a8003004e023406781b3010e452405480db002a094400c815100110066385808701f6000c3928625068e047c00987a723da048403292e900be02e2009c803233e0b72004c0350006009c04680cf0366021c8a480a90e82162401580db0b3200ec018801300121a8496988810f4a47b4090806525d200da004c0030a2e031c0c980088027000c8a480270076094401a808d019e06cc06d808701521c2c3a08001002a03ec01581810b32047c00b86bf25da3cec8218e27110200f41a485190f4a024c39191ed043a00fc0bd8121008a006400980390166020a018c2510366021c0548741000200ac1e6803102a62fdc040811f002e1afc82d92ed1a56106483388810a8a1b1c98840358006009c04680db010e162400a80fb005200d4128403f81b61874381807c80770944001808d0b1200040158599010e124424281210186047c0658153253200de05d81cf018100d62d787d702a100a6000814b0129)) (q (ReplayFast.packedGroup 4 0x1c00480130006161c07280af0036021c008800f04a2002c00283ad0e060544173802b019a05dc08f80b112ba03842c08485049203dc10e8e3b1dfa3bdc025802f02c61ef4027805300ae1f8c03c92cd069e39c440f85210041002e00180130216000c03182510026034c00287030022001c00482e7010e3e5406680fb024202c405e8491049203dc014800b001a011c73486611ce23a8c06f8162800b000c0098151000e005c00c801d01a6054c02180050089007608f8003002e0264009801b003209440038009010e121400e8093043a03344ae80e11dee0804781401d8032001c12480b08033000c043800f0241005e0048087019a000c0098151002a034c0a98043008a000c0318005000d005600380f5023d004e3818009010e033437d80db0a56000c0438013001e00741288625019e3ff405440138df6036c0038003010e004c049807101321f5400a80630352051200ac25107f206aa009c08702421bec06d808702ee01ec40782508023001c0c38011084e004c00a86fd000e00240c380af0022004c406806f002e006412880bd01b60e743c686168033000c04380632812051200bc0070012000c04387d528120352009c003000e00240c380af0022004c04380cd038a047a009c06301a622ec1284011800e00240c380af0006) (ReplayFast.packedGroup 0 0x1970002000c0058009010e026400a80cc8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28751 : (runProg 6 (evenMask 217) (s28751,get4 s28751 0) p28751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h64 h78 h87 h88 h92 h93 h122 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R Z7589 u92 92),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4820 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,Z5477,Z1878,Z1878⟩,⟨(R u113 Z2558 113),Z6332,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z3882,Z176,Z176⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4971 u23 23) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2057,(R (R Z5567 u23 23) u87 87),Z2057,Z2057⟩,⟨(R Z2758 u62 62),Z6909,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z353,(R Z4326 u93 93),Z353,Z353⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5229 u23 23) u87 87),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2227 107),Z5671,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u122 Z2990 122) 126),(R (R Z7151 u64 64) u128 128),(R u126 (R u122 Z2990 122) 126),(R u126 (R u122 Z2990 122) 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4553,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1585,Z5355,Z1585,Z1585⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5803,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3351,(R Z7383 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7691 u92 92),(R u65 Z30 65)⟩,⟨Z924,(R Z4854 u93 93),Z924,Z924⟩,⟨(R u109 Z1925 109),(R (R Z5513 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2636,Z6620,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,Z4992,Z1128,Z1128⟩,⟨Z2079,Z5590,Z2079,Z2079⟩,⟨Z2787,Z6935,Z2787,Z2787⟩⟩,⟨⟨Z390,(R (R Z4376 u23 23) u87 87),Z390,Z390⟩,⟨(R Z1411 u92 92),Z5255,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2245 43),(R Z5714 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),Z7219,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z606,Z4586,Z606,Z606⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5379,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨Z2435,Z5960,Z2435,Z2435⟩,⟨Z3439,Z7419,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7754 u92 92),(R u65 Z65 65)⟩,⟨(R Z984 u87 87),Z4876,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1987,(R (R Z5531 u23 23) u87 87),Z1987,Z1987⟩,⟨Z2669,(R Z6766 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u14 Z267 14),Z4100,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u88 Z1247 88),Z5018,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2095,Z5613,Z2095,Z2095⟩,⟨(R Z2838 u87 87),Z6984,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z459,(R (R Z4404 u23 23) u87 87),Z459,Z459⟩,⟨Z1429,Z5299,Z1429,Z1429⟩,⟨(R u107 Z2277 107),(R Z5746 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),(R (R Z7297 u16 16) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4741,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1775,(R (R Z5418 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2499 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3496,(R (R Z7473 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R (R Z7829 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u88 Z1021 88),Z4939,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2022,(R (R Z5548 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u49 Z2694 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z309,Z4252,Z309,Z309⟩,⟨Z1304,(R (R Z5208 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2177,Z5647,Z2177,Z2177⟩,⟨(R u88 Z2885 88),Z7023,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z510 u78 78),Z4474,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1524 30),(R (R Z5335 u23 23) u87 87),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2317 109),Z5769,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z808,Z4794,Z808,Z808⟩,⟨(R u107 Z1830 107),Z5440,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,(R Z6238 u16 16),Z2522,Z2522⟩,⟨Z3582,Z7517,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7607,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4825 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,Z5487,Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1102,(R (R Z4975 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2061,(R (R Z5572 u23 23) u87 87),Z2061,Z2061⟩,⟨Z2764,(R Z6917 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z375 u16 16),Z4340,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1365,(R (R Z5234 u23 23) u87 87),Z1365,Z1365⟩,⟨(R u107 Z2232 107),Z5693,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3002 43),Z7163,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z573,Z4561,Z573,Z573⟩,⟨Z1605,(R Z5363 u93 93),Z1605,Z1605⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5818,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3392,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7706,Z35⟩,⟨Z931,Z4859,Z931,Z931⟩,⟨Z1955,(R (R Z5517 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2647,(R (R Z6700 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),Z5001,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2083,(R Z5598 u93 93),Z2083,Z2083⟩,⟨Z2795,Z6946,Z2795,Z2795⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4380 u23 23) u87 87) u93 93),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1416,(R Z5262 u93 93),Z1416,Z1416⟩,⟨(R u43 Z2249 43),(R Z5724 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3061,Z7242,Z3061,Z3061⟩⟩,⟨⟨(R Z615 u92 92),Z4600,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5384,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5992 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3458,Z7438,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z69 65)⟩,⟨Z989,Z4885,Z989,Z989⟩,⟨Z1991,(R (R (R Z5535 u23 23) u87 87) u93 93),Z1991,Z1991⟩,⟨Z2673,Z6779,Z2673,Z2673⟩⟩,⟨⟨Z289,Z4194,Z289,Z289⟩,⟨(R u88 (R Z1251 u87 87) 88),Z5044,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2099,Z5621,Z2099,Z2099⟩,⟨Z2846,(R (R Z6991 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z475,(R (R Z4417 u23 23) u87 87),Z475,Z475⟩,⟨Z1433,Z5309,Z1433,Z1433⟩,⟨(R u45 Z2301 45),Z5753,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4770 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,(R (R Z5422 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2509 113),Z6120,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3503,(R (R Z7485 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3858,(R (R Z7839 u64 64) u128 128),Z139⟩,⟨(R u88 Z1028 88),(R (R Z4952 u23 23) u87 87),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2044,(R (R Z5553 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u113 Z2714 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,(R Z4270 u93 93),Z330,Z330⟩,⟨(R u30 Z1308 30),Z5214,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u122 Z2201 122),(R Z5654 u93 93),(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨(R u113 Z2930 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4496,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5340,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u109 Z2322 109),Z5775,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3262 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z812,Z4800,Z812,Z812⟩,⟨Z1847,Z5447,Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R Z6266 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3602,Z7540,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R (R Z7617 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z883,Z4833,Z883,Z883⟩,⟨Z1888,Z5495,Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z6434,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z187,Z3990,Z187,Z187⟩,⟨(R u30 Z1112 30),(R Z4980 u93 93),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2065,(R (R Z5577 u23 23) u87 87),Z2065,Z2065⟩,⟨Z2773,(R (R Z6922 u16 16) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z380,Z4354,Z380,Z380⟩,⟨Z1397,Z5241,Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z5702,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),(R Z7177 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4568,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5370 u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5840,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3397,Z7400,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7718,(R u1 Z39 1)⟩,⟨Z936,Z4864,Z936,Z936⟩,⟨Z1965,(R (R Z5522 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2659,Z6723,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z237 65),Z4070,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1239 88),(R Z5006 u93 93),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2087,(R Z5604 u93 93),Z2087,Z2087⟩,⟨Z2819,Z6955,Z2819,Z2819⟩⟩,⟨⟨Z401,(R (R Z4388 u23 23) u87 87),Z401,Z401⟩,⟨Z1421,Z5269,Z1421,Z1421⟩,⟨(R u107 Z2269 107),(R Z5734 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4652,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1743,Z5393,Z1743,Z1743⟩,⟨Z2483,(R Z6037 u16 16),Z2483,Z2483⟩,⟨Z3464,(R (R Z7443 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R (R Z7807 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z997,Z4922,Z997,Z997⟩,⟨Z1995,(R (R (R Z5539 u23 23) u87 87) u93 93),Z1995,Z1995⟩,⟨Z2677,(R Z6796 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z296,Z4206,Z296,Z296⟩,⟨Z1255,Z5195,Z1255,Z1255⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5632,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z488,(R Z4428 u93 93),Z488,Z488⟩,⟨(R u30 Z1467 30),(R (R Z5327 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2309 45),Z5757,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u122 Z3189 122) 126),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u126 (R u122 Z3189 122) 126),(R u126 (R u122 Z3189 122) 126)⟩⟩,⟨⟨Z753,Z4781,Z753,Z753⟩,⟨(R u43 Z1792 43),(R (R Z5426 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2513 113),Z6156,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3521,Z7494,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3862,(R (R Z7850 u64 64) u128 128),Z160⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨Z2049,(R (R Z5558 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u113 Z2725 113),Z6895,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z4292,Z341,Z341⟩,⟨(R u30 Z1313 30),Z5221,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2214 43),(R Z5660 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u122 Z2975 122),(R Z7060 u16 16),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4530 u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1572,Z5344,Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z5785,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z822,Z4812,Z822,Z822⟩,⟨Z1858,Z5451,Z1858,Z1858⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6278 u16 16),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3616,(R (R Z7560 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,Z7623,(R u65 Z26 65)⟩,⟨Z907,Z4839,Z907,Z907⟩,⟨(R u45 Z1904 45),Z5503,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2617 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,Z4004,Z192,Z192⟩,⟨(R u88 Z1122 88),Z4987,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2069,(R (R Z5583 u23 23) u87 87),Z2069,Z2069⟩,⟨(R u126 Z2777 126),(R Z6927 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u88 Z385 88),Z4368,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1407 u92 92),Z5246,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5710 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z592,Z4574,Z592,Z592⟩,⟨Z1625,Z5375,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5856,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3433,(R (R Z7410 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R (R Z7729 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z970,Z4870,Z970,Z970⟩,⟨Z1980,(R (R Z5526 u23 23) u87 87),Z1980,Z1980⟩,⟨Z2663,Z6742,Z2663,Z2663⟩⟩,⟨⟨(R u14 Z258 14),(R Z4079 u93 93),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u88 Z1243 88),Z5012,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2091,Z5609,Z2091,Z2091⟩,⟨Z2834,Z6965,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4400 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1425,Z5279,Z1425,Z1425⟩,⟨(R u107 Z2273 107),(R Z5740 u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4692,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,Z5405,Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6058,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,Z7462,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z7819,(R u1 Z100 1)⟩,⟨Z1004,Z4928,Z1004,Z1004⟩,⟨Z2017,(R (R Z5544 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2681,Z6812,Z2681,Z2681⟩⟩,⟨⟨Z300,Z4230,Z300,Z300⟩,⟨Z1283,Z5199,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5642,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2873 88),(R (R Z7015 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z501,Z4468,Z501,Z501⟩,⟨(R u30 Z1472 30),(R (R Z5331 u23 23) u87 87),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u109 Z2313 109),Z5763,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R Z7325 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z773,Z4787,Z773,Z773⟩,⟨(R u107 Z1818 107),Z5431,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),Z6218,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R (R Z7500 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z166,Z3868,Z166,Z166⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4967 u23 23) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2053,(R (R Z5562 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2746,Z6903,Z2746,Z2746⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4314 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1324 30),(R (R Z5225 u23 23) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2223 43),Z5666,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u122 Z2984 122) 126),Z7102,(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4538 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1578,Z5349,Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z5796,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,(R Z7377 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4816 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,(R Z5458 u93 93),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,Z7582,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R Z7591 u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4821 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z5478,Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z6334,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z177,Z3883,Z177,Z177⟩,⟨Z1095,(R (R Z4972 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2058,(R (R Z5568 u23 23) u87 87),Z2058,Z2058⟩,⟨(R Z2759 u62 62),Z6911,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z354,(R Z4328 u93 93),Z354,Z354⟩,⟨Z1360,(R (R Z5230 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z5676,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u122 Z2991 122) 126),Z7152,(R u126 (R u122 Z2991 122) 126),(R u126 (R u122 Z2991 122) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4554,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1588,Z5357,Z1588,Z1588⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5804,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3352,(R Z7384 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7692 u92 92),(R u65 Z31 65)⟩,⟨Z926,(R Z4855 u93 93),Z926,Z926⟩,⟨(R u109 Z1930 109),(R (R Z5514 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2639,(R (R Z6626 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z206 1),Z4028,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1131,Z4996,Z1131,Z1131⟩,⟨Z2080,Z5593,Z2080,Z2080⟩,⟨Z2789,Z6940,Z2789,Z2789⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4377 u23 23) u87 87) u93 93),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨(R u43 Z2246 43),(R Z5716 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R (R Z7226 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4587,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5381,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),(R Z5966 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3451,(R (R Z7422 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7756 u92 92),(R u65 Z66 65)⟩,⟨(R Z985 u87 87),Z4878,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1988,(R (R (R Z5532 u23 23) u87 87) u93 93),Z1988,Z1988⟩,⟨Z2670,(R Z6774 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z277,Z4108,Z277,Z277⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5020,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2096,Z5614,Z2096,Z2096⟩,⟨Z2840,Z6986,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4408 u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1430,Z5300,Z1430,Z1430⟩,⟨(R u107 Z2278 107),(R Z5747 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3124 45),(R Z7299 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z724,Z4745,Z724,Z724⟩,⟨Z1778,(R (R Z5419 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,Z7475,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7833,(R u65 Z126 65)⟩,⟨(R u88 Z1022 88),Z4942,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2029,(R (R Z5550 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u113 Z2708 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,(R (R Z4258 u23 23) u87 87),Z315,Z315⟩,⟨(R Z1305 u93 93),Z5209,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2178 u58 58),Z5649,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z2887 u128 128),Z7024,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4480,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R (R Z5336 u23 23) u87 87),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u109 Z2319 109),Z5770,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),(R (R Z7343 u16 16) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z809,Z4795,Z809,Z809⟩,⟨Z1833,(R Z5443 u93 93),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3585,(R (R Z7521 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7608,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4826,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,Z5491,Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z184,Z3976,Z184,Z184⟩,⟨(R u30 Z1103 30),(R (R Z4976 u23 23) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2062,(R (R Z5573 u23 23) u87 87),Z2062,Z2062⟩,⟨(R u126 Z2768 126),(R Z6918 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4348,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1371,Z5235,Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z5695,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3005 43),(R (R Z7169 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z579,Z4562,Z579,Z579⟩,⟨Z1608,(R Z5365 u93 93),Z1608,Z1608⟩,⟨(R u109 Z2360 109),Z5819,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7707,(R u1 Z36 1)⟩,⟨Z932,Z4860,Z932,Z932⟩,⟨Z1959,(R (R Z5518 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2648,(R (R Z6705 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5002 u93 93),Z1140,Z1140⟩,⟨Z2084,(R Z5600 u93 93),Z2084,Z2084⟩,⟨Z2815,Z6948,Z2815,Z2815⟩⟩,⟨⟨Z397,(R (R Z4382 u23 23) u87 87),Z397,Z397⟩,⟨Z1417,(R Z5264 u93 93),Z1417,Z1417⟩,⟨(R u43 Z2250 43),(R Z5728 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3072,Z7243,Z3072,Z3072⟩⟩,⟨⟨(R Z616 u92 92),Z4620,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5386,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6012,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3460,Z7439,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z70 65)⟩,⟨Z991,Z4888,Z991,Z991⟩,⟨Z1992,(R (R (R Z5536 u23 23) u87 87) u93 93),Z1992,Z1992⟩,⟨Z2674,(R Z6783 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z292,Z4196,Z292,Z292⟩,⟨(R u88 (R Z1252 u87 87) 88),Z5046,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2100,Z5622,Z2100,Z2100⟩,⟨Z2852,(R Z6993 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4418 u23 23) u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1434,Z5311,Z1434,Z1434⟩,⟨(R u45 Z2306 45),Z5754,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7307 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4772,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,(R (R Z5423 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R Z6132 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R (R Z7487 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R (R Z7841 u64 64) u128 128),Z141⟩,⟨Z1031,Z4953,Z1031,Z1031⟩,⟨Z2046,(R (R Z5554 u23 23) u87 87),Z2046,Z2046⟩,⟨(R u113 Z2718 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,(R Z4272 u93 93),Z331,Z331⟩,⟨Z1309,Z5216,Z1309,Z1309⟩,⟨Z2203,(R Z5655 u93 93),Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4500,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 (R u14 Z1533 14) 30),(R Z5341 u93 93),(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u109 Z2323 109),Z5778,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7354 u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z813,Z4801,Z813,Z813⟩,⟨Z1849,Z5448,Z1849,Z1849⟩,⟨(R u49 Z2529 49),(R Z6270 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3604,(R (R Z7545 u64 64) u128 128),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7618,(R u65 Z23 65)⟩,⟨Z904,Z4834,Z904,Z904⟩,⟨Z1889,Z5496,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6436,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z188,Z3992,Z188,Z188⟩,⟨(R u30 Z1113 30),Z4981,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2066,(R (R Z5578 u23 23) u87 87),Z2066,Z2066⟩,⟨(R u126 Z2774 126),(R Z6924 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z381,Z4356,Z381,Z381⟩,⟨Z1398,Z5242,Z1398,Z1398⟩,⟨(R u107 Z2238 107),Z5706,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z589,Z4570,Z589,Z589⟩,⟨(R Z1621 u93 93),(R Z5372 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5842,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3399,(R Z7401 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7719,(R u1 Z41 1)⟩,⟨(R Z957 u23 23),Z4867,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1967,(R (R Z5523 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2660,Z6724,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1240 88),(R Z5007 u93 93),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2088,(R Z5605 u93 93),Z2088,Z2088⟩,⟨Z2821,(R (R Z6958 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z406,(R (R Z4392 u23 23) u87 87),Z406,Z406⟩,⟨Z1422,Z5271,Z1422,Z1422⟩,⟨(R u107 Z2270 107),(R Z5737 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3076 u58 58),(R (R Z7277 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4676,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1744,Z5394,Z1744,Z1744⟩,⟨(R Z2484 u128 128),(R Z6038 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3465,(R Z7448 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R (R Z7811 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z998,(R (R Z4923 u23 23) u87 87),Z998,Z998⟩,⟨Z1996,(R (R (R Z5541 u23 23) u87 87) u93 93),Z1996,Z1996⟩,⟨Z2678,Z6801,Z2678,Z2678⟩⟩,⟨⟨(R Z297 u78 78),Z4208,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1275,Z5196,Z1275,Z1275⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5638,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7009,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z489,Z4430,Z489,Z489⟩,⟨(R u30 Z1468 30),(R (R Z5328 u23 23) u87 87),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2310 45),Z5760,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u122 Z3201 122) 126),(R Z7321 u16 16),(R u126 (R u122 Z3201 122) 126),(R u126 (R u122 Z3201 122) 126)⟩⟩,⟨⟨Z756,Z4783,Z756,Z756⟩,⟨(R u43 Z1793 43),(R (R Z5427 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2514 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3553,Z7495,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R Z1064 u23 23),Z4963,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2050,(R (R Z5559 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u113 Z2726 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z4296,Z344,Z344⟩,⟨(R u30 Z1318 30),(R (R Z5222 u23 23) u87 87),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2216 43),Z5663,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 (R u122 Z2978 122) 126),(R Z7062 u16 16),(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4532 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1573,Z5346,Z1573,Z1573⟩,⟨(R u109 Z2327 109),Z5789,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3322,(R Z7371 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z823,(R (R Z4813 u23 23) u87 87),Z823,Z823⟩,⟨Z1859,(R Z5455 u93 93),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z6280 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R (R Z7563 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R (R Z7626 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z908,Z4846,Z908,Z908⟩,⟨Z1913,(R (R Z5509 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2626,(R Z6552 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z193,(R Z4006 u93 93),Z193,Z193⟩,⟨(R u88 Z1124 88),Z4988,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2076,(R (R Z5585 u23 23) u87 87),Z2076,Z2076⟩,⟨(R u126 Z2778 126),(R Z6928 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z386,(R (R Z4370 u23 23) u87 87),Z386,Z386⟩,⟨(R Z1408 u92 92),(R Z5247 u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,(R Z5711 u93 93),Z2242,Z2242⟩,⟨(R u107 Z3037 107),(R (R Z7201 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z593,Z4575,Z593,Z593⟩,⟨(R u30 Z1626 30),Z5376,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5857,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3434,Z7412,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7744 u92 92),(R u65 Z62 65)⟩,⟨Z971,Z4871,Z971,Z971⟩,⟨Z1981,(R (R Z5527 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2664,(R (R Z6747 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u14 Z261 14),Z4088,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u88 Z1244 88),Z5013,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2092,Z5610,Z2092,Z2092⟩,⟨(R Z2835 u87 87),Z6966,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4401 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,Z5281,Z1426,Z1426⟩,⟨(R u107 Z2274 107),(R Z5742 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3105,(R (R Z7291 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4720,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1769,Z5407,Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6072,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,Z7463,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7820,(R u65 Z115 65)⟩,⟨Z1005,Z4931,Z1005,Z1005⟩,⟨Z2018,(R (R Z5545 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u49 Z2682 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z302,Z4232,Z302,Z302⟩,⟨Z1284,Z5204,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5643,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2876 88),Z7016,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4470 u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1473 30),(R (R Z5332 u23 23) u87 87),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2314 109),Z5764,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R Z7326 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z774,Z4789,Z774,Z774⟩,⟨(R u107 Z1819 107),(R Z5432 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R Z7512 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z167,Z3875,Z167,Z167⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z4968 u23 23) u87 87) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2054,(R (R Z5563 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2750,Z6904,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4316 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u122 Z1342 122),(R (R Z5226 u23 23) u87 87),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u43 Z2224 43),Z5667,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u122 Z2985 122) 126),(R (R Z7127 u64 64) u128 128),(R u126 (R u122 Z2985 122) 126),(R u126 (R u122 Z2985 122) 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4540 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R Z5352 u93 93),Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z5797,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R Z7378 u16 16),Z3335,Z3335⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4817 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1867,(R Z5459 u93 93),Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6298,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,Z7583,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4822 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,Z5480,Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6336,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z3884,Z178,Z178⟩,⟨(R u30 Z1100 30),(R (R Z4973 u23 23) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2059,(R (R Z5569 u23 23) u87 87),Z2059,Z2059⟩,⟨(R Z2760 u62 62),Z6912,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z357,Z4334,Z357,Z357⟩,⟨Z1361,(R (R Z5231 u23 23) u87 87),Z1361,Z1361⟩,⟨(R u107 Z2229 107),Z5679,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u122 Z2996 122),Z7158,(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z559,Z4556,Z559,Z559⟩,⟨Z1591,Z5359,Z1591,Z1591⟩,⟨(R u109 Z2356 109),Z5806,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7694 u92 92),(R u65 Z32 65)⟩,⟨Z927,(R Z4856 u93 93),Z927,Z927⟩,⟨(R u109 Z1931 109),(R (R Z5515 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2645,(R (R Z6628 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1133 88),Z4997,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2081,Z5594,Z2081,Z2081⟩,⟨Z2790,Z6942,Z2790,Z2790⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4378 u23 23) u87 87) u93 93),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1414,(R Z5258 u93 93),Z1414,Z1414⟩,⟨(R u43 Z2247 43),(R Z5719 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3047,(R Z7238 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z613,Z4588,Z613,Z613⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5382,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2457 u16 16),Z5972,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3452,(R Z7434 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z67 65)⟩,⟨Z986,Z4879,Z986,Z986⟩,⟨Z1989,(R (R (R Z5533 u23 23) u87 87) u93 93),Z1989,Z1989⟩,⟨Z2671,(R Z6775 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z283,Z4112,Z283,Z283⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5023,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2097,Z5616,Z2097,Z2097⟩,⟨Z2841,Z6987,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4410 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1431,Z5302,Z1431,Z1431⟩,⟨(R u45 Z2299 45),(R Z5749 u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3125 45),(R Z7301 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4768,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,(R (R (R Z5420 u23 23) u87 87) u93 93),Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z6106 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R (R Z7478 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R (R Z7836 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨Z2032,(R (R Z5551 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u113 Z2712 113),Z6865,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,(R (R Z4260 u23 23) u87 87),Z318,Z318⟩,⟨(R Z1306 u93 93),Z5210,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2179 u58 58),Z5651,(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z7026 u64 64) u128 128),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨(R u30 (R u14 Z1527 14) 30),(R (R Z5337 u23 23) u87 87),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u109 Z2320 109),Z5773,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),(R Z7345 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z810,Z4796,Z810,Z810⟩,⟨Z1837,Z5445,Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z6262 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3598,(R Z7526 u92 92),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R (R Z7611 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4827 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,Z5493,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z6412 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,Z3984,Z185,Z185⟩,⟨(R u30 Z1104 30),(R (R Z4978 u23 23) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2063,(R (R Z5574 u23 23) u87 87),Z2063,Z2063⟩,⟨(R u126 Z2769 126),(R Z6919 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4350,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R Z5236 u93 93),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z5697,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3007 43),(R (R Z7171 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4563,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1617,(R Z5367 u93 93),Z1617,Z1617⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5828,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3394,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7708,(R u1 Z37 1)⟩,⟨Z933,Z4861,Z933,Z933⟩,⟨Z1962,(R (R Z5520 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2651,(R (R Z6708 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1146 u94 94),(R Z5004 u93 93),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2085,(R Z5602 u93 93),Z2085,Z2085⟩,⟨Z2816,Z6951,Z2816,Z2816⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4384 u23 23) u87 87),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1419,(R Z5265 u93 93),Z1419,Z1419⟩,⟨(R u43 Z2251 43),(R Z5729 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4632,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1731,Z5389,Z1731,Z1731⟩,⟨Z2479,(R (R Z6025 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3462,Z7440,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,Z7798,(R u65 Z71 65)⟩,⟨Z992,Z4894,Z992,Z992⟩,⟨Z1993,(R (R (R Z5537 u23 23) u87 87) u93 93),Z1993,Z1993⟩,⟨Z2675,Z6788,Z2675,Z2675⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4200 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1253 88),Z5048,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2101,Z5628,Z2101,Z2101⟩,⟨(R Z2861 u64 64),(R Z6995 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4420 u23 23) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1435,(R (R Z5313 u23 23) u87 87),Z1435,Z1435⟩,⟨(R u45 Z2307 45),Z5755,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3143 109),(R Z7314 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z751,(R Z4773 u93 93),Z751,Z751⟩,⟨Z1784,(R (R Z5424 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3517,Z7490,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3860,(R (R Z7845 u64 64) u128 128),Z158⟩,⟨(R u88 Z1034 88),(R Z4955 u93 93),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2047,(R (R Z5555 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u113 Z2719 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,Z4274,Z333,Z333⟩,⟨Z1310,Z5218,Z1310,Z1310⟩,⟨(R u43 Z2212 43),(R Z5657 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4504,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z5342,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u109 Z2324 109),Z5779,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,(R (R Z7357 u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z820,(R Z4802 u93 93),Z820,Z820⟩,⟨Z1853,Z5449,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z6272 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z7547,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,Z7619,(R u65 Z24 65)⟩,⟨Z905,Z4835,Z905,Z905⟩,⟨Z1890,Z5498,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z189,(R (R Z3996 u23 23) u87 87),Z189,Z189⟩,⟨Z1114,Z4985,Z1114,Z1114⟩,⟨Z2067,(R (R Z5580 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u126 Z2775 126),(R Z6925 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u88 Z382 88),Z4358,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1399,Z5243,Z1399,Z1399⟩,⟨(R u107 Z2239 107),(R Z5708 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R Z7181 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4572,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5373,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5843,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3412,Z7406,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7722 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),Z4868,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,(R (R Z5524 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2661,Z6725,Z2661,Z2661⟩⟩,⟨⟨Z244,(R Z4077 u93 93),Z244,Z244⟩,⟨(R u88 Z1241 88),(R Z5008 u93 93),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2089,(R Z5607 u93 93),Z2089,Z2089⟩,⟨Z2827,Z6960,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4396 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1423,Z5272,Z1423,Z1423⟩,⟨(R u107 Z2271 107),(R Z5738 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3077 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4680,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1745,Z5403,Z1745,Z1745⟩,⟨(R Z2485 u128 128),(R Z6040 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3467,(R Z7450 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R (R Z7814 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z999,Z4925,Z999,Z999⟩,⟨Z2006,(R (R Z5542 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2679,(R (R Z6805 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R Z298 u78 78),Z4220,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1278,(R Z5197 u93 93),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5639,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z7011,Z2867,Z2867⟩⟩,⟨⟨Z499,Z4431,Z499,Z499⟩,⟨(R u30 Z1470 30),(R (R (R Z5329 u23 23) u87 87) u93 93),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2311 45),Z5761,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z7322 u16 16) u92 92),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4785 u23 23) u87 87),Z758,Z758⟩,⟨(R u43 Z1802 43),(R (R Z5428 u23 23) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2515 113),(R Z6170 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3557,Z7496,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,⟨(R Z1065 u23 23),Z4965,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2051,(R (R Z5560 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2731,(R Z6901 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),Z4300,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1319 30),(R (R Z5223 u23 23) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2218 43),Z5664,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R u122 Z2979 122) 126),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u126 (R u122 Z2979 122) 126),(R u126 (R u122 Z2979 122) 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4534 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1575,Z5347,Z1575,Z1575⟩,⟨(R u109 Z2328 109),Z5791,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,(R Z7373 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z824 u78 78),(R (R Z4814 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1861,(R Z5456 u93 93),Z1861,Z1861⟩,⟨(R u113 Z2552 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,(R Z7578 u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R (R Z7629 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z920,(R Z4849 u93 93),Z920,Z920⟩,⟨(R u109 Z1918 109),(R (R (R Z5510 u23 23) u87 87) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z194,(R Z4008 u93 93),Z194,Z194⟩,⟨(R u88 Z1125 88),Z4990,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2077,(R Z5587 u93 93),Z2077,Z2077⟩,⟨(R u126 Z2780 126),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u88 Z387 88),(R (R Z4372 u23 23) u87 87),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R Z1409 u92 92),Z5248,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),(R Z5712 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),Z7210,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5377,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5859,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3436,Z7415,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z63 65)⟩,⟨Z982,Z4872,Z982,Z982⟩,⟨Z1982,(R (R Z5528 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2665,Z6757,Z2665,Z2665⟩⟩,⟨⟨(R u14 Z262 14),Z4092,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u88 Z1245 88),Z5015,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2093,Z5611,Z2093,Z2093⟩,⟨(R Z2836 u87 87),Z6967,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4402 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,Z5282,Z1427,Z1427⟩,⟨(R u107 Z2275 107),(R Z5743 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3117 45),(R Z7294 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u30 (R u14 Z677 14) 30),Z4734,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1770,Z5408,Z1770,Z1770⟩,⟨(R u49 Z2495 49),Z6086,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3493,Z7464,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R (R Z7822 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1009,Z4934,Z1009,Z1009⟩,⟨Z2020,(R (R Z5546 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u49 Z2687 49),(R Z6840 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z304,Z4236,Z304,Z304⟩,⟨(R Z1301 u93 93),Z5205,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2155,Z5644,Z2155,Z2155⟩,⟨(R u88 Z2879 88),(R (R Z7021 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4472 u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1477,(R (R Z5333 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u109 Z2315 109),Z5767,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z7327 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z775,Z4790,Z775,Z775⟩,⟨(R u107 Z1827 107),Z5435,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R Z6234 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,Z7514,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z172,Z3880,Z172,Z172⟩,⟨(R Z1091 u87 87),(R (R Z4969 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2055,(R (R Z5565 u23 23) u87 87),Z2055,Z2055⟩,⟨(R Z2756 u62 62),Z6906,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z351 u87 87),Z4322,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u122 Z1343 122),(R (R Z5227 u23 23) u87 87),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u43 Z2225 43),Z5668,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u122 Z2988 122),(R Z7131 u92 92),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4542 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,Z5353,Z1582,Z1582⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5798,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3337,(R Z7379 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z828,(R (R Z4818 u23 23) u87 87),Z828,Z828⟩,⟨Z1875,(R Z5460 u93 93),Z1875,Z1875⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6300,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3641,Z7584,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,Z7606,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4823 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1883,Z5485,Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z6340,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨Z1101,(R (R Z4974 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2060,(R (R Z5571 u23 23) u87 87),Z2060,Z2060⟩,⟨(R u126 Z2762 126),(R (R Z6916 u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z366,Z4338,Z366,Z366⟩,⟨Z1362,(R (R Z5232 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2230 107),Z5681,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R (R Z7162 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨Z1604,Z5360,Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z5807,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,(R Z7388 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z34 65)⟩,⟨Z930,(R Z4858 u93 93),Z930,Z930⟩,⟨Z1943,(R (R Z5516 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2646,Z6662,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z225 65),Z4048,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1134 88),Z4999,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2082,Z5595,Z2082,Z2082⟩,⟨Z2793,(R (R Z6945 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u88 Z395 88),(R (R (R Z4379 u23 23) u87 87) u93 93),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1415,(R Z5259 u93 93),Z1415,Z1415⟩,⟨(R u43 Z2248 43),(R Z5721 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,Z7240,Z3052,Z3052⟩⟩,⟨⟨(R Z614 u92 92),Z4592,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5383,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5980,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3454,Z7436,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨(R Z988 u87 87),Z4884,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1990,(R (R (R Z5534 u23 23) u87 87) u93 93),Z1990,Z1990⟩,⟨Z2672,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z286,Z4120,Z286,Z286⟩,⟨(R u88 (R Z1250 u87 87) 88),Z5042,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2098,Z5619,Z2098,Z2098⟩,⟨Z2843,Z6988,Z2843,Z2843⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4412 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1432,Z5307,Z1432,Z1432⟩,⟨(R u45 Z2300 45),(R Z5751 u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7303 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4769,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(R (R Z5421 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2507 113),Z6112,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R (R Z7482 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z7837,(R u65 Z130 65)⟩,⟨(R u88 Z1027 88),Z4949,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2043,(R (R Z5552 u23 23) u87 87),Z2043,Z2043⟩,⟨(R u113 Z2713 113),Z6870,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z4268,Z328,Z328⟩,⟨Z1307,(R Z5211 u93 93),Z1307,Z1307⟩,⟨(R u122 Z2195 122),(R Z5653 u93 93),(R u122 Z2195 122),(R u122 Z2195 122)⟩,⟨(R u122 (R u113 Z2928 113) 122),Z7027,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R u43 Z519 43),Z4492,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1530 30),(R (R Z5339 u23 23) u87 87),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2321 109),Z5774,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),(R Z7349 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z811,(R (R Z4799 u23 23) u87 87),Z811,Z811⟩,⟨Z1838,Z5446,Z1838,Z1838⟩,⟨(R u49 Z2526 49),(R Z6264 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3601,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7612,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4828,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,Z5494,Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6432,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z186,Z3988,Z186,Z186⟩,⟨Z1105,Z4979,Z1105,Z1105⟩,⟨Z2064,(R (R Z5576 u23 23) u87 87),Z2064,Z2064⟩,⟨(R u126 Z2771 126),(R Z6921 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4352,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,Z5237,Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z5699,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z7175 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4566,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5368 u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5839,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3395,Z7398,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R Z7711 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z934,Z4863,Z934,Z934⟩,⟨Z1964,(R (R (R Z5521 u23 23) u87 87) u93 93),Z1964,Z1964⟩,⟨Z2652,(R Z6715 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4068 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1238 88),(R Z5005 u93 93),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2086,(R Z5603 u93 93),Z2086,Z2086⟩,⟨Z2818,Z6954,Z2818,Z2818⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4386 u23 23) u87 87),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1420,(R Z5267 u93 93),Z1420,Z1420⟩,⟨(R u43 Z2252 43),(R Z5732 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨Z1742,Z5391,Z1742,Z1742⟩,⟨(R Z2482 u128 128),Z6034,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3463,Z7441,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R (R Z7802 u64 64) u128 128),Z88⟩,⟨Z993,Z4921,Z993,Z993⟩,⟨Z1994,(R (R (R Z5538 u23 23) u87 87) u93 93),Z1994,Z1994⟩,⟨Z2676,(R (R Z6792 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R Z295 u78 78),Z4202,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,(R (R Z5194 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5629,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6996 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z483,(R Z4426 u93 93),Z483,Z483⟩,⟨Z1439,Z5324,Z1439,Z1439⟩,⟨(R u45 Z2308 45),Z5756,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3145 109),(R Z7316 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z752,Z4780,Z752,Z752⟩,⟨(R u43 Z1789 43),(R (R Z5425 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),Z6152,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3519,Z7493,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3861,(R (R Z7847 u64 64) u128 128),Z159⟩,⟨(R Z1039 u92 92),Z4960,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2048,(R (R Z5556 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u113 Z2720 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,Z4284,Z335,Z335⟩,⟨(R u30 Z1312 30),Z5219,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2213 43),(R Z5658 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u122 Z2973 122) 126),(R (R Z7052 u64 64) u128 128),(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4522 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u30 Z1541 30) u62 62),Z5343,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2325 109),Z5782,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R (R Z7358 u16 16) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z821,Z4810,Z821,Z821⟩,⟨Z1856,Z5450,Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z6274 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R (R Z7556 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R (R Z7622 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z906,(R Z4838 u93 93),Z906,Z906⟩,⟨(R u45 Z1892 45),Z5500,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z190,Z3998,Z190,Z190⟩,⟨(R u30 Z1115 30),Z4986,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2068,(R (R Z5581 u23 23) u87 87),Z2068,Z2068⟩,⟨Z2776,(R Z6926 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z383,Z4360,Z383,Z383⟩,⟨Z1404,Z5244,Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z5709 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R Z7184 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4573,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5374,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5854,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3432,Z7407,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R (R Z7726 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z960,Z4869,Z960,Z960⟩,⟨Z1979,(R (R Z5525 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2662,(R (R Z6730 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z247,(R Z4078 u93 93),Z247,Z247⟩,⟨(R u88 Z1242 88),(R Z5011 u93 93),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2090,Z5608,Z2090,Z2090⟩,⟨Z2830,Z6963,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4398 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,Z5276,Z1424,Z1424⟩,⟨(R u107 Z2272 107),(R Z5739 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4690,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5404,Z1754,Z1754⟩,⟨(R Z2486 u128 128),Z6044,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3488,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R (R Z7816 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1003,(R Z4926 u93 93),Z1003,Z1003⟩,⟨Z2012,(R (R Z5543 u23 23) u87 87),Z2012,Z2012⟩,⟨Z2680,Z6811,Z2680,Z2680⟩⟩,⟨⟨(R Z299 u78 78),Z4224,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1279,Z5198,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5640,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2870 88),Z7012,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z500,Z4460,Z500,Z500⟩,⟨(R u30 Z1471 30),(R (R Z5330 u23 23) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2312 45),Z5762,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z7324 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z772,Z4786,Z772,Z772⟩,⟨(R u107 Z1815 107),(R (R Z5430 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),Z6206,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3560,Z7497,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1067,(R (R Z4966 u23 23) u87 87),Z1067,Z1067⟩,⟨Z2052,(R (R Z5561 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2734,Z6902,Z2734,Z2734⟩⟩,⟨⟨Z348,Z4312,Z348,Z348⟩,⟨Z1321,(R (R (R Z5224 u23 23) u87 87) u93 93),Z1321,Z1321⟩,⟨(R u43 Z2222 43),Z5665,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u122 Z2983 122) 126),Z7076,(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4536 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1576,Z5348,Z1576,Z1576⟩,⟨Z2329,Z5792,Z2329,Z2329⟩,⟨Z3327,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z825 u78 78),(R (R (R Z4815 u23 23) u87 87) u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1862,(R Z5457 u93 93),Z1862,Z1862⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3633,Z7580,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R (R Z7631 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z923,(R Z4851 u93 93),Z923,Z923⟩,⟨(R u109 Z1924 109),(R (R Z5511 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2633,Z6608,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z195 1),Z4016,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z4991 u93 93),Z1127,Z1127⟩,⟨Z2078,Z5588,Z2078,Z2078⟩,⟨Z2783,Z6933,Z2783,Z2783⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4374 u23 23) u87 87),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1410 u92 92),Z5252,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5713 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R (R Z7214 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z604,Z4585,Z604,Z604⟩,⟨(R u88 Z1659 88),Z5378,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5861,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3437,Z7417,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z64 65)⟩,⟨(R Z983 u87 87),Z4873,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1985,(R (R Z5529 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2666,(R (R Z6763 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z263,Z4096,Z263,Z263⟩,⟨(R u88 Z1246 88),Z5017,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2094,Z5612,Z2094,Z2094⟩,⟨(R Z2837 u87 87),(R (R Z6970 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z455,(R (R Z4403 u23 23) u87 87),Z455,Z455⟩,⟨Z1428,Z5292,Z1428,Z1428⟩,⟨(R u107 Z2276 107),(R Z5744 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3119 45),(R Z7296 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z4737 u23 23) u87 87),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1774,Z5411,Z1774,Z1774⟩,⟨(R u49 Z2496 49),Z6092,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3495,(R (R Z7467 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R (R Z7826 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u88 Z1016 88),(R (R Z4938 u23 23) u87 87),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2021,(R (R Z5547 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u49 Z2688 49),(R Z6843 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z305,Z4240,Z305,Z305⟩,⟨(R Z1302 u93 93),Z5207,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2176 u58 58),Z5646,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u88 Z2882 88),Z7022,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z508 u78 78),Z4473,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 (R u14 Z1522 14) 30),(R (R Z5334 u23 23) u87 87),(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u109 Z2316 109),Z5768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),(R Z7328 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z776,Z4793,Z776,Z776⟩,⟨(R u107 Z1828 107),Z5438,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),(R Z6236 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,Z7516,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨(R Z1093 u93 93),(R (R Z4970 u23 23) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2056,(R (R Z5566 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2757,(R Z6907 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R Z352 u87 87),Z4324,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u122 Z1353 122),(R (R Z5228 u23 23) u87 87),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u107 Z2226 107),Z5669,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u122 Z2989 122) 126),Z7146,(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4544 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,Z5354,Z1584,Z1584⟩,⟨(R u45 Z2334 45),Z5802,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z829 u78 78),(R (R Z4819 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1876,(R Z5461 u93 93),Z1876,Z1876⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6312 u92 92),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3652,(R (R Z7587 u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28751 ok28751)
