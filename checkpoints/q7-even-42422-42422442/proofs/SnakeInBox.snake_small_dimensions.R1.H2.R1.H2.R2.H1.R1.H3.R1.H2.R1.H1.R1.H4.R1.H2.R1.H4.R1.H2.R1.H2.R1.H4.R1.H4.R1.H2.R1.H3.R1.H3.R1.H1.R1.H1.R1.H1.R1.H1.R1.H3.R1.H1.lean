import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30117 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 112160789856286) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 8560036922513145774088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 8560145037491505184828) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746027) (lf 136351656640566) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344237589254090412032012) (lf 7674584206371291693076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 7084360464600666636328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912791167120) (lf 9002947946860493013028) (lf 114912791167120) (lf 114912791167120)) (lf 112434676557187076642734132)) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767540) (lf 1062965520469164052) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 761931) (lf 17181409340) (lf 761931) (lf 761931)) (lf 1144052860663513322))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 116559507521576) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893181639) (lf 9003056017858387312648) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 1153051260938453072) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3490133) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 12885688384) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130305886822541) (lf 9002812830075578630164) (lf 130305886822541) (lf 130305886822541)) (lf 1957999)) (node (node (lf 936828446616682632) (lf 116561319460888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642841239) (lf 819750796135940142) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771093) (lf 855775192826708006) (lf 134704738771093) (lf 134704738771093)) (lf 9298276040563618513076)) (node (node (lf 4362280977) (lf 13422362648) (lf 4362280977) (lf 4362280977)) (node (lf 35738356211743) (lf 1728568) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 17181573200) (lf 1728715) (lf 1728715)) (lf 141304224653501))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 16912842876) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147973) (lf 134149814779916) (lf 128106595147973) (lf 128106595147973)) (lf 66527500755017)) (node (node (lf 918813498284261508) (lf 3195235) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834789) (lf 116562057658446) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 1153055654958497812) (lf 131405532717255) (lf 131405532717255)) (lf 1076488969238724782)) (node (node (lf 46732801155093) (lf 1597536) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023607) (lf 7527136373262611120182) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 936842186350592042) (lf 1777875) (lf 1777875)) (lf 17114783975)) (node (node (lf 99517145063557) (lf 112161729380376) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691372703) (lf 16376291444) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 140749434191922) (lf 16980353229) (lf 16980353229)) (lf 141304358985967))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743847) (lf 105565196386356) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769480) (lf 103363622961166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1117020816129196200)) (node (node (lf 96217938927759) (lf 3277173) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 7084306415907579953182) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223439) (lf 6936777502612443775012) (lf 6510223439) (lf 6510223439)) (lf 16846332147)) (node (node (lf 12282159251) (lf 79171279847440) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399027) (lf 950340894631034892) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288981) (lf 12616958008) (lf 6510288981) (lf 6510288981)) (lf 9445854497302812360920)) (node (node (lf 100616656707719) (lf 105559559241752) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592313) (lf 950367286131720252) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 936853181466918968) (lf 1925349) (lf 1925349)) (lf 141304291885304)))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 136350046027806) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 107761266884616) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 8560172059089269456956) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812293645844612) (lf 3490121) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 13422362682) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 97866467393556) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645)) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638441930803) (lf 7084369471799921393704) (lf 34638441930803) (lf 34638441930803)) (node (lf 679955) (lf 8781415882289246978086) (lf 679955) (lf 679955)) (lf 139104664576213)) (node (node (lf 105014031999119) (lf 864770299735310352) (lf 105014031999119) (lf 105014031999119)) (node (lf 139101174472885) (lf 1004400584444756004) (lf 139101174472885) (lf 139101174472885)) (node (lf 679963) (lf 130854635290686) (lf 679963) (lf 679963)) (lf 14020088513050675347548))) (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 139649252048936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893165191) (lf 7674584201973245181964) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 1153055660998295662) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206973497100812292) (lf 3490135) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133602810945683) (lf 112163608428616) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898132620) (lf 1044916484390191124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735119)) (node (node (lf 3422724115) (lf 1597612) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 7084369478396991160372) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8117540287063797563540) (lf 8560136018197622521894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298276040562678857908)) (node (node (lf 303139) (lf 786456) (lf 303139) (lf 303139)) (node (lf 69823350956063) (lf 14161526846) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 17181769832) (lf 1663131) (lf 1663131)) (lf 9445872513900345131228))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 11677417518) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 1153024868095590412) (lf 119311039013061) (lf 119311039013061)) (lf 66527500509225)) (node (node (lf 43433863553039) (lf 3391851) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412517) (lf 14227865684) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 97867541135396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449976937)) (node (node (lf 117110136283269) (lf 107212987695134) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 954868679756480570) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777815) (lf 140748897321002) (lf 1777815) (lf 1777815)) (lf 66528306077753)) (node (node (lf 1026915284316102788) (lf 819750793317302296) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140200686117023) (lf 122607492333618) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 1153024870645727282) (lf 1040479) (lf 1040479)) (lf 141304358887615))) (node (node (node (lf 40133852274697) (lf 3277117) (lf 40133852274697) (lf 40133852274697)) (node (lf 61027123585067) (lf 116560312827956) (lf 61027123585067) (lf 61027123585067)) (node (lf 5167996939) (lf 129751902421006) (lf 5167996939) (lf 5167996939)) (lf 7449960491)) (node (node (lf 113810124955787) (lf 3424633) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996995733) (lf 9371729702649489375262) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510223437) (lf 1153019372147982372) (lf 6510223437) (lf 6510223437)) (lf 9224480056519836713138)) (node (node (lf 819742003734659206) (lf 95667175669776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 67624059232307) (lf 116007872430092) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510288969) (lf 15570108472) (lf 6510288969) (lf 6510288969)) (lf 1153058410315186392)) (node (node (lf 127005875364007) (lf 116554675683352) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953567420) (lf 1098994320709419076) (lf 12953567420) (lf 12953567420)) (node (lf 1990887) (lf 1098982770468175928) (lf 1990887) (lf 1990887)) (lf 141304157634752)))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378424328) (lf 95668786282536) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8412670172896167502018) (lf 17180983304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 8781587031169715273788) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3359055) (lf 2885804043) (lf 2885804043)) (node (lf 1071952929991475342) (lf 786490) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 114359142055956) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639725)) (node (node (lf 5435957261) (lf 3539327) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 1134999473396072488) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 114360350015526) (lf 1728659) (lf 1728659)) (lf 139104933028021)) (node (node (lf 999903581552427150) (lf 10603446296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 138551351550124) (lf 1098994318561935396) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827037) (lf 127556503011396) (lf 1827037) (lf 1827037)) (lf 14020088509751603462204))) (node (node (node (lf 9463472261) (lf 3522857) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1409082) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 97865930522636) (lf 57729796874309) (lf 57729796874309)) (lf 16040911047)) (node (node (lf 1207006482650996740) (lf 3375457) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1089971177462849682) (lf 138551887888456) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 43435743043599) (lf 7674692292762348781588) (lf 43435743043599) (lf 43435743043599)) (lf 140203773485263)) (node (node (lf 12013707411) (lf 12885426211) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 864790090944610356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729159) (lf 1153029267886997542) (lf 729159) (lf 729159)) (lf 8523800631)) (node (node (lf 1351717) (lf 864777994168942616) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 14161674320) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321749) (lf 17181868148) (lf 6510321749) (lf 6510321749)) (lf 9335178535360133824700))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 113261375242286) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502109321) (lf 81373390077966) (lf 119310502109321) (lf 119310502109321)) (lf 136904835899593)) (node (node (lf 81605370723245044590043146) (lf 3375473) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 64325524332597) (lf 16643981408) (lf 64325524332597) (lf 64325524332597)) (node (lf 8781650092016033906830) (lf 107763145932836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1657385143260479568)) (node (node (lf 954862087049461892) (lf 107214061436974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279119913) (lf 900825485033406528) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827015) (lf 103366038880306) (lf 1827015) (lf 1827015)) (lf 13872496543862660726840)) (node (node (lf 30239724216359) (lf 98962489376792) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551768223) (lf 1098994319501459506) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826975) (lf 1153052358436831282) (lf 1826975) (lf 1826975)) (lf 9445881521099733975230))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026049777679) (lf 139650057355316) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 1071934784022183950) (lf 15772278987) (lf 15772278987)) (lf 15906726091)) (node (node (lf 113811198697607) (lf 3539321) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702322573461) (lf 9371765731446508404766) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 1062939679261130788) (lf 6510223377) (lf 6510223377)) (lf 68727329415253)) (node (node (lf 3825410057) (lf 105562780467216) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 14966439950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 2097208) (lf 5973286937) (lf 5973286937)) (lf 8389615675)) (node (node (lf 1035923583082487942) (lf 92369580261406) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 17181450428) (lf 78074452492296) (lf 17181450428) (lf 17181450428)) (node (lf 1990851) (lf 1044949469739221048) (lf 1990851) (lf 1990851)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 105564391079976) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 7674692286165279014920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 8781713131959281877052) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3375445) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 109964048269376) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960662733) (lf 134150351650836) (lf 130306960662733) (lf 130306960662733)) (lf 130307497500845)) (node (node (lf 114908697059465) (lf 13087637528) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 9371873823335123632168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 17181229094) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461525)) (node (node (lf 6509813785) (lf 12080021528) (lf 6509813785) (lf 6509813785)) (node (lf 35738356244527) (lf 14161362986) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 127557308317776) (lf 1810587) (lf 1810587)) (lf 139105067245805))) (node (node (node (lf 10000375941) (lf 3260715) (lf 10000375941) (lf 10000375941)) (node (lf 128654538801323) (lf 13825835086) (lf 128654538801323) (lf 128654538801323)) (node (lf 99135754527527676485877828) (lf 107761535320076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9076870068535266164902)) (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538930286643) (lf 13690994764) (lf 33538930286643) (lf 33538930286643)) (node (lf 100949364644900102929432590) (lf 1153025968144105492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 131407143362735)) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 927841584031416374) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 104465013653546) (lf 974919) (lf 974919)) (lf 16712130791)) (node (node (lf 10773348927598900822020) (lf 864783491727163416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 69823216672815) (lf 15839420524) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369941) (lf 1044932977064607794) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902398014))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 138550143057966) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769540) (lf 8781397854696597929998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1117020816129425608)) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538661720085) (lf 139654620758136) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465229) (lf 130852890460196) (lf 5436465229) (lf 5436465229)) (lf 202317388120144)) (node (node (lf 3691192343) (lf 136352529055840) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 1117009263874277460) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 129754318340146) (lf 1630359) (lf 1630359)) (lf 141303956283625)) (node (node (lf 88859811120682653817520134) (lf 1116992771199516696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019320927797406) (lf 129756532932664) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 876647) (lf 1044938474622779448) (lf 876647) (lf 876647)) (lf 141304359002361))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105904807) (lf 112162400469046) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388872717) (lf 90169885884436) (lf 44535388872717) (lf 44535388872717)) (lf 16040943787)) (node (node (lf 7600842271574581174410) (lf 3391869) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702322458773) (lf 9371810767442782191646) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 7674692301558441803812) (lf 114912724066449) (lf 114912724066449)) (lf 68727329300565)) (node (node (lf 3959644179) (lf 116557896908816) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026805) (lf 950357387842568212) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885001) (lf 127555966140476) (lf 16711885001) (lf 16711885001)) (lf 16980599027)) (node (node (lf 31338833174565) (lf 100066161770526) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 90169080578056) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 140753058463800) (lf 7047258181) (lf 7047258181)) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 113260301500446) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 765686707202113544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 8781505966376422457404) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3408201) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 138550679928886) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 9002749779680795328532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389501035)) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 810740298346299432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912656949392) (lf 1153049058962374692) (lf 114912656949392) (lf 114912656949392)) (lf 139104933028083)) (node (node (lf 4228112399) (lf 711647912404434960) (lf 4228112399) (lf 4228112399)) (node (lf 1423205656064114740) (lf 1098994317488193556) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1007709) (lf 114361960628286) (lf 1007709) (lf 1007709)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3326245) (lf 4630585349) (lf 4630585349)) (node (lf 127554691563656) (lf 11275075624) (lf 127554691563656) (lf 127554691563656)) (node (lf 15503794375) (lf 78074720927756) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 1153052360450097232) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3359063) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 136352327729216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707854109071898132676) (lf 1153019371074240532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449960527)) (node (node (lf 114358941237388) (lf 13087014936) (lf 114358941237388) (lf 114358941237388)) (node (lf 135802505322675) (lf 864786790262194222) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206597) (lf 936839987327336486) (lf 134705007206597) (lf 134705007206597)) (lf 9298276040563618382004)) (node (node (lf 6509764625) (lf 13690830872) (lf 6509764625) (lf 6509764625)) (node (lf 69823350956087) (lf 1826872) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 129757942218856) (lf 2056403) (lf 2056403)) (lf 141304224522429))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 17047060606) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 17181016076) (lf 110514274869385) (lf 110514274869385)) (lf 8121032777)) (node (node (lf 918828891447050372) (lf 3228003) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661834773) (lf 13825212494) (lf 33538661834773) (lf 33538661834773)) (node (lf 113813078204559) (lf 91270471270436) (lf 113813078204559) (lf 113813078204559)) (lf 1144045712696787118)) (node (node (lf 10182836929063844724740) (lf 16644595832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772715033) (lf 9150449851752004452406) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 1062942977796014122) (lf 1827033) (lf 1827033)) (lf 17114783927)) (node (node (lf 99517413499013) (lf 11543511064) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117047) (lf 16376389748) (lf 140200686117047) (lf 140200686117047)) (node (lf 138553297895628) (lf 7010609522600271380530) (lf 138553297895628) (lf 138553297895628)) (lf 141304358985919))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 109963242962996) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 104463134605326) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1117020815994978472)) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593337380) (lf 6715398556030482104350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465169) (lf 8707664933691781955620) (lf 5436465169) (lf 5436465169)) (lf 16443662515)) (node (node (lf 10671546503) (lf 86871082516496) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399019) (lf 14161117196) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 12751192120) (lf 5973385289) (lf 5973385289)) (lf 1153058410315284712)) (node (node (lf 127005875314855) (lf 1116998268757737496) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575929) (lf 1071972722408276028) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 1044939574134423608) (lf 1990885) (lf 1990885)) (lf 1157564759124410560)))) (node (node (node (node (lf 1138821) (lf 3424531) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 138549069316126) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 114358336749576) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1153029269363392572) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 131404458745999) (lf 13690830906) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323595) (lf 9932570644) (lf 130306155323595) (lf 130306155323595)) (lf 8389501005)) (node (node (lf 5435957263) (lf 3441023) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796967) (lf 819747497601056808) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 11140530214) (lf 1745107) (lf 1745107)) (lf 139104664576181)) (node (node (lf 999886538786652302) (lf 7527172381168909221904) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139101174472877) (lf 116009483042852) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007691) (lf 134153170223166) (lf 1007691) (lf 1007691)) (lf 14020088513050675347516))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 11678351406) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15503777927) (lf 8560027917512914272268) (lf 15503777927) (lf 15503777927)) (lf 15638257863)) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602945163411) (lf 113263120072776) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854107422429315212) (lf 1071938082557067284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523735087)) (node (node (lf 82814444134824463330082835) (lf 13087703092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 819754094670823476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406036) (lf 8781496947082539794470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 319523) (lf 16643981336) (lf 319523) (lf 319523)) (node (lf 34638576148527) (lf 14966833214) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056347) (lf 130857722298476) (lf 2056347) (lf 2056347)) (lf 9445872513900345131196))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 103915460010125) (lf 105564793733166) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 7674701295563557027852) (lf 128107132035269) (lf 128107132035269)) (lf 136904835915977)) (node (node (lf 43433863667727) (lf 3244397) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412501) (lf 136353669906516) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 11006312484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449976913)) (node (node (lf 98966046916740) (lf 107213658783784) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953542169) (lf 1116998268757737530) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728711) (lf 7010609518202224869418) (lf 1728711) (lf 1728711)) (lf 13872496543863466164312)) (node (node (lf 1026919682362613892) (lf 95663954444312) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 105015642808479) (lf 950362887414054962) (lf 105015642808479) (lf 105015642808479)) (node (lf 778271) (lf 8781505960878864318514) (lf 778271) (lf 778271)) (lf 140204578824383))) (node (node (node (lf 40134926016521) (lf 3309885) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 12080382004) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 134149948997646) (lf 13893214411) (lf 13893214411)) (lf 109412288176133265261412394)) (node (node (lf 113811198697611) (lf 3449251) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702859460787) (lf 819741997492781086) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448785) (lf 846766893926121508) (lf 5436448785) (lf 5436448785)) (lf 2007157)) (node (node (lf 1677893641) (lf 98965710602256) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115755) (lf 950362884863918092) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 15838576696) (lf 8120967257) (lf 8120967257)) (lf 1153058410180968664)) (node (node (lf 127005338427527) (lf 1117009263874179096) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922748) (lf 1099008065611399276) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 140750239547448) (lf 1892547) (lf 1892547)) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 98967321215016) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 846751500763332616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 8707908141265799938108) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 16643981370) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 127553281785876) (lf 121510062301381) (lf 121510062301381)) (lf 130307900154029)) (node (node (lf 5435957257) (lf 13087408144) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 1144006672785031208) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 127554489745446) (lf 1744981) (lf 1744981)) (lf 136905641205973)) (node (node (lf 8191210140077751713934) (lf 11274616856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138551150149804) (lf 1099000915631702052) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810643) (lf 129755526299716) (lf 1810643) (lf 1810643)) (lf 141304224768245))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664843) (lf 12886310976) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535120437257) (lf 9395699724) (lf 44535120437257) (lf 44535120437257)) (lf 16040911015)) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 133052988022930) (lf 139651399532616) (lf 133052988022930) (lf 133052988022930)) (node (lf 100949364644900102929465414) (lf 9002857866071852417044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485231)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 9150449850652492824628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 8560226090190170095654) (lf 974937) (lf 974937)) (lf 7986798647)) (node (node (lf 10773132748219717271556) (lf 86867861291032) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 69823216705583) (lf 14966980688) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 846774590507515954) (lf 6510321741) (lf 6510321741)) (lf 9445872510601273245884))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 116559910174766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 90169483231246) (lf 128106595131529) (lf 128106595131529)) (lf 136904835899561)) (node (node (lf 81605370723245044590043142) (lf 3408241) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 31339638464533) (lf 16912449632) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 114360215797796) (lf 1712209) (lf 1712209)) (lf 202317522370664)) (node (node (lf 116560313360516) (lf 107214598307894) (lf 116560313360516) (lf 116560313360516)) (node (lf 66524279119897) (lf 954868680561950784) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023647) (lf 104465550524466) (lf 2023647) (lf 2023647)) (lf 13872496542763149099064)) (node (node (lf 88858040197222780681601030) (lf 1116991671687872536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019871287656622) (lf 1099000916571226162) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944728738600517712) (lf 1153055656971763762) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61027123585039) (lf 12214288438) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893197963) (lf 140747018272782) (lf 13893197963) (lf 13893197963)) (lf 15906726059)) (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996881045) (lf 864777994169171998) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858317001) (lf 1071946878650089508) (lf 114912858317001) (lf 114912858317001)) (lf 68727597867093)) (node (node (lf 84628054252196339615170568) (lf 109960827043856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 950349691261059092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 104466221613116) (lf 8120901657) (lf 8120901657)) (lf 8523833403)) (node (node (lf 1035927981128999046) (lf 11544018974) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 565315) (lf 6272559592575707807752) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 1098992666072973368) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 92919873962120) (lf 109962437656616) (lf 92919873962120) (lf 92919873962120)) (node (lf 1630279) (lf 8560136001704948105224) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1153052359107919932) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403045515) (lf 3391829) (lf 10403045515) (lf 10403045515)) (node (lf 63225610018867) (lf 112163071557696) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510062301325) (lf 17181081620) (lf 121510062301325) (lf 121510062301325)) (lf 139104127393965)) (node (node (lf 114908697043081) (lf 107214463729688) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104703966975552176150) (lf 9372080988917983051816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 801731996895559718) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461493)) (node (node (lf 4362330129) (lf 12214255640) (lf 4362330129) (lf 4362330129)) (node (lf 35738356244511) (lf 14966669354) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 129756331606096) (lf 1827019) (lf 1827019)) (lf 139105067245757))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438154) (lf 14228488276) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 99135754527527676485877768) (lf 114358605185036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1908841)) (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 136353133035596) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858300615) (lf 9002947938064399990804) (lf 114912858300615) (lf 114912858300615)) (lf 140203773255855)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 100062001053750) (lf 66524279136309) (lf 66524279136309)) (node (lf 581655) (lf 17181261866) (lf 581655) (lf 581655)) (lf 16712130743)) (node (node (lf 99517413531813) (lf 1116985074618007576) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672799) (lf 15839518828) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 1062947375842525234) (lf 8389369933) (lf 8389369933)) (lf 14093884496544365527102))) (node (node (node (lf 11208351879) (lf 3277113) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 139649654702126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 6936741461720796839950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117020816129425576)) (node (node (lf 87420906365063) (lf 3506545) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299813) (lf 139654889193596) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412361) (lf 134151425392676) (lf 53331750412361) (lf 53331750412361)) (lf 1990771)) (node (node (lf 3691175955) (lf 9663873040) (lf 3691175955) (lf 3691175955)) (node (lf 66524279021593) (lf 14161084424) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 130853829984306) (lf 2023575) (lf 2023575)) (lf 141303956283609)) (node (node (lf 100617059377319) (lf 900825483422728216) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 134154579509304) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1071960072789655608) (lf 942187) (lf 942187)) (lf 141304359002305))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 113261912113206) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 6567779561946705330196) (lf 59928820162573) (lf 59928820162573)) (lf 16846250155)) (node (node (lf 7600842271574581174406) (lf 3416479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 846776247694688404) (lf 9371873817837565493278) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912791199944) (lf 8560136017098110894116) (lf 114912791199944) (lf 114912791199944)) (lf 68727329169461)) (node (node (lf 10671579283) (lf 9664462864) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311931) (lf 116008409301012) (lf 68723839311931) (lf 68723839311931)) (node (lf 136354006204616) (lf 129754989428796) (lf 136354006204616) (lf 136354006204616)) (lf 16980599019)) (node (node (lf 22542605918217) (lf 10603675678) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 738665109437841416) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 140753326932024) (lf 7047258149) (lf 7047258149)) (lf 3227913))))) (node (node (node (node (node (lf 155659) (lf 3293453) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 116558836432926) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 9127264264) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1153025970828460092) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 3424585) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015105872015) (lf 139650191573046) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1153011674492731412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315742797)) (node (node (lf 44531361898509) (lf 3359103) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319459988) (lf 9150395800859894513704) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696403) (lf 1153055656032239652) (lf 696403) (lf 696403)) (lf 136905641320661)) (node (node (lf 86441664369572064459407374) (lf 9371702673355143708688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656265465908) (lf 14966620196) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 761883) (lf 127556100358206) (lf 761883) (lf 761883)) (lf 68727329366077))) (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 81373255860236) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 1153051262549065832) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 138551351017536) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117504253868195217548) (lf 846758097833099284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960495)) (node (node (lf 114358941237384) (lf 13087522846) (lf 114358941237384) (lf 114358941237384)) (node (lf 135801968418983) (lf 1144009971319914542) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1044926379994841126) (lf 134704470204565) (lf 134704470204565)) (lf 9150688575524852891828)) (node (node (lf 6510092313) (lf 13825064984) (lf 6510092313) (lf 6510092313)) (node (lf 35738356146207) (lf 14161510460) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728667) (lf 130857453863016) (lf 1728667) (lf 1728667)) (lf 139104664527037))) (node (node (node (lf 7231862348606289805445) (lf 3277107) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 98967723868206) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 1044912086343680012) (lf 128107132035271) (lf 128107132035271)) (lf 8121032745)) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 138552290541646) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532717199) (lf 6936723459416915230756) (lf 131405532717199) (lf 131405532717199)) (lf 1144045712428351662)) (node (node (lf 10182981059645083369476) (lf 16913031292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 9371810780636921724982) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777863) (lf 1071950177184972842) (lf 1777863) (lf 1777863)) (lf 16577781943)) (node (node (lf 125906229502117) (lf 136350985551896) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691307167) (lf 2097375) (lf 106115691307167) (lf 106115691307167)) (node (lf 794719) (lf 8781496953679609561138) (lf 794719) (lf 794719)) (lf 141304358953199))) (node (node (node (lf 1122313) (lf 3178813) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 112162266251316) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 107761669537806) (lf 1663051) (lf 1663051)) (lf 1925227)) (node (node (lf 113811198713999) (lf 3375481) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 783713200473751582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 8781451909986754379812) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 12282224791) (lf 92368640737296) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487979) (lf 14966423564) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 13153894456) (lf 8120901717) (lf 8120901717)) (lf 1153058410315284696)) (node (node (lf 127004935774343) (lf 1135012667535654936) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702584) (lf 1098994320172548156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1062953972912341048) (lf 1876163) (lf 1876163)) (lf 141304291885248)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 139648580960286) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125908377247941) (lf 127552476479496) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8560226102284798001212) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 13825065018) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 103364025614356) (lf 114912724082829) (lf 114912724082829)) (lf 13429788191944845590604)) (node (node (lf 1140957193) (lf 3473791) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796951) (lf 9150404808059149271080) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728707) (lf 103365233573926) (lf 1728707) (lf 1728707)) (lf 139104933028069)) (node (node (lf 999903581552459926) (lf 900799096754339856) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 122606552809508) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007643) (lf 17181425726) (lf 1007643) (lf 1007643)) (lf 14020088513050675216444))) (node (node (node (lf 4630683653) (lf 3424553) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 12081004596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8486430125394151096454) (lf 8781388846397831544844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257831)) (node (node (lf 1207006482650996746) (lf 3391835) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 100067639189650) (lf 116561655005256) (lf 100067639189650) (lf 100067639189650)) (node (lf 8707854109071898083468) (lf 1098959680723943444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449731119)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 9150404814656219037748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9002984002601856041108) (lf 8781505954281794551846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523817079)) (node (node (lf 352291) (lf 16912449560) (lf 352291) (lf 352291)) (node (lf 34638576148511) (lf 14161576004) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 17181802604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345000124))) (node (node (node (lf 2617368583) (lf 3506485) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 109962840309806) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 8560145011103226118156) (lf 114912455598217) (lf 114912455598217)) (lf 136904835915945)) (node (node (lf 81604190059559036492267526) (lf 3309933) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 138552693194836) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297806) (lf 103365099356196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449944145)) (node (node (lf 116558232961156) (lf 1144021519011135528) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023605) (lf 1135012667535654970) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023635) (lf 8560226092389193351210) (lf 2023635) (lf 2023635)) (lf 13872496543863466164280)) (node (node (lf 1026919682631049348) (lf 819754091852234776) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200551833775) (lf 950367285460631602) (lf 140200551833775) (lf 140200551833775)) (node (lf 1827023) (lf 1153025970157371442) (lf 1827023) (lf 1827023)) (lf 140204310388927))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 136351522422836) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 17181032462) (lf 15772262603) (lf 15772262603)) (lf 16040960235)) (node (node (lf 96217938911367) (lf 3473785) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 7084369466302363254814) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 936838887815708708) (lf 6510223433) (lf 6510223433)) (lf 66528306159701)) (node (node (lf 3825410069) (lf 100065222246416) (lf 3825410069) (lf 3825410069)) (node (lf 94902964506261946789871642) (lf 1098994316951322636) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288921) (lf 15972810808) (lf 6510288921) (lf 6510288921)) (lf 2056315)) (node (node (lf 819750800968704134) (lf 136347495694360) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 140750441922748) (lf 140753461993582) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1044942872669356088) (lf 1990891) (lf 1990891)) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 1044909887320424456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 8781695117560772362300) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664227982) (lf 16912449594) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 129752305074196) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590605)) (node (node (lf 79724190736521) (lf 1597464) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 9150449844055423057960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 129753513033766) (lf 64327135043605) (lf 64327135043605)) (lf 136905641205941)) (node (node (lf 2080579601) (lf 1409048) (lf 2080579601) (lf 2080579601)) (node (lf 1564735) (lf 14161330214) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 130855037943876) (lf 1810635) (lf 1810635)) (lf 141304224768237))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 13423181896) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259970569) (lf 103363488743436) (lf 57729259970569) (lf 57729259970569)) (lf 16577781927)) (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 133053122240658) (lf 113263388508236) (lf 133053122240658) (lf 133053122240658)) (node (lf 100948774286038799349235726) (lf 1153024868632461332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773452495)) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 9298113875234985246772) (lf 35737953558581) (lf 35737953558581)) (node (lf 729111) (lf 11408965674) (lf 729111) (lf 729111)) (lf 16712130803)) (node (node (lf 10773348927599102173218) (lf 810740295393411096) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 69823216705567) (lf 15570985064) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 855781789896474674) (lf 8389402717) (lf 8389402717)) (lf 2089087))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 11677728814) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668971721) (lf 91268994875406) (lf 128107668971721) (lf 128107668971721)) (lf 128108474212521)) (node (node (lf 87420906365067) (lf 3441009) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 17046683744) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523156041) (lf 127554355527716) (lf 44535523156041) (lf 44535523156041)) (lf 202317522370640)) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 918844281589432392) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 114361155321906) (lf 1826967) (lf 1826967)) (lf 141303956300021)) (node (node (lf 88859811120685952419553314) (lf 864791188308672536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1144019871287656606) (lf 116011093688376) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 855787287454646328) (lf 843877) (lf 843877)) (lf 9445881518900173848766))) (node (node (node (lf 92918464454791) (lf 3473729) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567594819598) (lf 105565330604086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634004080183119200394) (lf 7010609502809062080526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846282987)) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460773) (lf 927828389891883038) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858316945) (lf 1098968476816965668) (lf 114912858316945) (lf 114912858316945)) (lf 68727597867061)) (node (node (lf 1269787) (lf 112159850332176) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 14161182740) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 107764756545596) (lf 14564368585) (lf 14564368585)) (lf 8255266875)) (node (node (lf 1035927981531652230) (lf 95668115193886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1614019) (lf 6936642379230459625480) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 140751447654456) (lf 7315726437) (lf 7315726437)) (lf 3514795)))) (node (node (node (node (lf 873778601320824964) (lf 3227941) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127554691580068) (lf 112161460944936) (lf 127554691580068) (lf 127554691580068)) (node (lf 5302198343) (lf 1153024867827154952) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 1153035866970128452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 113262583201856) (lf 32439284424723) (lf 32439284424723)) (node (lf 130306155323533) (lf 801722101290909716) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930598604)) (node (node (lf 79724123619464) (lf 107214597963800) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 139649520484410) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 8781451911086266007590) (lf 134704738771141) (lf 134704738771141)) (lf 139104664330421)) (node (node (lf 6509813777) (lf 475160) (lf 6509813777) (lf 6509813777)) (node (lf 69823350956091) (lf 14161428530) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 130855843250256) (lf 2056415) (lf 2056415)) (lf 141304224719085))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (node (lf 128654404575370) (lf 1409120) (lf 128654404575370) (lf 128654404575370)) (node (lf 99135754527527676485861384) (lf 129751768203276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121032807)) (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579221) (lf 138552156323916) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405666967751) (lf 1153049057888632852) (lf 131405666967751) (lf 131405666967751)) (lf 1144045712696983758)) (node (node (lf 46730922074131) (lf 786467) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 1135007169977466934) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 8781451913285289263146) (lf 974871) (lf 974871)) (lf 17114783987)) (node (node (lf 95119098552453) (lf 11543199768) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216607263) (lf 15973638254) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832804045) (lf 1071954575231483954) (lf 14832804045) (lf 14832804045)) (lf 14093884494345342271550))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 100067638165556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560226109437932765320) (lf 97866064740366) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1049465172316979368)) (node (node (lf 96216999387271) (lf 3359091) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299797) (lf 6420223629252828135454) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436465225) (lf 17181212708) (lf 5436465225) (lf 5436465225)) (lf 7852679219)) (node (node (lf 3691241495) (lf 711647907975200784) (lf 3691241495) (lf 3691241495)) (node (lf 94298575369917379513745432) (lf 14966390792) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9076798002143725928598) (lf 134152364916786) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641238745)) (node (node (lf 96218610196615) (lf 918839882200645656) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356260921) (lf 134155384815672) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 1098981670956531768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358969537))) (node (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971431) (lf 116560447045686) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 738671706507608084) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 7600842271574514024582) (lf 3441021) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675319574692) (lf 783718698031890472) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 941365585509941392) (lf 8781496945983028166692) (lf 941365585509941392) (lf 941365585509941392)) (lf 112434676557187077582389300)) (node (node (lf 10671579275) (lf 136349106503696) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860085) (lf 950362885400789012) (lf 68723570860085) (lf 68723570860085)) (node (lf 778333) (lf 130854501072956) (lf 778333) (lf 778333)) (lf 17114816755)) (node (node (lf 57727112241189) (lf 105563719991326) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 8560027915313891016712) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 140753461166136) (lf 7852630117) (lf 7852630117)) (lf 3293449))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 10603986974) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 104462731952136) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 7674728343549600366652) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458746023) (lf 12885426234) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 765693304271880212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389501029)) (node (node (lf 1140973577) (lf 3383707) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 819747495050919976) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 6936741474914936373286) (lf 942163) (lf 942163)) (lf 136905641320629)) (node (node (lf 105014032031887) (lf 7379562399781945344016) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 950357388916310052) (lf 106115557138605) (lf 106115557138605)) (node (lf 680011) (lf 129755123646526) (lf 680011) (lf 680011)) (lf 68726792364093))) (node (node (node (lf 2483134469) (lf 3211559) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503843527) (lf 90169349013516) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1153055660595642472) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 139650862661696) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707800064226900869260) (lf 936830091722686484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449927727)) (node (node (lf 114358941221000) (lf 13087604776) (lf 114358941221000) (lf 114358941221000)) (node (lf 135802505322663) (lf 9371810776238875213870) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 7010609516003201613862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298262528114529304756)) (node (node (lf 6510092305) (lf 14227767320) (lf 6510092305) (lf 6510092305)) (node (lf 69823350956079) (lf 14966816828) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056395) (lf 134155988795496) (lf 2056395) (lf 2056395)) (lf 139104664395965))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 130304812884139) (lf 100067235512366) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147913) (lf 140746884055052) (lf 128106595147913) (lf 128106595147913)) (lf 7047028777)) (node (node (lf 43432789811215) (lf 3342691) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 139651802185806) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532684431) (lf 8560036937906308562980) (lf 131405532684431) (lf 131405532684431)) (lf 9372022478413690945710)) (node (node (lf 117110136283283) (lf 17047249022) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136281) (lf 9371873831031705026614) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 1098971775351849002) (lf 2023641) (lf 2023641)) (lf 2039929)) (node (node (lf 810742502202318980) (lf 139649520484376) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200686117039) (lf 116010422566962) (lf 140200686117039) (lf 140200686117039)) (node (lf 778319) (lf 9002857882564526833714) (lf 778319) (lf 778319)) (lf 141304358953151))) (node (node (node (lf 22541666230281) (lf 3244349) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743823) (lf 113261777895476) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302231115) (lf 114358739402766) (lf 5302231115) (lf 5302231115)) (lf 7315742763)) (node (node (lf 96217938911371) (lf 3408249) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996995749) (lf 7084333437505344225310) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 9002812838871671652388) (lf 5436448841) (lf 5436448841)) (lf 16846315699)) (node (node (lf 12282159239) (lf 11543904272) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487963) (lf 950357387305697292) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385241) (lf 13959299128) (lf 5973385241) (lf 5973385241)) (lf 1121531563521933528)) (node (node (lf 100617059360903) (lf 1144019866924613656) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744829) (lf 140752455188542) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925351) (lf 1071961172301299768) (lf 1925351) (lf 1925351)) (lf 141304291852480)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440712) (lf 11544100904) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 117111747289221) (lf 130851011411976) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 8707800054874742849596) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3490125) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 14227767354) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 107762072190996) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639757)) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 92365419659304) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990867) (lf 104464745218086) (lf 1990867) (lf 1990867)) (lf 139104933028053)) (node (node (lf 999903581552459918) (lf 918813495263854608) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138551351550132) (lf 950362886474530852) (lf 138551351550132) (lf 138551351550132)) (node (lf 104576584825608356753915930) (lf 114362363281476) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050138345532))) (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 12215222326) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1646665) (lf 91268860657676) (lf 1646665) (lf 1646665)) (lf 16577847527)) (node (node (lf 1207006482449645572) (lf 3318163) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 133053122248883) (lf 13422559304) (lf 133053122248883) (lf 133053122248883)) (node (lf 1695823) (lf 140747420925972) (lf 1695823) (lf 1695823)) (lf 69826438094895)) (node (node (lf 10403094675) (lf 1597498) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 7527136372163099492404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 1153025969352065062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147447)) (node (node (lf 417827) (lf 17046683672) (lf 417827) (lf 417827)) (node (lf 69823216705591) (lf 14966882372) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 17181818990) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 112161863598126) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1153052355886694412) (lf 128107668906181) (lf 128107668906181)) (lf 128108608430249)) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286613) (lf 139652204838996) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125265038) (lf 104464611000356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7315726417)) (node (node (lf 116560313360530) (lf 954870335063883822) (lf 116560313360530) (lf 116560313360530)) (node (lf 31339638497305) (lf 1144019866924613690) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728663) (lf 11945836594) (lf 1728663) (lf 1728663)) (lf 13872496543863466033208)) (node (node (lf 1368103) (lf 864790088797028376) (lf 1368103) (lf 1368103)) (node (lf 140200551833759) (lf 1062965522482430002) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 1153049059901898802) (lf 2089183) (lf 2089183)) (lf 9445881521099734106334))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61027123585063) (lf 138550545711156) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 8781451897892126474254) (lf 13758980235) (lf 13758980235)) (lf 16846266603)) (node (node (lf 113810124955783) (lf 3506553) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573477) (lf 7600878300367170224158) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 1044925280483213348) (lf 5436416017) (lf 5436416017)) (lf 66528306159669)) (node (node (lf 31337759285257) (lf 9664151568) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 14161133582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901705) (lf 16375513144) (lf 8120901705) (lf 8120901705)) (lf 8523849851)) (node (node (lf 1035927981531660455) (lf 138546787385368) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 17181450430) (lf 76974940848136) (lf 17181450430) (lf 17181450430)) (node (lf 1925315) (lf 140750642249784) (lf 1925315) (lf 1925315)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 11274764328) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 7231970428395444469768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1153049060572987452) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 17046683706) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 130851816718356) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590573)) (node (node (lf 114908697059469) (lf 107212987154456) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855654) (lf 9298086847040151207976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 130853024677926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641074869)) (node (node (lf 4362330137) (lf 11677319192) (lf 4362330137) (lf 4362330137)) (node (lf 35738356244535) (lf 14966636582) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 17181474884) (lf 2056413) (lf 2056413)) (lf 141304224768189))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498123) (lf 13691617356) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729796874249) (lf 104463000387596) (lf 57729796874249) (lf 57729796874249)) (lf 15503777959)) (node (node (lf 112711552835723) (lf 3473761) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 8781505944386189901844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452463)) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 864791188308705334) (lf 31339772813353) (lf 31339772813353)) (node (lf 680007) (lf 103365502009386) (lf 680007) (lf 680007)) (lf 17114800375)) (node (node (lf 10773348921001831055364) (lf 819747494782369816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638307647519) (lf 15571083368) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 936846584397103154) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902529118))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 136351119769646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 6936723447322287325198) (lf 128107132035209) (lf 128107132035209)) (lf 136904835670185)) (node (node (lf 96216999387275) (lf 3457393) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 138555109113976) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412365) (lf 129753378816036) (lf 53331750412365) (lf 53331750412365)) (lf 202317522337872)) (node (node (lf 2080579607) (lf 107215269396544) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023593) (lf 7822347338732888768584) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 127555295051826) (lf 2023623) (lf 2023623)) (lf 141303956300009)) (node (node (lf 88859811084653856798556166) (lf 100062001020952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019871287591070) (lf 116011630624824) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 876645) (lf 936852081955274808) (lf 876645) (lf 876645)) (lf 9408965512754617893054))) (node (node (node (lf 110510650499207) (lf 3506497) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943849737030778894) (lf 109963377180726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 8560226076996030562318) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859460757) (lf 1144001175226892318) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858284177) (lf 140748494667812) (lf 114912858284177) (lf 114912858284177)) (lf 66528305913909)) (node (node (lf 3959676955) (lf 113259361976336) (lf 3959676955) (lf 3959676955)) (node (lf 1548349) (lf 14966489108) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 114361826410556) (lf 16711885013) (lf 16711885013)) (lf 17114833147)) (node (node (lf 1384489) (lf 98966650126366) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 8559955857719852957704) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1062977062656868408) (lf 7852597349) (lf 7852597349)) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 113260972589096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302181895) (lf 1153025967338799112) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 1153049061109858372) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 116561118134336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306960629957) (lf 6936777493816350752788) (lf 130306960629957) (lf 130306960629957)) (lf 1135037413930598572)) (node (node (lf 936828446616682632) (lf 109964249595928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642841255) (lf 819750793585803310) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 846767993437749286) (lf 119311307415701) (lf 119311307415701)) (lf 9298276040563618513108)) (node (node (lf 6510092319) (lf 12885426200) (lf 6510092319) (lf 6510092319)) (node (lf 35738356211759) (lf 14966734898) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 134154378182736) (lf 1826971) (lf 1826971)) (lf 141304224719037))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 128654538793098) (lf 16644407416) (lf 128654538793098) (lf 128654538793098)) (node (lf 114912455614661) (lf 130851279847436) (lf 114912455614661) (lf 114912455614661)) (lf 7047274569)) (node (node (lf 112711552835717) (lf 3162467) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 139651667968076) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967695) (lf 1153052356423565332) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983726)) (node (node (lf 46730922074117) (lf 786499) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558553) (lf 1144014369366425654) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 882798990016839722) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880247)) (node (node (lf 125905692598437) (lf 109962706092056) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691372719) (lf 15973736558) (lf 106115691372719) (lf 106115691372719)) (node (lf 16980353237) (lf 1098976173398360114) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718))) (node (node (node (lf 11208417415) (lf 3391803) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 12080070708) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 9529917454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150634525732254580904)) (node (node (lf 113809185431687) (lf 3228021) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 756691602709479454) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 801730897383931940) (lf 44535523123217) (lf 44535523123217)) (lf 111830139851395719213236274)) (node (node (lf 10671546515) (lf 864770297587499024) (lf 10671546515) (lf 10671546515)) (node (lf 94300641436780481776877608) (lf 950362884595482632) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1777753) (lf 17181327410) (lf 1777753) (lf 1777753)) (lf 141303956185305)) (node (node (lf 127005338443943) (lf 954868679756480536) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592317) (lf 855787288863948860) (lf 4362592317) (lf 4362592317)) (node (lf 1892581) (lf 140750105313336) (lf 1892581) (lf 1892581)) (lf 141304224751809))) (node (node (node (lf 110512261111941) (lf 3260741) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105904783) (lf 12214599734) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947140) (lf 6936714443421567451156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224444023324234301610)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574676) (lf 9371729708147047514152) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912791199888) (lf 9002857874867945439268) (lf 114912791199888) (lf 114912791199888)) (lf 112434528969722038816768052)) (node (node (lf 86871821664394) (lf 138548129792016) (lf 86871821664394) (lf 86871821664394)) (node (lf 68723839311925) (lf 950367283447365652) (lf 68723839311925) (lf 68723839311925)) (node (lf 761939) (lf 134153036005436) (lf 761939) (lf 761939)) (lf 17114816747)) (node (node (lf 31338833174537) (lf 109961766567966) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 91268592222216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 140753863868472) (lf 7315693637) (lf 7315693637)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p30117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e46282813b0a35228645d88a09123241c4484f8f8c4e1af27c5c5c90e5a3e2a7c6c3b91ee93e2e35586d70f7a3c14468452b8a1614aa7c4c5350a660c72293c50b0a4d3b862858ee09f0f19242b7806b083a137c21d4f85880e129a46bc8d911ad3e0e2e087a89f0319143a84f7f8b9e1f6439b87d09d3f142c2df871d1d3d14ae387852a9efb17ac00e4f7b83a2343a7bcc851116138fe689820b1c7d3dde2e087ae9eeb074418e4f7384ea3dc6486883f91b220fa47cc74f06570cac47c4f6f913a21c27b6cf5d0e9d3dae0a4814700393da6321843a9ecf16fc3d84f6588d616b2195c8fb11cd0ca6194855b06553d8e3b886f51ec30df43c64f498e86173c3ed8f489ebf11ac2814f0d8b3216447864f5d9c8e239a7adc6f70e9d3bee3968efa9eb30c647abc37110a63d5647d885e9ea714141fe85169e031dbc7804851920e2142359c6b31e9939c673888509ea33c144724f4f883a228e48388a30a7d3d3639e87410be521e643d88789e97243444ac8d911293d263bb87d09e8f1c742df87ac9e8b0a5c0ac83189c671cbc19d8e329e8715bc7a0c6430ea13c4e2e483bd1e253cfe2b484ed0ba53cf60718e429e771de43d64f398ba20f047878ee302f60072295c5bf0a553cde0728e429e6b0c6442ac8eb10a93cce45a881391d6204a798c7390e6a17ca797c8fb11f21e3a776ceed1209237e47188de9e5b173c1e487d10b560632795c77f0efa17ca794c50f0efa1ba2419c50b10653c9e1358d7c9e4b038c2654f238a1616f42954f218a1614aa293c4050a4d3c7e27a846b09493c762858526917322ec45c4f1b82620ab278cc6b30d6e17ca78bc7070e2a17ca78ac77106f61e321f5c7dd07920faa6e1c2991b853c4e35587ba9e230ce418c4f0f8ba20f04786c16503193c2e0be80d50315216643d88589e1322e445d8876847719cc11d4f0791623c1648389049e07172439883a30f713c062e4873107761ee277fc3ab1b993bf62108460913b23ec47c489b913a1e3447588fc85cb0a641724883887a226c47d88829df717243b78eeb0f723be647c8ef791f6242277ac6270f9d225e44b88f89de7142c3898e4b0be53bc6381870d0be5206645d88189ddf22e445d88ee9ddb241c4374eeb8ede1e32774c7371dcf1c5c772c5770ec93b8e0be818c836f00bc0db4ee18b7a101429446378c6e18d42ae4edf8cf21afa76ec7430fa13ab631b8eac9db717b409b82b29db308d42f948159176205276bc6090cb5197e306844f0cbd3b562bc87649da719cc04b824904793b1631986be9d4b02842d6481d9d4a207241ac5790ab9209e39b8766904b185c390425b8cda096a2ebc66904d6024411645d5809a098c0d485d703ae17542ec81b51d8a3b322ebc1a9104a209c47988f5103620d40da85d71d9921a646788689da3189c35f4ecf82620bc47394ecd8122098c1164ecb8e763b262bc86570ecd3b1e1f9847d08053b16256881a9d87231c40d4ec18846118275fc9f713323af60cc8a6a9d7704c401c814a9d73109400e4eb787e614542004eb58bce17b40fa8013056909a633482689d67004400b81f50bd20ad2758c1a90c0a0b6c0da4eaf8aea1572756c06103e5393e0208e4e8ed71b8c15747638ec6151c3b54e398c66016c71c480191ea2002738c90711c91fbe41b87ef1ce13aae2f686be9d5319e411c4e998c4e3a623f5c7eb000d3a9e30a869e9d4b238c4334ea38cf616b2465c8e311953a861f986030a2a100a407c80f11c6200a74fc5750a553a7624f848f0b59210647988408f67169c25447ab8f56165c3d9441987ea106274dc0610ab93a663e486be9d2f189c32e4e958c4e196a749c87f11c3233c4704e918076092c0e34e8f80b607c2746c09d0d89231e47988249053010c30d81ca8fdf1fbc41447f38bba1fcc46344c787ee0174263863108593a2e34e8e898cde19c42d64e8782ce0cc2742c6e30e4121163cf87590e411fc63f888449d070fd4021861b08293a063e487e69cff0fd4021861b082d20ce2bb852c895b23cc41944a7895a165425348cd8d1a02bc4668805915e201273ec8031cf7238c43e41c98086186c0e44e7991c6207273bc601005606e273ac1311ce71b8c15948c38fde230c2ee4e71835a013413181d69cdf189c32c40fb8c261ea207cc0f9002203ea736c35706820d644db4e6b868a0d6c4ea4e69814616b2733c6e30c161c7a732c09d1cc719cc11f4e618c6619b43634e5f91d223ac439488791da198e46c88868cc3198c2ef86609c8317347204e5d84fa396a227c44f0882157272dc6790d8139665d78bad0ab9395e6b486cf1ad5395672586bc9ca738ec0c98e5182fa0072231c423084a07d222ec4630a8a1172727c3f50a4a185c20c4e4d8f8e1f9a725c6770cea16b2724c8b31c8f23ec44d4e4582fa029244bc8fb1165120623384808feb1fd444b4e438b9a108423584f30995390621084ce9c7f2ffc602820118191b1633c823e8d871b142f386c29c7b1d142f94e3b82be05ec0c94e39851207d234ac60b0cb11a3e34786950be538de34886970be538d619a83971c670a6418c4e318ae60d1c3a74e138d9a1b2c7094e2f831a05ec0a54b2d9c5e2cb45a18339166538be4f189d9066a274a596c34b067e2cb204cc095013216b2134c1ad04d20d8c1154e2d82620ac2715c1a9036d) (ReplayFast.packedGroup 6 0x1b02840ce7d07fd41fe1ad86450ea541f632b8768a0f706e4436c86d104541e66cb8515193541de35a86b10be541d63098414a0e705f4074818aa0e310b42ae506f8d5a1b52447c88f121d3d767ae874aa0db1fb4477506b8e62202c48549038bd21c82431c37110c6240a834c46f0955419e3708720a0cb0cec3a7506388421322830c7350dd1417e20e8ecca00f16c42b084e507fa401a82ec0df003903b60c980e781ce03b400e505ba0761ec282cc7d90eee415e39b87ce9ffb1cc47fe50558ca617ca829c46b09a1414630d84189ccf0bec7338304a09f225445b504d89ae3b32825c3fb0dd63c72824c3cf0319411e1a9874ea08b169c3d85043912a24343de488387fa16dc44185189edb3db428d5041807a1052812d02512193d2e2598f4b0f6d40fe2dc81410df6146a81ec1650e860f3c196503b8b4e12aa81cc743079e1f5a81bc6570ca61052816c72d205940d6009814a902f225440b50339f6216b27c8c6eb1f2140c635587baa05f14f43a7502d8d521eda815c46d0be53f161e58fc4a0531a3c23684a2a04f1cfc15386e88817162c3db407f80fe102c22d5025912a12da811c72d0f6d408600b814aa03f17a438f501d8d021b5280dc77320331cb42e550179c96131423a4fa3868e3e8a80ac4210995404e20e84b48d3f184434f48cf82ce233a808ce490a2d403e04085790cae3f5244fc18f0ab616ac3eb488d911a227a806c8511c653fbe2d886f71fdd402e25c8f4b0f7540261e88f7ea00f146472388b30ba5401625986d10feb1fd446d5003883a3da2800c15f00393ffe3968ffd8ede172a7fdc3d303213fe634586d49fef18ec3b34ff58c2e10527f9c46b09913fc620e84b88e531ab425c47238e52178c3914fef8ba6392428d4fed82be04e27f5c63303e93fa672586c09fcf031425a4fdb87963f6a7f2c3690b1d3f8e30684149fc3189c3eb4fdf8aea3c827eec6a11fb7076c14a4fc583b60cc2743c1e11d0d3e3634586d09e73229479c8f8d07f61bac2974fbb8cf208f27c6c6430ea53ce67d688a50c8610e4789c5390ea13bce3bb87ce9d9b119c2594ec79e3a3c840a484149cef1d9c1fd863b087139d678e8041082939ae23584ca9ca71aac1dc87bc9c5f076c194448b891616b2483c6a9096523ee3b78f1291eb1cec3b348f388421162475c089006600dc29648e9806600dc29448e382ce237602b855c91b3103478e48cf82c20072464c7051de523162da8fba9183059479c48bf8ba2394a45dc5d11c5d22be3988f8c915b0b747e241b78c0e06da0d5c1ab1d9922ae2ff8ec690f70d5c73547b985d239d2150c1a91ced074e0d581d2835f06bc15042a3835e0a8a14fc1af053d075e0d581d683ab06ac0ea422d835a08b2114c1ad045108be0d6822e845706b41154231835a08c21ffc3f307fd10061f9840088070fcc20141b5835206d20dcc1a9037112d62e384b48a37141428d45178a0a145a2e9c5c50ba5172e2e487b8830b172c0c247bb8b921eea3dbc5c90f6d1efe2e487be8973171c25c44b38b8e12ca25bc5c7096d06ce0d481b290c721ec431483190f620c2427c87b109d1fb645d87ec911322ec444400791c6001a3fdc8e30ff5229e47a88a68fd723d43f5488d91b22232417c8d9105d202e475880a825723ac095482d91d620b2452c8eb11d1212e475884a8cd723ec335488b91f62292440c8fb1115212647d88488dbf241c36f458f920e163a42ec90710b921b643688808ffb22bc3fe485b919e216a408c8cf1021177647985dc900f23cc40346df91ba1b7a335c8c90cd5177645f85dc915323142ee48a7918217722c7c8ab0b1d2296456858e8a7f229c29f480b914a14fa3f6c8a90a7d04ae405812a800f1fb400341d98356076279fc5c51e7d211630588449fb3005c15945278aea16f429347bd8b921ef2718c72f1c613bd62e78ef49dc717447714ea1805a3a822ebc1ad0bad39763198e5c88230fd4208441787ea105a374c50f0dd104e628881388a5f142c29745298a1614a2296c50b0a5911d61fc847488270fd4209441587ea1052265c5cd099510b61fb842c899b173426644c98b9a1322267c5cd099d13462e684d08faf173c3eb47cf8b9e1f3a3e9c5cf0fa506462e88190831717440c5418d8ba206323e8c5cf0fa11f562e787d49eff1ddc7bf4f4987863d22794c73d1e5138ee2e88e3a832717440c94fd788461572710c4e90d1638827eac42109ee118223fc46708fd3f4e23584a8831f17440c74fd19ea21d3a7e7c4f908b53f362f4865a9f9716d43b7872d1f753f260ac831c9deb1d0477a4fc78b9a10842ae4fc585ae0b7c6754f0b8ba23c2a7e1c4470ab9232e28a8bc090fb232c43e4fc18c761da27cbc6d7110b3e5c442488f9176223a7dfc60f0cb93ef606a80db00393eee2b588f90f193ee6473874a9f6f136c7cd4e5f9cbe0f927dac4ed0dad3ece77683e49f631dec3bc85f29f5f16642d587b09f5b23ac4424fab83a2342a7d4c75111ca241648385c9120a1ee2421c8e310851d9638887649def1dcc2e483af0e621ee242fcef710bd3e9e0bd8e509e4b174421084f71e493e961a28fa38e5e1d4276ec5d1079e3b727d0c0a709093e7e05d801c8a33141428c4f9d8c8a36a27cdc41d08753e6636c88e91f2f23ac46a452b8aee14aa7cac7d90e6e1d927c9c3fd0871)) (q (ReplayFast.packedGroup 6 0x261456f8afb075e2bba56fc5cd0b9e0ed41d68b46930b060c1ca85cf0ba21aa4578839707d22be24a6c5cd0b9e17440c18af70d522bd2063c5d115c6031c0c18ade818f2e9c1ca85cd0b9e0d845cf82a517460f7457083b516322534063801d01722612570c5d107d22b82571c1f30c5a1b245db426997762e9c2e6859d0b9e164400981e703ba09a41b08b9f056a1b8c5e187b10f0a2c6c3548b1684d3173c2e88adf160e2c4a115c0970b9e08fc36285e70bda17bc5df822b172e45ec5b8827315ba09a400981e1056a2b8c5cf8361164909a61ca82b70aa615540fa8307065a2e8c15283dd06ba0074018803916ba05bc5bb422b8b9a1744311826f03ae011c02680fd16e108a68c9918d056e17342e78b65174e09545cd83630366206c46384ad04d22efc361825f045608a42ec80030122075c5b88289172d06ce0d485510aa615542a181b703663ac472c802b178612847278b7695bb173c2e88afd15fe0ed456e519d8c4e17342e7919b8cda1af28ccc62303ad465e2e685cf0d852b8e2e785d115c5465634985f2a32746345c251918b9a173c33c86330d8d463e2e685cf0cf2189c3634b0787762c1a8c6c1bb2311462e5cd824316c946262e89187944646164f881991325460e5cf82ed23032ddc5d1816d132545fe3198e8ea2fb009c0d9517b8b9a174404e805b01f945de8bb8ba2a2f30b3c1698cfea2ef2edc1038b84a2eb27cc29ec995062f066451e4315862e14f418a517384123012055c02907fe39f405550838cda18cc25f9082a2e311347414c9da2e2327416c8cdea2e30b0c1608c7ca1c30f1487047658fbe1d928b7c6af0f7545b635684e1096d45ae37182b0a24f00c408a9126a2d319b434e51678aee16fc3878f1ca2cb03a472250338b8240ca8b1c4530c1a00dc20b51618c1218443b0515f8ad2136c2e9515d825e026c00e515b8ad245662da85d2a0631dcc818515782ca0f040c8515589c21aa488987b70a6614e42e99153a09e12ca889c90d121e225445c84b31a4b14c42e94cc78ad213b40a94239847208fc04b825c9803194c3b34bfd806e183422984148187090c01d80c292b30d4419d8353136d254e568913b141125463969112929725644a9894b12a219141a281d11a4907ee0fd8cef198e07fc5fe41fb83f607e41028c0083f730540fd8d24a2a3235c45b514f8b7e170420c514d885e196289ec6130c2e1eaa5ffd13d041207f45ff513da27a2fe28a5c30502620ad28a4c00b002e05328a3c009002605328a2c56b09d223c28a1c1fd199934fe28a8d3e81f716fc38c80fb1e39450653f896d227f068c4cd48a191421d4289ec203198544ee0cc89aaa2732a04549829914d944de00b8150a26b1f6c1f75133a26644d467382d718f544d616a82d3194144ce6df8c9d05be337a898c03902a144be2d985d2a25b0f247de512b8b6613a42e9512981de03a400e512781260302892c0970181448e01f852ea24300fc0218528a23f1784360511d8b0e12ca88dc58b0965223e23386a9090a223c3db51159e3a445479051199c6e1eba88bcf211e3a04c488ac0410295444e3a78f510f6d419e7d89066a22318dc0fa510f8ab2058c2658473003944362d481929dc315d4770510b8bce1962884c039007a14a27ded0ef1f79441e0ee828c9f7b3ef4728d0ef0322063c0b18e5081bb3d343ea40d781ae037400e510580f601d400e41cd807607323e9c7710f191ace3e886b30fa5440e2f182aea203020409250ff89c2054a87ec77302a543ee2d384a2a1f315242ac845ea1ef10a406f84caa1eb06644fb50f38bf638ac76181d6a1e306744ad50ef82f6057c0c650ed8e620c627f6c17b1fd93d5e0bb837d0ee23d5a875c5c121d31a6c3d750e782f616b227fc4bf09fd439626b90e388ce12da800c1632001241e2738467083a241a870c0e1031d3d5e14c83ad1eae38ca854c72f2151437e0ac815713f14376397872d1509436e1e290d981c20642836d06d0ea1435e12e8e6504a543561e487d09e9f171c7a750d38ee21a2c3c74e3382ba38ca84bd097030938ce1d68e32a1a316d485550cf8efe1f5a866ce791005213642682e4a1571bd485550cb825a05a2864c5e90e492b8e8648ae3077a0ecc5754ae395c60ed458f50c9a18e0ebc1dd8ae4a18f0edc1d583b915ed11562b58454a18b039409250c39ea21d424f4c7bd1e0e174a22ac5650ae627a2222c455088a1572860c62b0c52157285fc5b10a352d66273888293d727ac2b68b58a133182c84c50bd836a207640e8384a127424c0b950bb8e62054e0a985d2839b185412781cca173038c0c550b78ba2173c1ec50b582b238ca7e8c3fd0a31172e3b78fd10b9523c63a788a19dde174a11dc2490475216642c8910908f3bdc7828846909f213c478484d91422132859c7f310450b961be82e4a16338c4857cf511ded42b67828ef6a15723e47b14f358e623cd448550a99fa23bda853c4ad0459054e48288b0829f054c006814ea14b413c25c50a38de61d3a850c62d03e93f760628fdca13f1aac3de509d8d561b5a84dc09d0039426630487aa9d4f19cc7535097902e12e284ac3f90b59424e032845ca08f1bd482350918ca61d8a847c6fb1ec140c61d99030a11b076c10e508b8c9e19542f9508983ba086a843c66d0be542160ed82209ec31dc47b050838512) (ReplayFast.packedGroup 6 0x17342e78a8314f62a143c286a9177646745df4aeb929a0fc41144ae997462d740ff8b9695cf25341f48228870308a44a68183018e07dc8bb83810c5a2b9c02a886b03e52b9e5d18b85040a2d724c2cba3018e26145738a81068626aa573cba306b60d144cd4ae38fc20fc24c2c94d030608a4435c3bf07d108a64a682291309188e013808d0bb309a40dc447b8bd607ac00e43dd8062015404181f301663df21d2c62d03e508a61148ba684e709cc57c4385876a2cda1c0cba3170a07e45cb43638c5a099602a81f283a7199c11641838b9e17440c1838707ae09940e98baa84cb17442e78183070e0f5c52583a51755074e2e883a503a60ef41d98af283a7173c2e88af907622d3a0d9ca0b03322b4a0c1c1d30366074c5d585cf0ba20e941ee85d90305092631981ee83a72e9c13283db0492031c0fb82b708f62dc40e98ba3232e2efc1c08bb704162d7402a81ed06c62e6c12286c917750e068cb8bbf018e074c1328b7108f60f6c12481f7056e18b40f781f100aa2d741b1918b011a008408083850152201443543638bae20e4434838106c60d945d5831f173d11ee13280c716e22e8c5cb8201176e11ec1388263177e463c5cd447b95d6465c5df426587b6092406382b7018a2e9c5d1847b172e07fc5ae8623011602745cd9197070a2efc432866904ca429a124c0c70b9a173c1248ba70d862dc45718bbf08f62e5c5d181ff16ba188c04e8b9b04ca2b9a572c05b03d911ee0fb85cd0b9e2dc423d805b1d1e2e6c0f68633177e0fa418f8b9f06ca2a3452486af152d2b8e57181b3018e2b9423d809d172e188c5ae81ff17452b965d58b9b06c60f7657283a5874a0f72572c5cf0ba2060c57983bd169d2b8e1248b7087bb173c2e883dd164a0ea457243dd8b9e17441cd839d15d10926571824915de2bd41ee83e903052bd657187830b9e2f9c1f487e495df2eac1338b9a84932b8c577824923222e5c1368baa95df2b8c52a83e9149617440cf89f495c72b8c5d14aeb8b9a173c573ca510d52296a571c0c703a617342a985cf0aaa2e9c57382ed05f22e7c5e18785177642dc571832f1cc22efa573c5cd0ba22ddc0b689a51322032c4cb4ae3974e09145cd826b06ca29220e9cb85174607e410281f722ee2e5c0e98b5c845701540f641d380aa03e631681f0818f46240e980f9018e029c15b81bb04a608ac5b8808d170a45f44108805004e040c054422b88f60274311821a83a7031c07c81d3014e094c0dd8b9b174e285c1b2918283a7031c15b81d3231206ec5c28bab22fa09fc13c828110362dc45cb822b177d231e73c917c8457231c11545918b22150c17682ef1e412b861ca83e883a70e5407c83e903a5076621784fa83a703e44c283dd03b203e406380a7056e094c5d58b8503a63b0c8be43dd974e0f745d14249977e09245d54adf9cba087a56ec3671fc926164c28aa10332267a4c2c5d113f913f650381a712c50eb60cd819f12f509be1d483a3073a2baa134d0cd015107660dd8a190ba206ec4f881bb033e288a0eac3bb075e2bca0c1c5cf0ba22c8c57383b5164d03e607c8b8503760bcc8c040f98306031c1c382b722fa2084402881b095a231c0138b9b04d203e404780a88307075415b80c722fa206c40388c703620e1c0ec826f177e074c5d583ad172e060c5b8847b84f645ea0c1c08d009204040c180cc875b012c8cc41d38b9e17441eb83d504f20c1c0e98b9684df173c2e8826f17560a041eb426f83b201942e7826f050609f45b88b97011a012408080cd03a60eec1d08273875a2d3a137cadd231e464410f41d98b9a173c2e8825f07ae2eac8638249177e19e436391910c3e07645cb424984be09cc1378b7122f62e5a0eac0c7004e0adc8be8821100a07544c2881b118e17342a885530aaa150c5ae8b9b049202bc23b847b08fa2ecc72c844d09fa03fc05442498116000c0468b710c46097c141827b04922efa4c2c6810362029c11282568bb30ec41d98af8862318cc0f8424786d60c240d741d5818e091c0478225056e45f44108805103612b44638027070e09a405480f9811e12b446385cd0ba203fc0818b7101f2097c11685d90cd22efc1448b9717460c440ea42479776091c5cd4269973609a45d540c7818e25361c68387129909a62e785d104d20f5a4a6c5cf0fca2f121d2c5cf0ba20e9c1d2839915ed076602581d88c4717342e885d580a203f21aec0ff01810bc602d828501f908ae0268271233106ce2e785d107ad031e0639193231a0adc2e685d116ca2e9c5d5822b04aa2e6c0d9881b118e12b41349197177e175c5b8809301fa016c0238b9704ca4662134c269177e0a1c1458b970baa2dc2134c25f0cd2175c1168b7100060a14124d199172d08ae0638bab16ca464c8c682b704922eec30081b51036231c115825f04fe09e41408b71172e2efc026919884572e9c114809717560adc5dd8601036a207c42d8ba70aa6155411c90b70bc217b42f7830717460d741af874702da05c45bb90bd16ba1e0c3c28bc30e3e0bc47b58055065d08a61f18ba2818f08a48c982b716ca2e9c1248bbb0c0206d440d881f118e216c11580c7172e074c1888ba283a7097c0ea81d30c4601345df828316e1031e5d382b704922eec30081b51036231c40f885b0456025c2e685cf0ba209f413d8bbf16e209a406381db129a))) (q (q (ReplayFast.packedGroup 6 0x94c3408fa0a05f19143a64801914a40ba037c0a9100201ba8dbc6430a113ae61fb8eb896530d4c1a38b28a0973ec48db480190021fe23a9c8a51f5a1d4c8258438a3a71d0c1e687d6a3a3076c10d51cf8282226a8e6c72f06821d3a8e5c6090cb147260dd8486a38f119c73c51c58de61e328dcd1b90039470e3a087d6a3831c6c3858f18a37f1fa43e851bd8e321a5c3d851bb8c86139c36b51b9919e078403a80df0852018a40bc4d90196061440b8f7ca36f1ebc3d687091c6d163e23388910b1e14dc76651b580764332481c5df120546ce6ee82d919e9327664e8ceb1b660b1c652486390c63d828c0c5df230137de8608658960f17ac1fb85ef07f22c1a622cdf7188a11f46f64f6d8aca3db207ac09300a203d2828c33106521cfc159488380864142209c16d02e2220a208c41308223a0c01b860d044546c689e8410a35f1cb43b983b51f5146b611f85e10bce196a8d5c03f039546a622b8660a18b13dc86251a7810208828d2c27f1cc9468e0dd8304a297452c17e51a182620aca8cfc7450e7e38da861c72d20321914861519d83da07bc02f8636a33315cc0ab8172a32f028c11f519380ea4222243c07503c2086a241c4830b02121a8c8c1bb04a5463e6b082c31a9d2dc65b888fea31b06ec12e518b87e20fa41e187e09fc7112c7f14ed78c12460476b46718c2619c434e51898c2a072a8c1c6730d3946062f3869c9c4b1e14712517d8a8e1524196517b80da05ca8bcc05101052c963b78b24a2ef0ca4198816105650c8e19183210ab945ce3a187d4964b2c947ff51658a8616b28a2c5e30bda1a7288dc3c307d143c623384d70d5e444c3de50e3884a1182869c0df0249417606c905ca19f078c11050cd8c32072a865c42909a1431e2e6842116c903c6078801ca1270fec28a9092967f2cfc47b50af8766054a853c31f043941fe0e1825ca0cb0ed480d505583764232824c3c901c6063a81fc76f02a5257e210895ea02f1cbc832501189ca0ff480885d2a02b0f1c1f44ff98c321c827f7c4cd09a210842814fe58c223f468b490cf0d392cfe7828ffe95ef1bdc28d496187321ab41f286d711ae21d21d0c3a107362cfa137c26f12c22bda7d1c37f0dea1e327ccc6ad1efa1fd436a4f7d8d5a438a453cf990ea11a2637a868b0f151a163448685114d3d6e1fb850d0ab93d2e2d98f3e9e8302cc05c801c89fb0eb427e4f038a9a143c159832e9d8735c41f18d8087bf0f7c1f183e11ae50f7e6b183df1ac125861cd89609d6315947ad4eaf92123d541b84e798a0a16dc4454e619276007272cc92d00391d363a685330ea5220e27386431105394e18282fb0dc60ad2672c4e719c937160728cfd89ee4052679c72d0ee61aa47a54ce58b6e0ff467240fb8eee1f44359854701f533962b98f430c86239c4768e470cc614640b5843c97ff0e741cb8a8495e305941e58190936716dc7e84961872e0e74578495d834206944bd419b92ba066c0cf896092bb26cc0d3895c97cf395c6b34bc58b76434a5acc56316b12f0e2b9907e977f15a47a04bbb8ad63fba441c563110507561d181d487db0e1c1f64bb7840e45ca5d9c7311ca52ebe0af818a93d70b5c8bc46df88aa27aa03fc57500fd14262b98fa28257142409545078a0e1b7a4a6c5b112990dbe30b836e974f1dbc7814ba380a6432a239c47322c9030e04b80c2973f059482441b78ace40fa0d4c1a9036d22ae01488aa97371b942f685e90d821b9c3eb4b978ee60e7480c4b858d52446c3dd4b779e7e13b445b8b7191ae1b625b2c50b1d5d2d7626d841d09652d3e2d6809f202d23e639688f91dd5015e02b844308592d1e3b9915496730dec8694b378e221eaa593c5eb0bca196a44dc6fb1136146a592c909113a1e22447c4d9111d2c8e1c383f096371f7458cc3c707dd2c5e11f8252962744cc65682bb19052c1e35f84d095ff16ac3d74afd8b66451257dc9410332245257cc38b07e12bd611c825495e715dc2944aef82ca0cc2575c1bb04452ba62bc907c95cf2b9c5748cf30582376a574c2bb057233f2573cce51b7a0b346e2498583760bf24afc0d908e6132a337d1690d3a19bc3e7494d8ac2174a2c6c4eb1ff107ee5ff81fa86df149420b436d86de16341b647918c9a41523c5c78b0b061e4246fc573215e3e8a41dc199132916460638591146520860ce895e8ffb002400580fc8ecb0664878423b812e08ea37ec67f0be51b6e0ee80628baf459c0a6459f9e2e1d9a2c8c0c70ba227cc0cf8a3c88f718b40f743dd804e17621c0c5cf0fc90d8e10b836286131ff44104285832e27ca114c19d1541060e53e8a8f075e2b3a09cc63303e5031e2cf894d030608a406381f70b9a154c2e785550a8626141c081c30b221d9c17782f902722e9c5d18bb7173e08041058b9716ba0154142832d175607cc1b083090c662cfc59c86a9177d0a1602a859f0b360efc13c828503e611ec1ee80a48b23164406381f7030608a457383bf0c5a07cc02a8015050a0a1c13c894d174e0e040e2898516ba2e6c5df8b710122175c41b883b11be201436d824f16ca040401080a88db71d1c15b859d0b362eec33f8f170be62f0c36d87850bfa1bf22c8c22915ce2bac4c2875917862e5c5d180c715d225340c183bf174e0e042a985430eca2bbc1a1830b173e1644176916316ee2ebc28a89a695df) (ReplayFast.packedGroup 6 0x16ac5cf4eed83761e4410e4ead84b20bcc12b4e9380c207c26e3c72f1ef9218e3b8829906fa218a67fc4b71161339e7768ef6994318243b1483d816e02fc00e47ef82ca0632380c3b3249d0cce907874322fe0cca0d5c7ef03551bf639b87d485171f2414586c289fb143428785a10b461bf21d6c6030a2a3adc749870083e73ab40f9805f0ab90a8616f82a0845313f41d6822912e113f627e89fc9057339c415883d05b60b046504ce79b8e339c67f82cb19c1339e16182dd19cd371e63d8c7f058a320a41ec82b193e0b24659482b85be0b641638dc686130b7c30181b90a2a207c4088144845b008c184807283af20ac41e81d7000608b2964c165241e16ac0c952c7879244d2962c8b125873c148184e0b82f6062a4f0c0f315e126c606d818a9043208416982c71b81208665782bb1945050e09481428337066c4d8882113c1307660e84351c154b0623884d0a577002c95d504389b2410a95fc12f02fd4af62d885b3156d4aee04e928491370df444d4309861206a2450c56b114147ae37a872f23d5434e27b90d2a57320a40e5860f08bd487637a921ca56f027411f52b58dea47aa959c223043a462602a81f4838f462412c81c69ddf15ac3218f3f1dde1d2a958c90111722532902d20503954abe01a92ad8c1e072a955c5110a160542954cda90d9a3682953c6a9096d46ae17c91aaa54b4a946738dc7059a36fa952d2a519fe0aec6ee52a585720b0467a4d1b866e074414c8d1a896f224478284b68e9f15cc1ac874e84eb074413a52a38e4e2bcc39052a180aa084c0444c7d98fa0b2c67a50718c6e41c294fc3db23c62cb2479c4f311e54a766608dff05a6341294dc12f02954a66285850f0e4d4a5e0708193024238ec0b18f409eeb1cbc1a28f74a41f1d0c3eb44b7897212dc29c840a9a5b0ee40e88d2ca32f0ab415780130bd207d2868c0ff130e13bc5a850bf994a32b416d8c7c9efb15ac8684b258b6a15ac3968fff02a62c9448586cf241d2366328864b1e551c4e389857711b10e8626c8f7c84df0e841374eb58ac242fa338c48f0ce126ce2b189b2975f05ec5d7467d8cfa465a759c31f04f23acc75a823e92972c9c4a5510f82be443a59cc5bb16714a560ed9176a527192c3b0529188da19fa947c2ef251b1b8c393528b8c96108c22c52898d721342933c6a124cd4a1e30c872696ef191c5bb528584b24624129489b8b6a158444d52838c961da2940c76f0f1d0ac6288850f056149fe35d92669f0b13e47c2527d884e132a457c343115d432e23590caa4f71e441114b298aee3c8a454c6f10df222a257bc56b15ed273e59489cf0676275293cc3571741257e27b895ea4ef13dc09052758b6a3d8a939c46f014942562869094881b103479552718b6a1e3a937c357205d261e27684f1130d49b631886c0a4d7190c36852698956129c2358500a4cf0394932c4f524c711ac26652618d361ec2822c6f7202d2bde2d88af68a4b129c25485252089497e44b878ea4bb144428782b4a3eb11ac8fa84d09ecb17347b240f19dc23b3c29340eb81d603c292dc7491acd4966035843aa4af11ac2799062a4ab1d0c1e187d49ebb190c5bb451b9eba146a929c4270ab9410e35490431d994946860865aa1e316cc878524f8ee63ea2926c63b0da1492e3228fa4a4931aa454e52478d3602f41c6918ca48b0e348d15029810247b2672c5c109f2020429384050e12117432790292115104e2098ce4a4873c8429785751d0549061fd847ea47f103c29744198c261062580cb0113720d444e74b0186a60d6c580523d8c0206d291dc34106b2275a91ccf41023948de7198e719ce23d0a1b7c04106dd48d62d98b769e7313b42b785bf1e7148ce1a08359133548c653e83fd14f13ed63218fb49f531cb47d4522f8b8202f434d9200a45b0e3451e522ba04e1a3c3d849b5869a0d5c1ac89b4a453047409384f701f90e861d483a0a44f454436b52258a4e268a911c6450dad474e38491d2a3db13e48f64fdf8b7e3f7a7b3c71d1ecd488633188b6a43f10e4443c8871e8548768ef88e7113a1a2290dc05b03e5485690a819f133d3dd60ae83b71ee9486637a90168feb1ab43fa52178072053284bc4dd083a032c84b521583324852836c573068e1cbc8365215833e2a82735c4f51cd5484e7a0825296af13b42708b56a423242c907c8a50e95425e1d886ad212d1ca620e8728a39f16e48e7520d89f21014252520b86ee0fa2904c90111723cfa851c5652145481e1bd8a9084d7190c4d0423184d608c2902c5e50039480e3a183cd237d480623584f5095147fe4ca81bb132547f630381b8a3f74424060505f89aa417a8e9cf1923a547e60ed8743079a0cc28fbc4dd0dad47d62a585aca3e710142ba8eb900ee116a8f8c56f0c861074282906ca3df23f445291de9e2b16e478a51ed817a049a8a9c41d09b6454a8f5c5b511e315ac47851e98dee1d323fac6d70fea12e20cfc19f032e26a2412c529104a3c82400c5351001479e0cf8ad2a3cb131c2ae47538c8615bc45287530a723d0a8f1c341069a0d644e651e18ade190c80c51df86a240ba1c2c3bb070947761bc83e48a2f15942db8516a3b71d147eb4f6f9ede0f928ecc71b0e1617ca8ebcef50cb140663968177076a1dcc8d790191212242c7aa88a50e960b4415f8370a3ab076c10f4fa184aa)) (q (ReplayFast.packedGroup 6 0x39829a7c5ab0f514d3619e83e4a6970e749a45327a64e2452730c5b11cc141ae0ac906b1ded4d263b986a90f7539861fa800f0036006400a8e6122ce25129a1c3cf1efd4d0614c83971b694c9e0d28940a5631c5c0a54f5b8aee1cec7ad4cf5870e4632589d13316260af41638cf4a55f0864957528f8e76440e2e881651eb5430e2d1859d0ab93ede2b48fb69f7702ec03e812695ff166457f4e3d8b7e3c72696c73b0e861f9a690c619251d3296371876b1ce645dc00d8e3c9827358c1308d0a97eb1a847f74a578b6a4ac48474a0f941e0f1452b4b1d834625e252bca55149f265c0d18968949b1bec75a4a118346265a507ca0f078a265c50883c5148a0f241e28a5b078a2c741ca9327149128461e28a11070e28aa508ca11078a29641e2899707920f1452d856d0b6a2c741e283950e621dbc7fe8153121e22e4663912b09c229345278f3d14a1284643083c51422295c1e283c914b615ac58e872f078a0e544cb8a4902b20d1c3b98ef71f52242c31d864310aa29349a3831c9423218458e83c507920e5452b8a110ad60d145248a5b0ee6430a58ec3c1078a291a507c3c514a9271e88181ca937b26f4652817117e926f60b6816b182508f64de823d078a28aa11ec9bd060e28ac2e880e121c2436c4e385a502fa15242ad81f30bce18cc11e8292938f0384870828d052a05f47dd49bd941e0c1c12f81d1163a07b44de8d21075628c24e1c645268126f60e8825f06860d144e289bd0fbe1f744e18a41138e16d4355876f0e620ee46638d2d137e1b0c0718f250b52063a4decd2f075626f258eca0f072a0f2458e93430686265258ec9bd163a0564457885512163ff425c53438792290c50781d10e620e5477b890b10aa0c740ac8994a683138445050a184364284111533d8b823d928b6d15f083a429225cca4314824d045198a3d09724ce4692d343076628c225cc9290972097c07083c521c2436c9a18e51146216642a487311dee26543b992ef121e15b451d88b9225616c451b8cc7267912e65158a310d5640c4486890f112a22e49a48a2f22ae46cc0628a3909c245b425c85811a494d264ca87312062242c42a88a5264e05644578a2d141e0e241f887df147e14241a3863b0c860c7451a9347839e469a9a2c7730b6613a42b68152a68728bc97f8a2aa6833bcc51e52db8d524b6a99fc4e10d5233fa99ec40914694cee1d79326a6730ebc51853278e624c9c77b5337831616a47925335921a225482f53338c863ea2998c70f0f594cbe0a78caea65b07e46b452f38e164bca995c6c31b5d4ca625e86c2a64f2164788c15905323c427e2c1650e763f12838ce9b20e1439e28890e6a64b3c6c6a7532382b222ba744c3c507dd154e2df850b22ce1c3c29587631dca0fd430680410aa61ce439a929b0be63ec474453218346259a98fc3c107dd4c762f4874505660cb298dc19d12cd4c6639e82aea62f0f241f74169802a006c0b48f5a909b1bec0a081b70672213298ac3431a154c4e2bb8768a62313e4254530f9a1a31841318d36a61b0a1c1244ef3834a26520f7c1ef04921d0477941ed83de2b940f685eb00123942985c8550629425600c801b02fe425257bc14115ed370e1cb8dc29d133a243d45309892e3f8a75bc02d1d6d4c1e2e787e6a0eb00dc83a530592d61bd44bf46ef885e0212283c0e7117d0a6e39786ef0536141a0e4c1c90a5941f62bc873b20f921b643681a8a017107480551238086448a981cb9b05654c065cf85ab20714bfe0708af0a5fb40042ae44df883a137c25c500b8d5e402a97dc7730f7533fe67f894ca5f315ac396858b0b02054a106c1d104194bde42a8f888b971bcc39685ca972b2e845ce830b17294bd65d2878517814bce3bc90268817102c5ae52f18b7e142c295870f22ce1ea40208e9d20e94bbe0708fbd221223a408e52ed8e2e2ca2975c7371d914ba67b58f20a5cf16fc2d651f58b8247d27afcf5f09a124163958904a5cb430432e52e3874e43c2970c5790ed14b7e4598e47036d3f1e2bc8fc6a22716cc26b9112a3e710242d4859909f23b84906812f253602d48f98f6a881316a42cc84f9081202ec25247bf87661abc3b987bea0b7170434d905aa4a3183c92851ab8c3246aa8e1c1ef0492470a96ec6090d3949b62de8405094548461e880f30fae169c2d584d10ab2064a77dc5b90de63bea806c0e704fe43ba7b6c6f706a63db27d1c29906720abc6d94f59871221863ef83f09003199c0d547f581921fd229ac7710dea0dfc1a682990e5e20042c28fa3215623dc29a900c90031cbc1b88f59100221826c3c2dd07c936166c28d890d92361a758ce7d015d041e083810317dd176604681030c02176258fcbf1021a308a1b5c36b04c20c4c58f4e198aba392c9364e158e5a3ac2709c6292182113c20b85770cc120d632e865b0e7620d2707ce151c2638343648e0e9c2b384470a86cf1c3146ce0719156a17f05f40c54e278e5a48448324e259c4a389a83dc02f20f60ffa456d0bf115a46ca66fc2db19bd409616292a499d733ac15f82d519c133ae67582c91b651ede35780c9204a1eda96dc8911e0a3b3429c87b6a5b31cec19652d7868e3d0a96ac38707d14b4e1e283e8912f225c89752d187820fa2967c773075e3abe14c8eaf1ded4b366b883e71ac5444e3578467222645ba965cedd249f) (ReplayFast.packedGroup 6 0x282a656c35302821bdc656522b95a61ddc2d58199173e282a6e5c1a312fd06ce9158777152a2a0c14c89ad0efa0abc0d98dc3154a16ac569819914164d5c3e08e61031e43840718a59158a0eac3568dcaa6af1ddc0d98dc307de2a920d9c777135a370c55283c9036536d614c833b1b694d56306860b1e394cb62d585970aee3b943b4862711914c9e3e083ee8d3f04b486143a9875249b429380bd0d3d48ae3bb8a6e9b871ddc6e18a6f0eee0f6c1c78dc322aa48ac3e18d80a627069453552c98c6e3a6a587c2bd19692c2e5858299161d4aee0cf8a069b870f6c65b8dc323cf2a4487fc1a51339370e3be85ab173e0abc8f3837f0eee0f6c1c790ff034a4aec6e1899aa57716ac5cf87c31b920a644cd50ff8efa16ac5cf82af23ce1ddc1ed838f21fe29fa958c5f303d307a48bb52a587b632da950c141135128ae5188399145548ae3bb83db071e0f7a908c8290c324a8a702c7cb0f823812906cd0d04e235f2904d0c10859479e3bb916507b60e3c3be8a9523ce0abc541833521a5479e927877723ce282a8bfc16501c2064a8b2c379152945561bd8a5e96e31a2c5b88b38a26741c419850ff866a0dec869c2991b653aa62a6854f0659181614082411d5106e630281b89d433ac475050af885e1972843c50f0a220aca20cc03708311436313850f0a1a182484350258cda1b027a9c039255532ce24e850296bf2df40b78b5e990715048b24b0586aa2c125aac5df0bc21afa2b1c5631ea527ae4f584eb09d226324f5c98b09e22d52261c5cd0a96130c2d648ad915a320c4f58c7f05aa32ca675cad70df62b2a66fccdf19d64a9266fd02519bd096e35f8edf04b5425e9348502990722b44f582cd05a2320a84ac7e70fca1d643d8509382620532847caa1103b25744d481a712b50eb640e81b8861300b41d6402b80560c222ecc0270bb134f604992ba964b1dbc5924113822634f27ddc4f91f75371e19d8dc6a0f301dc86949178b66245a781c5111e05100e30384029d4f091475340f5822a03d275bc6031d6d41b601a92a0a0a30a043624b07960e05a2389c5bd0e2510361fa840ca09f170491550478ace424a292c5bf0a49146e2b2851a8b1f171c2c74f9989b23e62822c573208d3c0e2a78f02a02315948224b018b72423a4dac9b516010ea62de920c870b0ea41c242f385e600fc0a54403805e100a7e6c6d722a225327dcd2090fa53a6e85b81f500be3a6a393c5df0bd21ce432693130e4d0a26144917e9f370bac746c1371ce5399e76d8e4a9cc325fc71fc1a315a5344e5358999034625aa101d0791b6108066888cd303fa36620ffc1ff1c7e342c0ffc1ff180a080c6b441ff840207fc6064cc399863984665820119a9330e6618d0b040e344a730c1fd265939660058019013a39426a2c731198d34f60868c3a9a57264c0d18a229a3b0a0c7464d17858e0b7c1698d4f0ed635ba684c16520a133fe070829499e710bc2164cb7a42a27f44c881a5140d31f62f18fcc97f31aec9084afba2c60482579c1bb1ccd228e39781591145252645885d28a67135c2d985330a72174c8278ecc9273081c5fc49378b66119c3b7915488171cc4205416982d224ba205c6a90815249e3238f9a92430fd4007801b0aee16f478e92b104ef16f4579416984ee05a44a1471f917244aa0b4c941127209dc9a98921128a13842b585b50ba622cc44e9275125624a41c388b11e0a31c44a385cf116a229400785f1003600642f28015126e396492589270376452c72983e907e21c7c29083c90f8e05a249bc941127209dc9a98921128a13842b585b50ba622cc44e9275125624a41c3918a924313842b58afb1162174c4a685af0b0224ec490894719e610744a4893695f73c146388947258e2bec49249218b9e2482638c773205924869638920929315d42df83f5001e006c29489491e3931be396856b0ee642ba48dc6f312353166895904f20bd2c4e0b291f8929f056483649498e3a052a491c39d1df524863bb9094923f05dc84b491d879e4b2248dc78d113a3ee248cc3cf02ca064248bc561202109de4a08915034609dc4a39353122a25044578c6e8f7f1f74007801b0f7e3ba40a548af8fba4c5a3dfc7370fba173c1fa85770a52165c3e890d5078605a2363cb1322660afc1648c7c84ef4c9c49a86c712822bec13b89391226003c00d8019002a249472c85d125fe05948ab8f5b018a13843548cff129d1b1e48a8941075e1cc42b687731272398487f42778f6a24e42f785eb04be1abc36388af1246245c2e88949018a09dc0b2928f1eb615e4490891f09b633fa13bc6af0766097c2f8801b0bd6005415a891d03ea1cc43df890d107e09dc48c8c591a3a0a641b2891b070e34aa62ccd5b061635b213bc5ef0032097c11f827718e234f24a4c5ef0032097c11f85f1003617ac00a9157056a24740fa8c59129234f46848c71861635124a4c2631a2d245e57d8916915f1ed42f585ef04be1b1c49c88af18de2bec4a44c6f83322492457c6af076631bc4578159125931be2e8800f003605941e08f5b1bce05340b68cb6915f24b439887bf1216215445789410e621efc48788b907661dcc1fa83f70ada39848af8153124e24dc26985790cae116262ccc6f18e20c2c62c4cdfa54a4d5466f8ceaa6ab4a941688ceaa6a74c9c49a53518fba1bf2730c9410b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x81660882051ae116de1fb83f9099205a22b1c5b70ac54d6e2df87790e121eb28e3c5c7238d463e8c7935b1915463e8c7935ba6b60b3c15e8d50a6b7323415c8c88a5cf142c9735359934e28140cc8ac8a6a34d445064151802600240a85351833226ba9a0c4ed11414cb60738e50a64f46cc0b48fbc9807139c1fe848297e72fcc0b5816d18052fce5f98171190d4c763ef83eea62f02840c552e18ad6174a94ec11503153b462df852e82ff04dc0bf4c858cda3b4257ec4f1114120864108afd190949a68ae85aca4c31cec19843bd877a292289bc00b226d497e15f8b86a49f00cc0a5522ba53616b28e7d087239d484694e91efa3de0b5416b8c84a3df32bc16f8cf69b17362c6b151df87660ed44fa4d8b9b160afc6a951cf9f3616b28cccad114fe29545038fc51445407e2ef901ea273183c32d43ed8fba0fb484951098e6e4b8287cc74302ca0cc49808289032143a62d5859921d13aae2f48eaaa1a734ac4b250bb8b824982747d0ef02ca0644684931d1d1d1f4639b87d0a1271cdc0b787d0a11b16f481ac5771e39408627c869b094d3fe634d85c124d133566b4820519a93e8e5098a17142a371c513411f8b52166405d84f501c6129401b811e9f1b038c0914eff89d23e32478c72d0ad623c42c1895090fb0e8c85d468d8bfe384c43e868c9a0b0cd49a04b0b85760afc6824b0396162c0a736c14f21260bf24eccb0d1cda0d5419e89d8969f2d3c0c94cc99dfe33246ae82bb19b5332616a82bf19913bfe6b78ccb0592353a75ecf6b1dc1260e3c887628337066c4b881a5032e260a709c5ff00520ffa586cb0d137239b44dd4b0d961a2c241a38b14961b0cfc7368b0c9c0b13844d24de989d226a26f3c9970d5a26926f2ca9b157206944d147038e061ba26e6c5c10951370e2bb841693db16f47b246df8aee157222ac6df08aa15842b389ec9b7f09ec08e4d2fa22a053a06ec77d0efe3c6406e4ceb8ace473a224c4490af532e645691a119bd307e0049034963702f42544b1989ea132257eccf7057a33a244bc4e9112e2f12479c2af1b9123668d592108f7f078c19841b3801640820b7c16f03662672172c6f523de49d20d9c77d11b20abc0d987bf05ca05bc4d4899b0532371c4d587dd1abd23660b789a905ca0f0c3df81b30b4e4c9c46c48e989da295a46cc5b526a226ac2b59275120222e42e98f3f09a613844d090631349212e92f85d28f7f05bc4cc42e582de370c4cf41e9a42a27f20b7c16f0366370c0f48a8706fa1ddc1c7877d0b5632dc5cf8fa314e907a60b7877d03d22a443df82af05c9103619c90d285cb29fc19c840c83d307a43ee82e503324c5c4fd47bf83d20f0c3b6c7dd07dd1bf60cc89f885cb07a40b787dd05ca06cc3b6837d0ada473c0cc88e90aee1efc2da884b0dd61e3448088b91e7e174c89584e10dfa27fc5018a0111b2101447946fd8fba1cdc2e783c9265a1bf2474c77d0b56294c5028b9f07920abc53e82991dfd212e3ee87371dc91c86709865c8617068c4b742e5963607a20b7c1e91b8629843ee8b1914d643d42e781e91b8629843ee873712560b941e486fd265a053c3be877f0eee16ac5cf8a451256297c1578a5d06860eac5098cb91b9a1e440b7830b0ec6307c697872723110b960f48dc314c21f7475e89f7079237ac75e89f714be0b9452283ab249e2972172cebd13ee370c53085ab21c2344a0f4c2e514d61df417281e915222b441a9924f055e29fc206c2991a9d07a642582e503661df43bb8ad1140e2a441a98f5706fa29fc0f487211ff2185c3058611081a0ec452a908d144619141a986f5140e169c2cb874d11ce22743448a3d157212ac05e8825832a25ea206c3c3081a378c6f286c91bcd10369668e0483d323a442582e503662a445688a071eae29fc1e1874306a61df40f4813b15223d5c53f837d06a61bd46f483b114aa103494a8a22881b0d4c37a91df243a23bc55c88150a4e46640368aae83d306cc5488ad11eae29fc1e1874306fa1bd43be87770b2e20942978575155e190c3a688e7113a1a2455c840d1bd20ec40f48a5491d30b940d98a9115a20df42b9876d239e2b22425c2e51b862a821d4c141153d0b960d98dc30b560b945518a8714c2371c53a8b9f196d0b9617290f5249e0b940cc89f705ca29b452e83470e5e06cc675876d079236fc375920b11890b96675856d03661df43bb85ab0b4e165c1728353034606641d4884b079236fc0c690ef0e42185c30586110a9220940a5910911d212ac87c86f5227229cc545872f15f944e66e3927514f229dc47e84e90ea5212e4fc8dc713f50ea60d986f50b6a1dfc3bb85ab0b4e2e7c4fd896324ea240447e88b9114a174c3a684d30c8644ac4ff83a914010b962d582e50672212c54042e585ca16ac425cb9f12a50b960d98a9306fa33ac2da877d0eee16ac3b685971502066450483c91b7e1bac0c68549104a04ec172884b11fa1e326dfc5ab0b2e06348778549222933ae0d9877d0eee053c391922b055e4d649ad8a81227233ac19c8dbea6b71bd41a98cad1b7e29f414c8a8ea6b31df415787770e4606cc3b68a5f14da29a452e872f068e1bcc4628dff1b7e1f0c1b08de8a45716ac9158199173e27da915c1b30b5648ac0cc8b9f13f548ae2b685ab0eda0df48e78199173e28120d9c777135a48ac0d953578332) (ReplayFast.packedGroup 6 0x3df291fc1490b7a48fa144c289066149167369244a39b0d0472f91cc8feb138c32187f4a70b22547664fdd89ba10748098fdd09654e0e235925320654e068fc90f898031c5460049bb87b626ea599cce9166543e61e790f8a04302f481049d987b627622e5c5650b954dfe1748f1a9c2711f470947038e6a1c0a8bfc3cb22fd2a7e0c18a9ea61300f49844d17856e345a451c573114531662b48c58a3eb17348fa4f6d82823db229ac3970a694df675c8460a3f702648fd42f79dc20bdc293537b803a03a445f537987a20372974d3550cb1494e2e6874524a547de79587d68d670fdc1fc936a81f70f4407d40dd81ba1aca7adc0e107a2063c2cc92ee96570d2c5954e758cfe4a442ca8e751e4123ae0b485cd1eb5238e28588e311d53cbe83b913291a71ab48fb458b8da24014469858b1e5d1abe2bb871725d1032635780c8a66b3ca46ea4ec78e2e3b1c9aa88f4a2671cec2bb850b1d9644ca8b7c6af266a45ba971c6af0a664b8a9bbc4cb02d1408e34590229f2b15dc3878f94a6eb1cec7734b178d262c5a945c4f925153e4e293865c81af05a406b4f919f220bf2272c4e51f254d965d0919d1a154d861d38bb3066a3eca9acce93065d40ae13c821a9c8b0f2c1968331054a079c2834e0b823a391403d91052002382a4c2c38d13093c7e2e08f1e880f465425384a9080e40aa7c8cf9105f53a4e2ae86371d253fde7fb86d899cf339c9a65347872e4d323f7c3cb0fdd1b4e32386d2a65b078c10e51958d3246527bec32d1efa088a98ed10504352bbe3a183cf15dd4c5e1e8926521de05a4996526587a22fe4079855b03213f2e3d087e89e4f1d0c1e787d58faa3f2c3eb4d3798c23c9c69b520da41a318292ac3d10525484e3628d1d262d032606482748937123424d85aca41709548da825893a3274419a89d6a2c311148384f198bd245826eac6bb02d23c62189cdb31a3e0c4c6ea516599363c6c6af51618bda1b027c1c69b1f0544960719264a23b00240de807b2141443639b87150e0e3c643eb829503be3caa735c0e31cd543c632386d6a15b038c0c850738ebe41c2436c4dd10d941263568b5ca05b13a436b502389d21b52805c68b0da503be83980ef0039137e35680c909bd400e0e88f8924953f2e3bb87e89e5b171c39783470c8613747a1841d11ca253c448911c8b1f13642c788f697eb15cc03490028feb10743fa4acd88e219fa39fc73f06592b2e3228f8a9477449412a4a059df240c24c1c03504a524ee39b91610cdd11560dd91932425060e547845503062b349ac92c7159e45948248f5914d1060e56489a70ada2a3c22a8183156e4d6449d8a7d225628ec45890ad159d24ee9ac8ac9134e15b4547845512762814565493b959215b449d898315972b3c1e081651592060c55b84e90d1644ac49b88b1116e2b0478288d7236640c452980f3032616a45fa86d493070f040b292d9054e1cec3ee90d524aa16ac3bf8982940b1f7498e44b58b2a169c3d64455951e2b2425a845503062adc5668acb225622c47828fcb20162b3c50287730e5a3bdc80d9031205a408c53e839514a62b043508f2d02ca44327e5d2c726b13df61529104896b2a3c4d384b5159211540cc8a0503062adc3c187e10792482c44b4f2d83062adc8d992ff1582294c1d990f0896b2b244d38a8f159612d4534837d06a61bd46e38f7d1f964d6453e872b1e5a2b3a4c1c1650662260c0c952d78d9a35e2796c1651e59060e23b818315914296322835b0e0141264d3933b14f9402e56790651595212e2da877106fa212a0c1cab703062a3a5abc56b0b6a1dc41bd83e510e221cc43b889d114a22e43c787510d9e174a0c1c9a726b24d845ab8a7d030624ec96383c9159a16d451d8acb068e1cbc0d18979225a402c45084ed09c22ab456084092091402e49d864326ca2ab251dc3c907da28ea5abd37526b2060c7a48acd1276059458e912d173e436c8ab91b30812294c0628ac116ae2ab4356841d214a456a58ec9790346269a0c1c9a7163a060c9b0935902ca2b3c3b9893b0782436c8ab91b31f7a063452980c5158210241d984e120162ab20c1c56d26b22b3c3b98a7d03061cc40d2933b153e29a40d1897925ae2b2c7ac8acd0b6a054c51d84d309c202f47c68ac0a5af3bdc4858855114a0564398834711be4b5c925831d0c762ab49a38a20a6eb2a7c9b9c1a5134d12d65918a3a835706ac25a53718b2e169c252536f801608fa9b6c17b023e0072102c205198541fe05f907ea6d713440b444b789c212da9b4c693046a09629b3c7370fad3e7e05a8f9ea6cb3eec7de5363892e09729b0c1a5153d4d262c1902ca63b0f24849510d81e644347f7516587824c72783cf071e7d3abe1da81770ee63aba4c1c63305123c5c4c14eaf86fa3aba443c4dd06b6221c4365155870e2bd2493c3b5269121b62b8806d124d100e43684029ba72ccc5304ce986fe4592599d15514dd0ea61d4899e96133bc43d549bb9376274a4dcc1250062048a4dbc9b906960cd44db49b996120ce44dc4b058596353a4ddc9b506960d244dd49d3936a274c5828b3299471cbc4504b0b9616370467482d51ba52c3e65182b9161d328e6e482cf19454d7e78d921096172c2c67b82c91bfd2b96572822b02394d769639174a4370854316921a840b337410283631ae207e468c4c1199ba)) (q (ReplayFast.packedGroup 6 0x1dc43978377133e0d1c46286eb04de2a7c2b580630a923c8c98d4063933e068c4b88a3303ee1dc43978377068e2314375826f153e0eac49a856b247e4e4454c81ab153a038c0c5817b00c506ae1a383ab0e5e1dc42da85c522be136c20e88b11142228c428885d112219042c485871f920dcc11381aaa7230ddc770931b912e379291fc3470b6a15ac0e78fc910a6215c428889d117223943c785d30d9e142291cc7c90321018e785818b220a166491c939100c546fe3a3923f26361d1c18b91bf01c2207298dc747062e46fc070936aa37f0f440c781910b56156c8df488b8a0a16e444552bba5762a8291fc317196d23f698d89f2881311ec6854317870e290451f8995070e28f42da856d146224a41bb8897146e0c5c4f993d912ce44b491f87d3120223f445c88a51e7e38c451a8a2f08122e7a91fc6eb0de648fc0c153d9870e4f5e0d18a3c862f0e1c18b53a79e7a26928b7c0e31cd615640c847238a261c8a864c5df2191442e37b8a9ea0d7310c8358daca0ab41544cc83351335428e09d852b075141ae23e8d96a0ab0cfc1a58a5c9fff1dbc3b98a948e47053c3918cac836f22640db4f978c4e4e22137c6f30b72428c19587d283ab09bc0ea4c199f5a21b259ec647132523e64cf88f91545279e3229018923716e44f347bd8f761ef43b787730e622cf247cca870ae62a9c3b793a7153e42c42dc88f91236306453a835b0c7623dc50c8f0520aa0e9c7ff4f698c8629da626c6f51add04e609c801c84a3128c12884a4989715bc7b4492782ee249a5a0c8f70f152cbe597833916812d0e0bb92ce965b172483549cf939e2cb243dc87b06862d0a5a2c6471f2e21b258fc77322dd041e0838b1e870b17848854273989a1b3c62541d583aa09cc5a241d5870a0752086cc05021a30ca9eac3b5077629ca9e9c56f2665431e4af90c6a3e3171c8f849db93ba0bdc4ed4aed8c5a3a6a0eac1d515d94f461e880e126b202e47284fc98e5e3f22174c2e906594f3e72f938e81df0594077818aa79b1a2c9d2535981c20472953c4e3254d044e0898c0b02222fba77dc2a526b1248e4d389231339279e2dd8ab6821f043c61149e590f62c324efc9e713ca3bec4ef4c198b72471247cc5b90de6159447c426784ce3062762c66d1d894dde0a38e9ea2870b4c6eb50cb8d7605a49e64d4b948a05044cb47cb8b9e1f2c6a54edf87a63942706c1350559381e40e8edf133d30667068c19086a381a374cfb10dd238da820c03503950fe61fb83f926ed40ee00682ac9dbf068c8474ca18c22328241ac60f106a11ea72dc2491a6d3826319827d1dbd20d631680f900c220d26a5c5ad01421b12694c77721d52376217850280a7014c46e4d27806a4332683ccc50f5d33ee414871d110533862bb85791cfd1ece2cb87b2998b165c81d4c758c4e396a62dc5ab031d20d602f883498af1404865850297ab183c74b4b5f96be2f524f5c5f107f23754820443389de27aa136d14b055d08a62e8822883f333146948dd903f233ea133c2671c1210dc60b426184c231d2133c4310866306a130c26718ae098462d426784da099c6834c7f993e338415e8c7e993f0aec1698c9e98eb31d469382631a9534a68a18cc49a3f26d44dd834f13c51b7e28586de998b34a466282071a3d4f3614080dca797289c52c81d115054f26552936f834a26b2905d0cd26de482a9e3c011001602229e2d2af02414f0e3828ee4a7834e9c55253bf8c1e3a5297ec5d125f94ef68008192a777087431992b28163233c19740ad8076010c2554001815a000405853b9804201ca8b9c3cd22e54dae4cf897103462a825f2cbe517c214545be504187ee4daa20ac42f082902be04780ae9f7f0144820445788ae3efa407c9a5034a2a720a2c80f02894ede45b88d70da14eb62258e82a2a34544895498b89e2262a055c08d0155420623c8eb1a10202c2055c10501550ffe0148eb107fd39f6014847d1c2639f405850418232021a7dfc62704323efa4c5c4e9131502ae21884790bf202aa4c5c4ed13152cae309904093a3274419f8b2a8b97172c4d35249a4922a9a5ffd3ad17fe2a5c1d18a72a75b2a1c55383af14e94ea69d493ad14920e5c52353a9950e292c1d58a74874f4ea49db8399074e2a5a9dbca49073a296a60ecc1d1c2d4eb61cc839f14e529469d686a90d5629429dac9a9267629aa33dc67b256d263e273898ea7670ec452d45cb935626bc2e589aca76322743e9426b84d626aa9d7ca090c8627fa9d6ca5b0d5a2b1a752c6730cfa3a9411f53ab9db616b29d4ca4b150e0ecc55353a795461bcc54f53a58b764a029d1c9810d5625a29d0c9970d5626ba751c67d1d452d2e569868b1571246e396876f1235249e3b991c71212249a5a4cb4916961bcc5a6539f8ede33aa9cec13122610a4e88b911502c24b6209cc233052604e4146539b85960b5c18c51fb8a1647ea936c46b24d94e660969114a2df0ecc8b753978ed6445a9adc7df15f1400e1a2900291e74d6c4795395898215729c9d0ef1ce51efe3a287bea723151479050c7919e431a8e9c71923a52d3e2e88b4ea48b06ec1c69244a71f1cbc1a087509ea31cb484f8f5124954e364c2821d052e073c18a538b839e0872583c16901c62c1a9aad3550cb5089e3ba822706e512de35484b6a713111432c5387855a34127bec1651e16) (ReplayFast.packedGroup 6 0xe5451f83472599065e1c383d317fe3632031c0450fc2018c0cb8e891465065e1c381a312e1018e02287e11d120e4453a838700c6020481490c5154e2a6c49b8a9c80c71dc42da8bff154e351454c4045808a2b4c0228a91061a018c02289a882e31c5484840638ee20dcc022819707b6018c1bb82b7072220740b88a2306aa43e453f839702b24d1c437887110e62144723889d105a204c59c8ab9017a06d456485b91e2a1e3c37886f90d06083452a93170386085a106c6810ace056449f893d03a20c7439987f31046083c55784f9094e0fec28c816b05420832107c64700da083a10bc3d101c2333c63185d9186d06d697682f702762abc2b8917a82e3207449f893d1282060439b8377056e07dc0dd841104e22b240da8a5507ea0cfc0b88a7f079e2bbc7be8217180d0fd62dc87711ae20f946b18ccb10e21f2444e8d6d1e2a1e3c35286a70de21be4859923c84e3250439b85cf0a161c5c2bb8ee71eb63b246008767155e18ec3268f2b04e20f3c0b2930107ea3cba138ca5506ee29fc19f83e51ac621d43e48e9b11ae35b468588d304e22b0c0718c5e88230e5c1cc919886e701140318ad0861f0e5c1cc89c8808b0114186d2a5032d01160cb83db008a0e42174cde9134501160cb881d032e43fc0cb936f0bfa161c39b8197034a245418683cf15de0594786930121f23ef40f0903d05d23b8c90981bb017201ec02282eb25d61abc12b8127092a1042186c1970bfa06944cb85870e6e0ddc4cd83990b6a0c344c9833d03a24d34437887110ee214444e88b91f122ce42e98f3f134613849d389a0861b06ec18685610ad2269c4d087171d910c363b885b50b8a225c4d180bd2052268479f88b1116622d445e885d113a21e43c783e50d02095c112837306da1624187830d10163d3c20d8e6b134917f60cb90ff032e161c9b7873717f205a41bb81a525fe4c5c9e889a5133601ec03e84e1072e264c4d0915b1e124d322c3c19700c611ee0d289aa84070e1c8ba4197832e0e1c8ba8587032f32dc101819721f1102628585771d25080e1018aa085eb1f240c742738b3215249774203996e2a1c4cf83910406228c0cb8aa50ada1cdc1bb85b50ee2102453a8a9f14320d0c44b8a9b08f6292c9d481d10ca62a642bc91090ece0bd4139447b8e6e2fe423d8a9d0e0e13843b3894d0af222d460c8a9884e709cc0d185d3062b25c42708f3d153909ce2b6889715360d0c0ac893312621dc42da88b1116622d44288e47113a204c18a831d0fa61e3c0d186dd0e6617f4341897111521fcc05e84f9100a208c82380010a3209cc15087c9185230ac3668c2c8ca701b479f8647041e20c445e447b8b6a2fe41e88a9d09c225340d188b3116a25c444e8fad017a1e3c436868115323e1427c8dd50f661f5a204c7170aee1d9a101ca870406267a18bc4e10d5a3f32101c3911146065c55287710ada1cdc1bb820314ea286444b834315360c5c52581d108110c5e2da856d17f22a7427081a30ba625c445988b501c202f444e8fad0f1e21b43408a9909f22bec2534203840611ec53a8a4b14320b9e1a18faa840716d42b6873706ee2fe453a8a19153a056444b834309c22a6c2e992ed05ee22d409d8a99102645ea0cbc19704060f0c3b68316840732dc329819704061d0c1e7903d05ce255c7be908e8ca7194c65b48af8e2e1dfe2bb88f48ca7080c0cb899f0e8640f417383cf034625c449a8f7c87eb1c1c8134203996e065c3a183cf02ca40f417482eb054e194c76e877f11464dd43c883f504062552451c0631545194e0cb903d054e2bbc1e781650f7e1d0c2e787e90cae194c3af91031e561e4481c86b120e216945cf42279322068c4b14197832e089c1c38a3c844f065c55041b5844e4c5a0cbc197036a45d2320d357135906d60da8587915e0c5a21ec1990ba613b44ff41b58722065e0fb806306ee0adc1c381bb032e2a94543893112662a8c4cf8a750b6a1dc439b856d033205644fe8bf9153a225c2708a9b0ba622c445988b5113a3eb43e9878f0dd617f43418ec9153210741808a9f0a0a1bc47a787330bba206c3ff81b526d603fc05e8001184d0c062bb8e772119089e03d93d0832f0e1c0318377154a2a1c551899f275216d42b681a312e2065c37587d3120222e444b8a9b20523cfc54c4197933e068c4b88737032e2a7c0cc89fd0ada1dc42da81bb1d922a6479f8897116222cc54d885d1c8e227405e878f0d02095c112837306da05d414b83010276451c28c90a107f601ec253814d023204b40c54197833227f42b685b50e2e15dc7648767153218ec79f889709da22d454d8fad211a0fec21e843900d2106c20e89711cd62a72031c747062e089c2c38063237e29544d48a9106b20e640cb8a07079e1fa46f54587844e018c91d8747062e1fa46b842278e8e0c5c550806380c64dbc3a38063062e2a92031c747062e32dc3a38317237e018c0d2899d132e161c113899a8b0f0d04397839916ad09be29389a080c71d1c18b81e90e8e0c5c8df806314ea089e3f492ca80c7267c5438a4b0ad60eac1a38063143207447e481ab90a22394925406386ee1cbc5198a87133e0d1c1378a9f02b2292c1d58307034625c43b889350b6a15ac0dd8063027605240a38fbd0356058c0c490a11e82048c03284d302e63ccc2e941ab926a3c2c91f931c80c7))) (q (q (ReplayFast.packedGroup 6 0x2972797cf2f07560ee454b4f2f94920ebc52d4f1594fe29541d58a909e132b4c548837d14d53c061e482269dd72b545698a7f14aa21644d44ee7940e2b4c53f8a9114d63d5c5684ed98b521664252824f094523c64d589af05d24e844784ed5833213a45004ec7a1ea266274dc07d023a049c27b87fc9d2326849d08c2a9d131aac52a4e77892a4d8a1dbc993133626441db89969ceb2afc3458ada9307260c94249ef9cc227ba6e5c9ab034625f21ddc72d208905760ae83bb1e6a3c0242cd323077221647fe4da79b9626b24f6ca7f140e3dd452a497789c213c44bb48258c8a369a113c2270ecb1d9441289a8844f089c50343b7876e3dea204c5bb0f110fe639d84090661072618281c905fd03d607a811b07f23d022f2c16901ca17920e4c2ed039124d62f085e7126901fe27b842100fe431a439d1451205218e4f68862852715dc1494407880a149c43984f90e0a101a733c25d04b2071476c4e5b878e276a729c6eb0f0a49343b349eb8d5630aa2f2c5e513d5382e062933e9c0f00d401983049147228c6ef49df93be10a47d345eb8bd617bc35f85b69bd71aac4f4441188222eca68fc2f720fd339e06d8124999f0e3c3f48d80993f142c3879167089e1d9a616c7571f8528ee51d825c98573cfc2768647244d30a60719336983325347248eb4982300d49024c078d9236725fac5e115e92d5e2f4901f12052cae33e85ac95f71ce47eb4af39c760aca4f6c6eb1dc9277e28589ec93b71f7484949498b8239ac2a58f64896f12dc4a449cf84e6060a4e4d073044527161e0839307d1270617b918c937f396c987473f854e1cfa139c3c521b609cc870495783be09f48fb49558be624d6795920f0cf219b412a492989b24b6a41ac21510691f2e14087ca924707dc68f490385ee452a47cc2f71ca505e61fc910e825705e409548eb868e3f2243dc35510f5237e94f89ce886703fc21948c581fe381a454c2cd193d228e1f38d6090ef0bdc8d1487585ee4642439c579251521be39a93c2908b0bdc7b3483185ee3d1a416c2f710890c0e17b830285ff0bdc17f430585ee0c1217ec2f705f90bee17b82fa87270bdc1c9438f85ee0e3a411c4a116551c0e3bc8702900b0bdc74847bd8bc239d23c7d0b725911db617b8af28e670bdc8274045808a462a393c2f71f210bae17591ce8df30efc94a46a7a10e399a064c3b901911a962bb8ec68d1b13bc5fa465387824c9a2fec47d0d191766393890281cf03cc0b480e680730bdc0e183050072094a2c4c3f913723ef22c3c3b91ea115c62788c6e88233dc413a43f5817a16f4752825287b71aac3de439185ee0fa21c6d2d105ef011417b922c871311ac27a90f71eca05f49b643878ac215b44d343738c864d0218ec341279d0bde022838d1de601141c4838d14650a864fd819913390a760cc8a0c84e34c844ca4205840a099460842038766291a031c9af0346260202dc3af07662722022c05b15a6011402d806315a904ae14e812a80c7018c1018cb6841f3c14832895280c7016c548820300b601143f2839115420e744d48377211e018c97f8a7f174e0cfc7d94063873a25041bb8a5520621aac4848911113a21e49e683e515720cfc1aa80bd14fe288c0b28daf0d86484c0314203870e016c51e406381c611ac705405b80b64f2402d83871481016e02d820f21fe2a1a02dc06305421cec138876f008a0ddc02d83db073a1f940d381a526ea256c4d38561112e268c101903126961eec4cb92671349080e2da8909121e227445c8eeb1e7e1bac76a89a080b7016c1018cb6823f268c4cb89a11e6e269202dc06305421cec138837702ca0c741c383c11e1e3c340c88ee30662031402d82f70306158444b8995125228dc0d188c112ce047c99f8a38861b0c344b4431d80c60a8439d82710b6a01141bb87e5133e068c4b892ff149640c4484890f113a22e47758f3f0dd63b5454c42f791d61aba150c063008a1f8415090ff063a2a1a150c27105ee0ddc3b7839d034a16d44d5872d0ad6331c44b82a085ef01143f0806305ee0c761c3931f22e90c563f0931e861b03cc4bb42f7933e0e4402282710ede018c2da83770ada225c47c8cb703462a8c54d89710e5a0bdc97f8a99074e331a138c045032e01141388aa680c7018c87f8063008a065c0d283db0722266c1ce83770b6a069c3b881a50e623bdc6738cc71212227459c83db12b637944c9902913410c2e0d2899a85430f6c1bb89ab1342379417b8922832f06944d7406380c6083c0cb41b5861626720cbca8700c7018c0da82a1032e080a11ec6fd1335065e1c381970ee216d43988ef7075e331c48788b9146a26542b681a30ba6259c270823d201e28e2150c387008a290a0daccb7008a0ddc55387710b6a2ffc53a8ffd0e6224244878cc7113a22e454c8bc515360bdc54f894d09e20c52031c063040606d2138c387148506d60f4806380c606d4107c387146106d65438063836a018c022820f070e1dc42da837714860ebc3988ef7198e242444e8bc5070e0ddc4e291c50306270417b89be841f018c3b880450b6a0ddc55383af0e623bdc6638909113a2f14022837713c6276c4ef4063808a018c10781b4842f0d6c7c0420f841e0e1c11e9320841f2a9c5518a19041b191446f406380c606d653a8197870e28ba031c063008a1f840cb8a3307de) (ReplayFast.packedGroup 6 0x25a44b785b5076640c4484890f113a22e479f85b912e63b2c3758f61071a25aa128c765140d024e1dc806707860fb4113903d0126250456889a904a23c24535835310de35847cd8f0e81270ee4113838d012509461e181650e7e06ec17b87bf0e863a1c49a895522aa1a643088609060a088c01988bf224e435a049c3b9078605bc907806707da089c049903d0e863a1c7ad84f10d4216d42b585d3116e235c36b81651e1e0fa40c88ee31f3603dc25f925b1b3d024e1dc83c300ce089c0b287bf207a0fb43a18e87122625f44ad896f04a20bdc0dd873f054a24d44aa8af50c22182418282230066007445f809321ad09464bd856b122605941e1816f12d6483c1be82e3112e25d47868f0f07d2064477188c1081e16a407b84bf04a1118e0dd90d68773019c37984630ae229fc52a8ad51d121cc45d983b91216243442a88d70b1a2ae43b689a915223c4453582f7037625fc84e86d50c761a0495985e715e925fe27784e3155e2b0c32b93bb24ad1db63f08ad11ae20d1c4d4457188c61bcc2b8913f142213c479785b50eda018c3b787311ffa1aac66381a302a624344d0838711ae1c5c2c692248edb13c42da80630ede1cc47fe86ab198e068c0a98909121a344c0da89a1070e227446b8f610b1a1bac91245718b6a118c37987e10eda29cc5428a470ae22a023b6c5b5149e13c46b88f5b068e267463789ae88c71bcc033897b130225b44b485b50ede1cc45d983b9198e243c4b988b90b72195c4b7895b1e8e15b40dd8153225608749dd84d312ee25d42318ff28b7326043f085b912f91bce11383c907da1bcc53f8ad11e2a358c19d839114d51bce379876d227d21be1a98c4c8edb1bcc11383c907da3d6c27885b50ad6174c45a88a524320e444cc8a4f14be0d1c1d58d628de7089c1e483ed12fa25ec4b683c9072225bc6e3896a8b7325ec5928b23260908460c185b90376060c5ab86f3256618ec108876c907f3b940c1482f90de0aba40ac76303fe349c6614649a4162bd22e5c9ad0a37371c4cd44b7a32a347a208c03519850ef62bc8afa861b1ce42bc928284eb272c06489d6842304ec28d40f381e60cc20dbc3b5077903ce5d58ba91d25019e86982750422019c11383c102ca3c3c18a81910b4a1cec198830d1c7e0f040b2873b0662073c0c880c51e1e16ac2d492d91e1a17440d18a9115aa0cac43592d501e60bac5618293254e060c0db8a6a8657295474483b31ee640c2186c0c50ba225fc4bd89810b6a15b4195825f01e60c344bb84b686573a4c9d18579185625ca13ac067042226a44d685b512b626740ce89911e1e16ac2d485a507823c340b285d1062a1cec96c84f1066209d443592d505d6344c1498a57030509d674885791d25084603390f9044d03261a281d117660ee42c392f71215019e86991410192019c4d48a9115aa0d0c1d7806713da3d3c6b1419587721aac20840c980ce06d41138063075e3bdc486890f107e235c45c80c90346398442c8f47141e4b52064c06312b626b4278915b134203241e283911ac60cdc68940c9932e4e8406482750b1a26940628e431345019e0338f0107d9019e8a08067065626a44f68ad1152225ec56a819504be0ebc5038a0f04210cae6e5856b068a06d411380630ba20ebc7ff901b1f52242c324885504220f1450781d126464d944d085750b95084611390ef07d20bdc1568db51a25019e11383c921de45047d38645068a0cac4d4897b1f860564284806711da23bc4178815042205cc0d8813b11f2345c689432b9f4e0d140da856b249623944288afd065633ac6e44afd9f4e0d1457e8f349b9325a47c0895a99d70f1c96a47f3985a4b92312c6911c6e3cc494946018d16212a1bac29906fa372218dc7711dd50b8e3b8837d034633ac4bc41d786360dd4171878b0c4a199c0eb86010fe51bf677382a112a61bf46e3935680b7292402d8f79950226ac99d8ad880b715ac86e805b1ef224b453c8a8504e616cc274820321f93de62b5933b128e2afc139912b1ec622c442890b480b743742b582e9134624544d785b304e6016c87e4a49952629cc545892f152e15ac8958273116229247828bb29c6726ac4d1899b132215ac8958f791c65250e4a08943125e24b46e38944a09f066499d8a0ca0772a445498a7315122a5439785b506e5409e5598a772676298a775c37d19d531c639686450ea246bc47288ef1e0a22e4638912b140648bc50049e7932226644d5856b13cd270e54b899d15263f0c39686450ea223944778f05117244ac545922f151a4d244e1429d853a06641068a08938f40ec4e349ed9dd6288a0d5ca7f035627b280fc19913ea0eac0e881ab11d53dd64c8899b13561cbc2b58f7504be19141b988a1023f37a4270811e9eeb266c0d58f749faf06644fc8a0d267627da7e6cdc712f93f264be90b112d93f0e2b6857315a13e9e4be8f5b15a13e267c48a489f2326bc4c889991d5e266a7c4c99d152e21645394f8594b607445424f8183a20eac4754f7593363dd44cb4f7b876a0ebc4fc42039e5e080a7b8c969076626027b3c5730e013d8e7978a4707662a127adc1a313552bf62da8dcb0e5e2bf27a8cadb150629bc99d89ac9e9f0f141134f47930225b44b5933b12b52bf63228afc9e6b068c4d6432b92fe25f44b7930512d616d47b1832b205d3cce5418a7306fa)) (q (ReplayFast.packedGroup 6 0xe5402283f10fba060c3fe82fb0da621ac003c5b704be141407f8ad5127a24fc4d48ad3140e29fc55c8a910b923ffc86f8567165a05dc7fe89271212243c5618e471cf22064072846508d2061467e804f155e033c4d98007101116de0c183870b6219049a8876f047a16dc39889910edb3b540a946d380c601141f887dd07d20e543b6818315aa26a45698a0715722d2c5488a550b923ffc744891b02ae05dc40b903115862424486890f113a39e446b88190f1211940c286eb018a00e467e8a230da62aba3b6c38726a20a84445819914021db44fa488b93461db44cb42fb8306018c1f48395008a0fc43ee80bd05f625ac43584b18a0a2b544d48ad3140e29fc54885c91ffe437c2b38b2d02ee3ff4484890f111620640c280c5096223a24b5c06312d302f44b2cad51352281c5488a5502ae05dc818890f1032061406280cb11d323a409142fb80c602f43fe80c703060fa402283f10fba0e1c2d893511ffe258c1ec85eb007206ec3ac90a705f5258e03183e9072a21ac11e873102a6134c270812301ca24d22f5d3510b620f642f582a112aa3a444c94955887a066445892c313e917ae39d857909f23eec2f58123018a244c82e933f126b26940cc8a02922714440b08efa91d313d456148c194e6351454447fd8306011403183f10fba0fa43fe83870c822304474899d0f8e3e4481483bf0b9523a687a831b054123062d888a921ea4b7c21e48a9933a266447489a08ffb2b4c4d48a91063629aa3e3c99d13320ba452b45cb817a172c3e3811d024e435c69e84f50ffa4a14451c1cb0bc208fa3e3d3c7130608fc33985e1208209722eaca97135e0c6c53845cb817a47b427c89830246027468e92570ba916de0cc873105d2054a2cfca85135e3e141a193648b0b1dbc7fe87bb0d562c82238ce7515662ddc51443f59e6215e43f983bd0b3d0ee686b811c876305a427b85b6868b02049144045808a2b8a108c3b1042106ae03183f508e233f2022c3f112a6172c02281aa84230d6c6b141ab868a172c5038a9114fe1cbc4d48fc302ae2b4c03183e9202a1f243e38a550356461c0dd821111460ee455785df0bce247c8aa8ac30d3a109c2358b18868b19042e5804506890fd603180810b090d161f490150f861f1c11e85cb018e018c3978345230e06ec108850b11460ee42ef85e722aa0fd434e48a38a1606ec03185750102086c5768aea868b16d42b58063068a0a8480f8f748b970fc43f0911b0b963b1c77345cb9dce0a8437e85cb135522864508a831e6629cc53b85b50dea3ee2450c33b0e5e40ec6e38a0b246e2ac2219c4331316263c4c6486f8c9a433a430c76b1e760aba3f6cc9d11520b3c15c8c7a8f6f09e412a47659606353a2dcc5bf20950b162d1859d21823ec213ac57313e227d485289fa84a33ec488c421783763bdc48588550ee60ebc8548fa90dd618ec9c640678b623db2031c0670716218403141b58ae6085a031c1b500c62b420dac06707160944968806314fe019c1c581b500c6094496985b904ea0fa41ca872d141e427c4858855114a26a40ac83471c620c6445186eb052e0b14695898514d509d613a857306b6295432280c90e022cea2dcc06704a24b1c0318ad484a3018c12845838e5a15ac45085831f51018e0da8f5b00c61cb42b581b509e2089c033838b07d20e54507909f0b724be435587651f1624342c185b30f6e060c46b86d503461a044d1826b134a13cc93647bf85324c92031c22700ce4b1c03147658e5a15ac2d88ae10b7106d60da897a8e7f23ac31d938a8b0f1bac48141b58eca019c1c581b507d20f144b141b58eca019c1c581b525a2258a0dac7bf0e7e1d944b1897d036a25b486e896f0ad6406c485890f114a22e489589750b0e060c4ad8fc9236e1bac29389728b0f019c2b5896f2036243c45c912b12ea1a6c48588a512d2161c4b2877312260e2c2d89011129a331c4b5897712e606ec67a8d1f24ae095405b900124251efe39f89808edb04f4818473f80ce1bce3ed8af8827f3be447d413d8e3e243a003c13f027a001a2dcc4f11bd5163648185e9256516168458aea8aff0d6c4ac83451399019e03389ef00ce369a2becf51152915c6751823e807306ec182829b229239b490b80391cc633d228dc1bb1cda00e4019902a896f1b3c6bc43ed99be3c6c45643b9a56619648e58bf487670b3c66041d780f2438a0dacf7112dd024e59f927480cf019c049822703ae06d47e28314836b024c11383c50722075c0da838d94fe2b549da8a90836b075c0498227078a0e3403181a3036a344c877899b05320ab41d78d52871b3d1c4b741d7844e024c0338b13012633ac0eb429b860a04c417e41d780ce024c11383c507da097c0fb838d14fe24f449f8a9115a229ac4d48f090ee21cbc19d82990dea3f0c0ac90452156239447388ef0afa16142bf885110ba0a6c424889d03ae1fb21c6c38d034606d4689851b13550e364b6896f1f9a25aa195ca7f140e2b545488eaf14d50b8e0cc8ee68127019c1dc8093044e0f040b287bf05c60e344a08a5515aa3a2454883b3206236346c4890d0fc23aac46b873b25b2163474383311572073c19580c5175e22fc25b82b2871b0b8c1dc8093044e0c54508816507824b6403387bf00c61aac1e081b5071a3c3c1d98edb0d7e3622171c0670772024c113897b1302) (q (ReplayFast.packedGroup 6 0x35c11b8585121a235c484889d0ede0f243f08057160e02e405990010552029c4f68a7f15722d2c74481bb0e6216ec9e6888f0f122b0c3758c290072240c55785770e6a139c729423781ae001c1f483c915a9035e031800707d20f241e0839507e21f8402b83c5160e02e405990010552283c2da82e70ede035c2b68237027b29e409e83da846f15b43b785b500c60fa41e483c5160e0e545078ffd0e62216448481531c8e134c11b82fb03760d1438b830505363dac8828ce6868b06ec03183f107d20f141e48b070782060c2828b2d083600e439387550eb6497497e42fb89d22872173c5b500c6001c1f483c907820e541f887e100ae0f1458380b90166400415480a7135e39d455f8a970ada13a489587711166220444e8483090a1e241fd846508ce1bac5638f2501c611c40c580390b3240d2154c38d0afa16d4063876f01ae15b41538a7314f23ccc44b42a78ada1cc40a98237267613a4532423789d22a2a0b6ca132676285a06bc0cf18521722063c9af14e215b406b405780c6001c1f883e907921f841e083c5017a015c2be80c703762b9454189ad144e4f2c98a40c7817a0ee497680c680af001c03183f107d20f243f083c1078a015c1c6823725da05b41dc423780c6001c1f483c9078202f402b838d078a031c0b6c1bb13d9015e031800707e20fa41e487e1078a0e5450783c10ba216d402b857702da4bb438b83b90a4e06ec15382a90ede15b4067416d80c6001c1f483c507920fc43f080570b7a15dc2da8395141e0f040a3939702da1dbc06788c1204e3c1c1ed416d935e2a145388a9706fa103202bc5b500c6001c1f483c9017a0fc43f083c5160e0e5450783c10ba2060c2b08237018e06ec0e281c315ca06543b782a90af247b427c807702da048c07180d50312007428883bd07ea1a4c25383fb00ae14642ae890511310aa63b785b5019e23041548a7713d62852154c5b50e62216487e84ed143506564d78a8505ce28a20b6c13b0386018c1e480bd078a2c1c50783c10ba215e48f684f900ee048c06280d5031200742888fed05520ef46169195032a05b45f342a78b3e28a20cac99b135e06548ff42378b6a17543b7814711522304813815d02820bea0aecd4514b9051e05e84f91f7640a4091928501aa228c86b40f580da10ea06bce75157e2a5c274884a818f14b400b914911f102c65358a9113522b4c4268a7e809f4f544fd4045877e4ac43828292800f011403183f107d2013c05880f510d6001c0dd919301ae02f405992bf018e051c38b89030be23d02063c1bb018e170c28d92170eb21c54288821d1d161eda06bc1bb10ea08cc13c827f0502087435987591ed6146a003c06307d203d443580b1009e0e5402283f10fba461c11b8007028e052438b80d70aee142c063813b054e250453f8ab916962a4456a89a915a6281c3988ffd0686437c484890b02ba22744098297279a0bf41b281c5068a04740328ba30fe605cc3b385310aae1ce439a8f312086399c33692c115850d1612782431a850a9e32085b526a208f44048fff0eda033c48a907912be3daa003c063000e060a11bc06301ea21ac02280b1018e013c1f880bd26d208dc2858577028e052438b89210e26035c798811d0ece2e8c3f942378306018c05e83e901ea21ac1ca804507e21f7425883870b624d447ff896281eb02c4063804f008a018c1f887dd07d20f6439d8345037647241dc86d30a1615dc0a38717115e300417e864d054e0c7c191821b07ee03d47b585f3046e094a1dcc0bd21ae14b409191491cee0ec638b908c868b011403183f10fba0fa41ec80b1009e0d1436988af0c760ec456a8ad3140e295455c8e8911f6243446b900a876322bc0a48147018e0ee41d8895f0b9219049a88199126a24dc50043b98d4a16bc238864905410ec639d8eb90c962d9446785ef0d7e0ec21a2c04500c60fc43ee83e907b202c4063804f017a0d1439d850b0aee052438b89210b7a1c4c457908d0a4e197447185e70bd24304093811d0f02059c2449268868b018c1ca80bd12ca031c0c183870bd502c602283f10fba02c4435857d065604fe2348f91133902c6022804f029e15dc60f81b300c60fa41f887dd07b21cec09f801b029602e401f80330771006e006801b026202c209fc5b70b960d145a58ad515a6281c7848a55157204fc9d243458c8216d49a882a10c920d14807865701021724361822321ea0664121837d13ea03f469b46498c9215b44aa4649934215a444545cb83e203e42f391810c921d9a2dbc0bd0b9640a4296906d024e047427a80fc8a5b2c5c12e40d781ca035a17dc5b11182226c52e8d4514c5013e022804f0aee142c03183e9072a0fc43ee82fb018e4bb438b852d05fe0c147908e83052e06ec2ca85af0b6e1ff48c3880914fe2b544d48ad3140e0d0c0ae48098b9208f49a88fff0ed91ff6285873b115e0c84227476d8ada1cc43b645c9935e26b44d18937134916de2108dc506460f6217dc045009e15dc1f4839507e21f7417d8a9115aa2b4c5038f0914d61dc41958177077e295481889091eaa0dc414b918e85f70bec23483bf26ae15b42da9351054243d41be819912aa3b842b3c897140111a67eb82a085f726744d789ad13320df42da8f91077e265c8188909113a3d849e686eb1e46268a067c99b1a8a2682027c06307d2) (ReplayFast.packedGroup 6 0x2d2c94040cf95aa2a4450383b514aa40c4484889d178a25a455c40b19352033c51140939352281c1078ad111ca0eea00cc00f0c82001c00782f700323b1a007c057002a001c17b80630ba20f0432981651e1e4bfc8d990ef1dc634241f7800f062a4b642d28f9b1d1e441439d8ec9037a272200cc007002a0ddc17b8057054200649a8873b00c6024c07980b10df2178c2f685f101e201142b681990b7a159a079c5b501e615b40cc8955112e40a450040f38b6a265c8188909121e227445c8f611e7e1bac76489a08127018c003837705ee005402b82a100324d4404980b1077e1cec078856d0332225c4928a01017a16f43898293008a1c1411a869311b2095a078c73b0ee216d44c883b501e226842b484ed1e7e331c44b88b3116a14e44d1889d1f5a0c043758f6081e3245439d80d70b92039486384f71371035e05e85bd080d02c60c1939f11521f1c52b8f371c09024e00382f7002a00649a880570e760ddc15085b523be461c04981830aee03c44cb80b120620f9c48480d7276103c68ef80cf869e4b32058d3a11b1203cc7558167062245da049d39f160228144cb4019800e005415087e100324d441bb806307de02c41ca81990126282202bc057002a001c063c2f70719015e00a800705ee15f4003801500c60bdc1bb85b500ae29c452f8a5d0ede0ebc77b815d1212298c44e93cd133229948148a1306864b3202bc5b5000e0054031805706ee03c40638a85125a266c18d856d0306225c1398a791ec6291c1ed8909121e227445c8f611e7e1bac2938a76818f03c4003801500c6015c17b8377018e43840ba92cf128e17544e740c7802a018c0788dc71ef21dc42da8f2f027a031c99d80cf2052403c2e440c780c604f488e801500ae2c1c00380f11b8e3de414c82f7135e175406383391f7a060c2de83e70aee4e5c6e0413d802a3cbc0788299027a4cec77b8993132e242c0e88337261504f6003801500c60bdc52d8195017a031a078c5b5000e0054031805705ee0ddc54b892f133a29cc3b7939f030609cc7c480f11e5e05b481482a681e316d454b8a7315121dbc3988f2f198d015e02b8ad300ae005400382f70655015e00a800705ee0ddc02b8adb14162a0c54a8b4314dd015e003801505ee04fa00ac00705ee018c00a83c301e2015a00ac015000e0bdc02b83c913b6018c87782ad128a2a0c54a8a6f15ae36d41d58a5904e626b4391818280af00545698641002b001c17b8063002a0f0c02b80f1a07a43bc97f91b32605015e00382f702de00541e1920f0d42276c3a1805701e2001c17b837700c6281c4d48ad1152229ac0bb815706361bd41a98771030604f455786430e9a23944738891113a1a247b0878b157216bc2c08681017a4804561891f1fba295209ec941205201fc5a58ab915861e2c2dd858e81e3015c00382f7002a3b1c2da82f70786276c1bb8063054202c47e18199141249d444b8901140222e4814843c816316d44d5856b24ea225c48089a3117240a479f89a080af001c00a805705ee0f0c4ed874306ee018c50389a915a2288c5488a6b12820c6c37a921d0422060c5e18ab914aa23b493f8663158621b455780f11dc23eec19681b3119d015e00382f7002a0f0c4ed8ec700330a8400c819914120b944f8401993560b944c94015800e0bdc0b780150fba1cdc4ed90d5072a006457480570161035e37586fb107d02c605889a914fe2a44535818306720a6406b40579d8e08f4150829900ae0c6c19c818301af20bc6e040578b6a2644454817710c6060a00cc00705ee00540b787dd0e6e435482b8e5b00c6461c12488151dea081417b880517aa3a6c9564015800e0bdc0b78063002a0f1c00c90db24ca03842ad93170bca16243eb93d10d6e01f403d8265027a13ea00cc00705ee3b9c00382f700ae0a8437e895313223d5c4cd4015800e0bdc03180150032447403180d7125644b206bc063128644b200cc00705ee3b9c00382f700c6015c15086fd003240a47194057800e0bdc763401991421bf44d54015800e0bdc0b7806300ae0f240f6813d002a252c8968a2302a605a401a81fe802b0f2403181ed000e0bdc0b780d702a605a40ff8019006a022400a8fbc803343bc03b807d182200647de4169a77e44e431487d682a7018c6618b271dae44b400580b9235a095a09ec3c900c645bc0b48153225a3eec330813d1445054e1e4806322de05a400382f7225a3eec33080d7027b10440ff40d79f46289202bc007230e0bdc02b83e712a615fc6b84057800e0bdc0b791c3076e1bf417189f6807315b48ac4007800e0fa41ca83c10792015c06b800707d20e541e083c5027a0f2402b803915aa1614484889d0ede0e344f68ab9169606ec67a85bb0f1245142c3413d8072001c03183e90792015c1e28395141e0f042da82370ede0aa4173856d027a15b43b785b50e6221640a984d305f6118c09142e78b920b9c7c642a9846e1dbc2da8063000e0fa41e4803900ae0e541e082a90312048c26982e70ada0a9c5398a5d0c0229e2173c0cf09ee172211bc5b5000e0fa41e4803900ae0f1450783c1135e39d455f8a97018e15b48958771116622743c486eb032a06ec4398cf4832b018c57281948073001c1f483c900ae0e541e0803901af2b4c54189ad152a2b6c55e8731268900e6031800707e20fa41ca83c1078a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c51783971461054e0228a3302ba054c97f8a2a808b05740a9853d13e601145218d25008a290c99c815c808b14f44f9899502ba0e5489a8a41147a01145178391145a276c19c8a3f02d247aa0aec17702ba05b451e899503060e4c0cc83eb13e5060e0ae935d02db057451e8045145e290c39889950ada06640b689f282ef28f451f899502ba0114517872f0ad60d1c0cc89f302d205b496383c914820e4495a8a2c82db05a40a98a4302ae12e20aec15d147905a60a984e109d213b451c8a371e7a28d20b3c6eb0f0a3fda0aecef31465055e2da903e82a7259c9eb8994827f1cbc5df40b18162284a09ec11f15721364561411f89c213a455a40f38b7e46f2078c0b5019f11bc6e640c9a55236ba058ca1906f2285a031c0571b32368c3658da480af015c36786cd1b55015e6038d9a808b01140318057000e09c47a480070971018e02b80071481015e00380c9145a015c1e1839080af001c02b80b10306290c03191b322ae382c51c40c980ae001c518818306362652058c783000e271400388fc802b005450693b3152d015e02b8783000e0e4c8c540938c1e39ba03fc56d0ad2268202bc0630782059496c805727260f04786829280c7001c4f980071075016e3898f9280af15dc39d850b000e1c5c45780450ba20f040b2928f25b20cc42ae82a500c2015c1fc883522660c140a4937a80af15dc94781650e2e1cec7e28e4502920722022c00722e9006639f8508802b477c0db89fa801f29545118a6b1522346c53f4007800e00547ac8007001e2b445488941002a0e2c031801914fe3d2496892f315aa281c3968177076a4194485890d121e229446b88191352055c0da8185144621ac062924714aa3a2455c8817158606ac8dd8aae8033001c0078ad1152200544d48fc3068e006456a820d042e288a00ac00726b6001c007838b00c629ac4a08a9115a226a47e1835300322b5499d8a7f25a2281c8f0901920ca05dc10783b502ae2abc31d8645121e239451188191c2a0fa443591a7030a060c52a8327019601fc561400f800e0e2c02292d1002a003c02b8a08801f003c7ac800680af005489d4045801e001c7ac8057008a003c00a80070716018c54989ab150228242b68ef707d2283c485890f10aa22e4991912b144a491c55d4057801e00540038f592275003e00a800f000e2be43ef8a6c808b011400a800715f23d643ed8ad8808b003c0038af90fb629c200ac057008a1cb402d8063000e0e2c00a92d10ad6024c4fd89912036242c48788a5117206d48959187248e2802049c057008a016c031800707160054968856b0e8e06644ce9065041e243445888952256268c923922f230e269432284e10d52389c97c894d0dd62d741378182808b0054003838b0089015e02b800680b7001c1c5801525a2003c763405787162b8200ac0b100c6001c1c580150032015c1f48395141e4b4c86e856b0e8e427c485890d121e229444a88b922560324270894d25f22b2c0c1904900b6024c52480f11439024e38e92470a4e286a02dc05b012503262b580c9036a033c50e8a8b01e329e41a38216819f491c9178a1e8193024c91789a48163018c003838b002a006402b83e9072a283c2b589af150a0d1c0588abf225613a445888b510a2229447585b31946400c8db81cf0c7628a48d38ab28163018c003838b07d2283c9699247017a065202bd0dd0ad64d4405893d50332015c4ce899b04be222c0649247230d02c69a8856b0e8e27e44fd8991068e0a7410b918680af15ac3a38199133a266c02b820f0b6623944d1924b00b7491c4c94057933a1dcc87e8cc7023d013e79f912b155100560078019002a001c031856b14e2297c52e892b13321dcc1068ef7075e0d1c9998a13121e298c67288b92256299200cc6f3000d00560078007071600549698ebe802b006400780070716018c52f818314ba29c44cc8773040616c475f82a7028e005200cc00f000e4b1c76340158ad61cb45228a630d5613b44f4400f800e4d6c003838b001e4b444a9856b0032001c1c5800f25a2005402783530ad6001c1c592d110d606644fd93af0e0227d2027c991133a09ac80c40158032001c00780150ad6018c003838b25a20fa44358395033227ec13a901b2052243c38f8a00802b15ac031838b25a20adc4c8899d13ce083c80c8993116218ec040912b210a268c05e85c10d36096433e9310801f00643da800f1ef22a4a007c0190f6a0adc003838b00c6003c1f492d3141e0e5400a922f028e1b0c35580b106a635b200ac0070716018c00792d300321cb43da805b00ad003e00c8015001e3dec027401580c6001c00c80cf0f6a40a400a819913f2413c4fd40cf8ad61ed48c2895918e2270a007c0b106a606649d7800f13fd02c64cd826b13420cec00740938ad61cb43da89a305d24e842d989e880af060c95e86f71eda266c19d88f08033001c1c58019008b3d2496893508033001c1c5806300324b1c1f489af150a251c56c8395152e15b485a885310ae214472388b911ca2bdc89591b72496060c55f8ab319ca28a200cc0070de64d4200ace331339003e2768582800f00645698019000e0bdc5358019001e015c00a800705ee0ddc0318a0715aa2a444a089a902ee0ed43b7831b0306024c39d80b1019e0efc71786f9052e178c2f68371008a21742d785bd11ee) (ReplayFast.packedGroup 6 0x1f1e4a69372832f22c44488b5d0d52065a391ca9f15422a7454c924922a62532205c7e5016a1f9c0f8804308aa00ec78f83bd0fb61c8c54f8aa1154e2a7454c894d083a191c4588a1911223c142058b8514ea3f141d347238fb61f9405a804300763c7c22a81f10e461f743e381a5167a26823e3c04300763c7c0e09373077a1f1c3ef47e195661aa455547df929a22cc72388b11122170436a86810956331423287b10dd63ad43ef89a10282298a3efcb5d0ced1f7605a87db03e22abc32387dc8fb71f9405a804300763c7c22a81f10e460ef43ed47dd837a288a3edc7e51e3e1b5c92480f10f8f065c35486768e470ef44688f050e462a8456a8ac326962a42391c8db11722344448894d159e2b0455686a91e7e16045ae43c7877a2b0c5578a2301e22d121dec3bd1586137455743bd89da138455541f18fca02d4021869281e32b543548ac2816b1f9405a87e709f217042e885e50d261a5c39180f10c36168423683eb07f20ef422786bd00c502d61e385c108aa1f9c2f280bd0d2e02d425584a70b4216a423783eb0fce17440f8875f0eae43042ae89b1085907c63e381cb0bbe1c0c06280db01c23efc0f881ff1452287c511933f14411f1e1f5814f0316036c0708119003a0ebc7f683d3063e088205ac5c105ee1c443d88faf039e331408b80b50e070fac0c5433f94fe0cfc4d445618a82143c2e44455a2ce1f9a1e3c5d11cfe1f943f3870f19c22ca422a8017016a03540be927304660b9c1e3856088ab39fc3f387e507d611543e38ce10e1e16f42f280bd0e061ecc42288288f8f1c3c67085bd0c361254381882905ee21142c781850ecd1c0e00981bb2229115673f87e50fce1c3c5948ce10b7a142c30d85d108aa00740e5817b02621c0c2e483b98bce11b41dc47bd94ea2a9c4cf8a6126762a1a3dbc0b50f2305f4939478b832e2b523b6c1a5134119de0d289a48ceb035406d86770cea1cc239fc9970e6b069452a473385f234847f647318ba2439c00e840d008612922c7c7350e720e3418d87b0878f1c4c38b85770a160594457818521820f1a022c58f0089051e0a3804481e703cc02247239636011238fd11d0089165e2cb804481af035c022452d8a5a011237eced900891be686b80448b0b161402246f394760112374ce7700891b4e4e080448afb15f40224139827201122b3c56700891afe69480448d67491402246af90ee0112355c875008911a62348044887b10f402246a59f06011234dd0eb00891a669b480448d2f48bc0224693a0420112348cff90089096e12d80448d1f3e840224689a0b601121f3c3e70089194e756804487b70f6c0224649a0520112320d247008918968f6804487870f0c02243c18782011218dc31b0089180634980448be71a44022424d849a0112127c24f008906f60de80448387070c022424b84960112121c243008902fe05f8044848b091402242418482011211ac235008908ce1198044816f02dc02241bb8376011212bc257008917c634c80448bdf1a5c02241bf837e01120e2c1c50089094e1298044816702cc02240b9817201122f5d0bb0089179634d80448b1f1de43cc858e8bab05948ed425184a2011205ec0bd0089163e34b858e87470e8c87645658aca05722e5d0bf003917261dd85c387f21d9a2dcca91053229fa2dbd2a114d502ee05d83ae8b3f04dc47c82ac858b19e418a4185830a0b122cbc1850b7109460c2825081af061406b458f830a1892075c18501d516260c289de8b0b061441e4583830a44a21c4c185071115fe0c289568afb06149e840ef830a03ba09cc1850271159e0c286e88ac3061476f453d830a4bf228dc1852779141e0c291d2897306147be44b1830a4de2241c185270503ee0c280fa88e306142834469830a4652231c1851c8911560c286ae887b061422a4411830a4432206c1851f3d101e0c28b0887f3061479843f7830a3af2076c18501d903760c280dc87eb061488243f1830a47ca1f7c18523b10fae0c2900087d3061480643e7830a3bb21edc185252d0f660c2927a879306148e043c7830a1cca1e2c18523710f0e0c2919e878306147a043bf830a233a1ddc1850f210ee60c29032876f06148ae43b5830a419a1d7c1851f790eae0c28e50872706148454391830a41da1c6c1851f610e2e0c28f1686e30614778434f830a3daa1a2c18511910cde0c28f4c865b0614795432b830a22fa193c1850d1d0c6e0c28e36862b06142f9401d830a007217dc7c916a90b9e0a5814f008238f2172d35f16150b8e6b08d6f05b6332a154c5590a923f3a12ec25d00890a9e4db833706920d3c4ea42a5856e0fb2150c81d26d50a7650c829394460a160d28992800f001c1c74275936a26ec58a4273930e43444c4427199ba35c415d8d5e84df09bc5c58bdb05922f1a137c26f24be2e42137c2bb05aa2f4212cccdd1ae20b546d84255975a232c5ba4249a10e4eaa11ec7370e760f4a11bc94d1c92293210bc43f085908468748044841f1fb463f420d84aa0112003c007072508162ef911e8407392c3de41ed834a26620e7c59721f507260c2909a836f3b3c8d086e70f6106ae8a89022832b35ec1f18d6a830b05dc9a941838f9213420bbc007008905b612c804482d334e4687826318c505761bc86f72399054e3bb87d9266101164ca804514660a140228a3302ba)) (q (ReplayFast.packedGroup 6 0xb54653419785a60b7c6f9414782ee32da094c6270c5a0a3a066c2f7019a29aa06bc17714c1033617b817714c20bdc0f640b58f862caa058cc67020230ea007c0b1009a02d40dd80cd01ae1f241e7838f001e12bc78c82af025236041c78b331e662a941ba8a8682530e3c6e98d80801f033402680d7071e0f3c3e480b5037602c400780e31e322b145338a8d14f60abc1ba400f801e013406b83cf0f9202d40dd816f037a02f405d880f09ea39ac7218589024239fc9578def1bf2311c63980ab1be9035e05a81bd075d033605a81bd075e02c40668f19009a02d40dd816f037a1f343e483cf0d4a0abc06b80db01aa007432485111fda131c29e8521029d035e02680b5037605bc3e486a50d7e090405e83f0817741544cf8a61067229d205ac00f009a035c3bb80bb0f920f3c98686a5032e349c414869317aa07fc05a40bb81ae02c42f2804d0b8202f47bf80bb05ee20a425585a9031a059446f93a91ac502ee2f2804d0eee170405e816d01760cca06bc0bd001e1a841c7812902da19e405a8147154a16d461580d71531051e007936f001e04a405a800f0b6a0e3c05e816d0cf21a8461580d70ed904a600780b50cda1a0400780d7025216d49e44129825206945bb89a082532ddc54c40d7871e02f405884f9028e18947dd812300ee0ebc06a80e305160fdc00e86c10e66189c1868ec32782209455140b18162013205ac285143102c698b80350af9003e00780b5016204a402683d101c238ec93f81bd037e06ec25887e91f8a0ab499a875901ae397411983f5044104a602683d101c2170405e85e5037a05b411981290a35035e3db9107003902c605a804d001e0f440708e3b01ae099480493bf0eee29fc93f80bd0bd617941e48d2702da39740f981ff01610996026800f07a2038406b86b7017a0aa4753828d04ca4d62154c0bd009a003c1e880e101ae29fc05a8e3b24fe05b41308e5d046607cc0e1851b0b3204a62d4812883e70ab418989d1054e2cc2094c04d07a2038415440d7a5fe003a05ac04d001e1adc17b804d07a2038405e8241049a0a343db80b50b3216a405684ab07d60cac8838828816b03842e8917f031a146c2a4854f0ab606f40f9400f816a0e3c02680b505ee05bc09483c71efe181405e86a507e204a402680b505ee05bc1e380cd1e323b741578f7f0e6e174406d80d51c72062406b8fed003a06f400743c7809a02d417b816f02523b7406685c111be0f1c20586750d82189c2f28be688170bdc2f280bd278a2f9a1e3c04d016a0bdc0b781291dba237c27c8093078e02f412086a507e31edc5d7811d07ea349a1e3ce39023208840ff89c70ec904a606685c1016a295417b804d0ba21f643e487a1017a09041e384ab0b4216a47f48b9f0c6604a21e3c04d0f92010c1d742a9815a0eaa094c8df182634d205ac04d016a3c6409482a90fb21f2402687770b8217942f580bb06661edc0c886190a920fac0e191210e490cce2e886c50cfa0044005817d0b5a153c19540bb9a3a02ea154c04d0d7e04a2130cad3240e2a82094c261025102ee05d816c84c301343e087c904c202d478c83f1007e010c0de800d03860acc01a87c50fd209dc94383330a920aa45ea876686670ccc1e343f18f920eba130c04d0f92098400483aa84c301343e48a551c760fc400e81c3037a0c443628f0904c10fc602687c91c7610340be8e5924e50f1e5698aa115224ea41bd8d72816b013427a80e308d639ac87b8559019a04a43e087c90326166405a412995a62a842058a90819b11ac27a90f7009a17043bb8949016b05f4398404d819a02d40bb8129009a1a848928a51249203c42da83c709f21f8479f88b11e0a0fc4354838f152e102e1bd8d8087e303845638ba715e229ea1e3c04d0d42449452880bd07e1013605a817702520f1c070825f01fe060423b80bd009a0e3c34c43f181c2048a1e3c0b5078e2b5499584f508d63c9455984ed1b410f1e06680b502ee11a41f88aa1078e1b0c54e84e10816388c2b484f915310f1e27a80e324c602f41e3440b8b6a1dbc270840b0ba50fc606680b502ee04a41f886770ab239ac99543f188d20e3c1f88a9106f602f41e38e1a87e31dbc1d387bb121e22e42d485b51e7e069422a83f1134111a62cc8469154219dc2ac81651cd60cfc3618dfc8cef36bc85c86c28b5f02f436944698b7a16bc2ca876f08aa267c20585af0b2a3cfc01c8a9909c23c9454e4455870e11540d28f3f22b226842708f25134911563b7840b91623c141d387ba819b05dc09493c915a501366218daf18da000404687ff100e034406684af009a1af43198d18878f1b0c7558e6b2402074e2138468825302d40948697017a179407f84771a76310c6d68001011e1ffc25681d304be1b0c0f8ca511b5d065e17b85e5017a1a6c0cb87aa81af053c01f929b01ae1c4c387857725e206143b041978b4e17043cc871d09564c4473f4129825217040bb80b50bca02f412087ab0d362bfc2d38cc522fe4c441b78e7f0a561c740a2c8df1ae104a62e080b501fe11dc2f280bd0d2e09043d586c30d3619f43bc8cc50ef64c441b7823f1cfe005c289871d056629446278e1b1ba232fc0008129004a0b0c0a240b582ee07c43f280b50086115401d8f1f0b82102c3d084a70956134c2328723032e26a40de83c6832f1f1c33b81970ed9) (ReplayFast.packedGroup 6 0x19441a180cd05ee1b1c65b85d102ca0d943f287a30f2e421c159855d002604dc5d7837d898610b21b2c7d9071d0d8e37b8d6e8687178c17b91a1066733240664289857e178c3f387e91a5a1e8c1448333207a32da144c2f702de183430586090c1e178c06686c7196e059481c83cf051247e432a820515e612fc07184c5032e128c219428982ca40e41e782b3051238ea184c1a515910afe066860b0c1e0bdc2f182bf1c5a3322164c2c917910afe305860f0bc60afa165c1770fd10b1e53a81d114950afe06682f7055e1b1a15ecb2f13b9042605c810881db0fac076427584ea0b5c15e8d5c84eb326415f8c8884ab2c745644251814239a2123c27f05061f52118c3e9175d08be73d88aa808b1eac02287ac841f1a6c2f28cc4835f2a6c26c8a9c835b4bcc18d41438f261e02080c3370f9d030e153827502ca4982052c20f1939011e02380a516f20b645c340a585860b045b94091847201c633c866d0419011e5e58b8f058e2df201dc17712e100b61be8a86804b0094285872911050096394803b056e0bdc01282f905da05dc0dd8047005a2e845d68ba5173a4bd455e847d16c6090c5cc8365169a2c441c1833d04622192023cba10076009417c85a30b260bdc3d88245173206b4287831b0c3e1e0c0dd82ed056e2f045d68ba5173a1b741f9860306ca0e0c43388651086230c11882470cd20c1c5ca8ba9261a2ef2016c02d008e2e62016c03b004a0bb40168307038a0be417b82b70e522f045d28b9d17721b741b2824f035e2d8c3f8808f107208bc332869c805b011c5cc802d049e2ee2023c245177100b65d0803b004a0be417681bb005a089432982f7056e10bc5e08bad174a2e745b186dd00520d94052850d24360e941b18bbd16de011c5ad8101012220dc42187fb035e4ee41a18070814b00ec17b8ba5004a0bb45ce836505f22f040dd81770a1615342a0876713b22d22016c2f7174a2e741b28b9514e5009601d80a505de0bdc15b802517422dd45d68ba5173a00b40dd824504a22e62012c03b014a0bbc15b8729085e05dc0dd82551732030c5d08b75175a2e745dc8b63004a11f47098a1d153621fc1aa88110285095601d82f7014a06ec5d282ef056e2e845ba8bad04aa2e72128c36504a109561b2802d04a305dc5438a1706aa0cf40a18231101907360bb8a8681871ca406140a5807610bc12a80a5056e142c54f8a8f06f606ec5108bc116ea2eb493c8308814b0bdc5d2403b8076073401a854b0a824abc22c825104820a1c2d285a10a2201dc08c80a500390a1e0bb82a084a305dc0e682511a4e020415042518e460b2a0e6c1770e4600ec217825104822e640e682510482093406685410a96117c307803b085e143c28587250c96195c27e81cb00120a1c153810d0ec90a1e288850f05663aa4781828701f109462a0854b08be183c287850b0b26094439185fd0e62135a128d2990e4a1d6432582508e631cc45c182cf17b51cc616882dd16f517f62858be516be269a165c50b16ea2e9412a8bc105ba29a20e6c24d02ee03342878511071e0acc3c181cd0e620b2c33385fc8ecb2da45ec8e7d17ad0b2e5b08b6d05962d9a398cb8117d60b2c5e741cd97d22dfc1658bcc80773d4c0bb81cd0076152c2a0876508be4ae430786570496142c28787250e611d962a58541255e116408d82a08e63168c2c987b10a162dd45d28bb925ea09545e082dd16691ca60bb85a50b4616842a78593054232dc27c8f0b0316036c3984723807e4aaa278c4e909e225d2181c3031056035a105c20b12711c4e18288ad01ad1ade098801c89c71adc4bb84e315851b06288812f1d391ade4bb897a8107014c04144d78cea298206bc67501ad11fe26b847e8d5326cc4468c028d4b1f6435f467791a2236c44888b92092160479f4675a6262662324c46d062918967858baf07e9181603d83ae8bab175456845db955e2b247ef8ad28bab2b242958ad287db0a6c1f644e58ad213921dcc5e10771006e00b801a8afb0adc65c41c7838e094a11cc23904190cd61a683348acf1934996450789ba1ca226ac1772429056e01791fc82a716fc0a9412b82b604aa263c6e30629120e2e68482887b0bdc21e44af89ba2d12256c5ef0acd122e3bb850688c7059423143f787fa0fda22ac9e513b211545864469817e04221adc99f06b62a8a22ac87b13c510366438d3f1a8d04166198c5f020a359a1abc0510391043e1ab8355135504260de825c816302c4605810917e102c6058810e87db32e41f682ab19bd102e13a89d2853f17942534231895a210414f81af000a176c11740918cd202441184335866a2a02162c62705890fde26a8e1c87e30d3419dc33b14e90f261a6834b13550f1e3f7857084eb0adc491827485ab392c18a42bb878e0b5415d8bd2878f2e4c15f8b8885932f741648b8c86730ce46b58d59057a325219cc33906ea0af464b86c919250dd66b486c91ad90ce66ad86c91aad0cce17b91a0862705947064089885e0222186c32d0fad0b7e2e885d48553365c2188da080c30044030853c821304145f740b1821202c2087c10f18cd09a61348e2a851b05bc76e424d849a001a145c4e716a10a1666a820919950966843826e849b093406687a10f4a0962132c0291d4107ce24c848a83db0bdc09b82ac832f065c6408d0105ae33b20cbc1971976))) (q (q (ReplayFast.packedGroup 6 0x144c00d80cd040606942ed8a550c8606661cc8de280bb001c3d1850b05ee05bc0668203154201742978f210aea2a6479c8199112622d44fe82a11e963cfc6f28581081e0e2498b8a9d2092292a02ec00715421e8c3d0801b04e229d402e819913f9017606682030a260bdc81e81311d76445c179924f00ba147c54c864319de37b460a8c4500da100a138c0cd04060bdc18387be84df006c17b80cd0406096478d81ed04cb0a646828dbb1b723a043648dbc84b3144c0f68255800e1e0c06683970e5e069485a8e710bb507b60d28a7e833706945684085810a066c767801b03ab09c406641af849a095a0cdc0850036033458582f7000e09348d086e70f5216fc0a74197858e2862042c01b019a48440bb8cb7032e182c17b8e850f4e1b8c3929087056604d42e880850cc215d48609354810b09340cb860b05ee3a143d386e3055e3e6c2e88725210e0acc09a8017078e095c3cd82eb001a004c0cd85290aea07540d7808483ab0bdc37182b3026a0abc7cd821b063e06320cdc4911fea2ff422783250435065e00d8821019903e61d2882881870e745cb802190be0db200dc0f900361b8c416401b82ee0e3c14380f9018607b417b82b10042006c0bb8289055a0abc70680130bd21b943f393070cb64e2432c8081214232dc1e883da82bf02640ea40c3850e030c0af405d80ba34ba0afc02102ee0a243f38e951e4e32da061c7970f4203e4010801b02ee0a2417b80f102be32dc061819b032d07561288256835f174400b8137078e4a7412b41978ba205dc3cb87a30f4203e4010801b05120bdc3f39039079e189c35386050cb2065c1c9419b8ba21f9c6968f972071065e24385ed05560f0412b812123a24ada0afc1311d7646840d9924f04ae17b48e8823e823f04bc89840f9819a001c3cf801b1991024e19b87d680bb15d40a740218ebe1d6400d817701260084003813505ee0b9c061402182ee0e3c04980210eae1d7c3ac801b02ee1e843d18797196e174407886570c9a0a8402e80f90b5a19f4070818a81f30bdc0f68edb02fa3f1411f405d854217440788257017202642e8855d075e01740c58baf0c4a04940f683c522c2086a02ec18700ba0df2049c75900360cca010c75f0eb20bdc00387a30042024c0968d2e819f0ab4664409380361d6401080070eae1d7c14480cd05ee024c15d80ce81271d6401080070f461d7c17b809281e3033417b8258819f0b9c0a7800d0a22459c64f872080430a240bb801b0eb21d7c3ab80070f461e5c3ec8021019a0bdc29586c7210e030c0a385d1218219747e3844f088a065c2718693023e0ba456480f1028232ac1a581ae8187033436382f703a9008606682f70c4e3a5c01086c7210e030c07c81d5019d03e606686c705ee1a9c2e88cb681870bdc06686c7210e3b6c65b86bd06263f1a010c62705ee00840978d2e80430bdc0108093826234ba010c0cd04de418415d82d4803f057c697401b85ee0084956800d0036007c63e82b2803f1d6417b802110524ab401f88330eae1d7c14380ff003e002400d824b04824abc0bb80cd0c76049c08e8cb70ba24d6407180f901260a9c0618165210e0c8c22292088127066c6458d6f012630ca0cdcbf3081a269a049c08f0152200c73d8d650a2a099475b8ac9115648d2010c01b049609341208177037a00840cd809304aa1d643af87570fca1e8c3cb8cb705ee421c2e8816504ea1572164c501267a140a13acfc505ee4abc88b8e7f04ea4ca416482ab212e013427d8473078909d609382a084ab05dc01087e684070f245518353133d066e32b87e6812700840bb87e705ee006c15881ed004206f410a824b04824abc0bb875f0eae19343f287a30f2e0abc70682ad0bda004c00b80cf012610b429e8cb6812717342d6855d098612ec1488ffb0125033e35e85cd272a16b2010c17706ca0082049c1210162066a010c0210f921f1417b816f0b9e06f410a801b0496093495781770fd2024c3cf87a3004a080c0678331089e07b42538b4f196d033e2a485591c1a0efc22d9117019e220a101c28905ee0084313801b0b9e05dc04980250f8a4e240eac313196d008617b816f0b9e006c0bb8289000e421c3ec80211c9a075412a93890bd2080a12ac3211c19080e0bb801b05ee085410182ae83ab006c17b816f02ee008414492af04960854003879f0f461f6472681d504072bbc65b41d585ee05bc84380070b9e093406681ed26fe0abc70682ad0b5a17a42f680170cb2113c76884a711be32dc23a8e4101c60954086895b195a25f2010c7d7241e4c6200dc177071e0bdc13a803f255a0854126824102ee1e7c3d1879700421d7c3ab90610fb2195c1dd801b03aa1744955929b0406053a00dc01b05e5075606683d503aa362a010c2f704ea00fc956821503ee04ec1258241255e06c40bb863b05e604b41978020866b43bc65b402186760bdc46f80cd004206942dc8d4e80df11ec5684021819a0cd46a785b9034e30cc6028d0b1a6a023c010804b00dd0cee066833506ee2a8c5508a8714ea15ac39782990ea2213c1704335866a0cec551432f9a5a0cba1d2c6571cfd0d0e01485ff08fa2332164c65707764a4456684fa857f05dc3f34275800e1e7c15f8c8b04ea033215fc0cd04ea35bc58280cc85770aec164428982ee0afc305860f0bc6177c144875f0eae) (ReplayFast.packedGroup 6 0x1e2c0a380cd02ee054c1018271074e075487f86a10482089400d80cd06ee4bec4848f5506da0a5c410427182ee054c112802115462a1c5258aa7154205942b587010c76484c12ac24d003605520eac2550f72090400d81d484ab001c17b814f0b7e142c0d981470ba20904126801b01a60f1c12a426984820bdc3b5825482ab05546d440c7804e09a2050c0a1018d09be00d82f72126054a12ac01b019a0bdc17241758ed648420aacdad0d9236ba0a9c2f702a60954003415385ee054c0a7801b1935054e65b801b019a0ea440e81531352269c137815520fa26846b882d705a6245c66e804d1bc9055617b8377196e1e2c40e80cd0176266c0aa9361132d0556066837701c2479c14c92cf1dee05d4485818b10aa05541d1426f819a264c1a48259803635c20a9c1530199095600d8552805b00b45524249991a32641688c8a83d317a42f1838d0bd506c66bb92d71af9067e6ff82dd195d066e13e831082bf11b405640d38b324d3a068c0d10006034a0aec1fd1a2903c638487190629033e25b8d7680ff023c3338342809f1f148f2401b8036001a00fca910732295200dc147003e09040bb87970f461e7c00d80cd05ee01fc027815d01e2033a010cbff019a0ddc5438a75154e0a640108ef6809f006c0bb801f0482013c03f83d304f20576661815c80ff007c120879f019a01fc0af8eb31991057e00f82410036330c00f824102ee006c0aec21d053904be60a8bb717f503c62e8851102f638ec2d6827b0cf9031e76d823e80ff05940c685a9003e396487785d104821e5c3d1879f05ee0334033823f049245f417386c680cf05dc97f82a0809f007c3cb804f019a174400f82410f3e0bdc03383d121de033a033c01f04821e8c3d087970f3e03c40af80cd05ee08fc33e82491991013e0b2804e80bb059481c92ff2425013e1e790391a3a064200fc07f003e05dc17b82a1196e02cc05c80bd075e267c1f5839500ba2a8454387bd154e2a6c2b6877325fe16cc5259113153a30a4962804e80bb05dc4cf879f019a1f641e78aa314ea1cbc5508a8700ba019c54f407f82ee0a8400f812f018e05dc0668377016602e405e83bf196e1e2c6f283af25fe0e5403f8a9113523a2497d834b1f6501fe0d2899d132e4e8497d92e3121e269445c8c2900fe44aa097c0c702ee0a1c05c8cb7079e0eba063c1770542067c0bb80b3017204bc3ec80c704aa479c066837707d60ebc1e980e1031605d43c581a5259e266a097c1770fce05dc65b80b902ee1e843cf9317275205745488ad1135209bc097415d88f607b40bb93a9019a43fc0d2899b02ba0a9a0a0c0b9075d007e3d08257003e07a40cd81b115aa05dc548819f140e1e843cf801b019a0bdc4d4933b14fe0a840268ab9057e1dfc0a78883028106c60cd81e9003e1e8412b817703621f9a12ac1a5132107b62b6856b135506c60bb879f00360a840d881ed0efe479c3c58387033e06944c889a7009a16c417485d311624bfc7829031132d07b617b905523ce0c2c0668377053206941708847135d066e3d08257003e07a40f681a50fb2066c15341ed8fb206c4066837715222b441a681ed0b7229fc1708397109221c41f241ed8fb22b443cf80cd05ee07b428986f7029e32620f6c9a9033e281c1e781650fb22b443d1879f05ee2b2489188bb03d907a600f87a104ae05dc3cf82f7150e267c0f487d9154601740a78275193107a60bb87e702ee0bdc3de814715421e7c00d877f153e23d42bc8ce11532401c54d804d0d2105066128c9508fa323a00fc7a104ae05dc3d1879f019a04ec00f83a92146490c3cf8177150e2a8c4cf805d054201340f4401f8f42006c06682f7033e007c28985b702820e1c2d88991133a066c3ec89af0ee60e740d3895b009a0ba44a6887d1162266c78290310f7609ac35083cb1b09066e3cf80cd07920d8c4d5401f827605dc3d1819b134e14ac00f419b82761e0c0cd8747034a17520cdc79f0f4604ec0cd819f02ee1e5c3f38309248607b45688a09034e0f3c132897c83db479c0bb87e7033e1e7c0d28a07034209644bd419b82ee1e8c3cf82890fb20a9c13882f702ee02ec3cf81ed04aa066a153c7d902ee1e8c00f89a68513479c3c5828905170c2c53f4289819a4cec1508cb7134e01349214275819a442c551426b9a96294a132c00f241e01320e0c4e90515054e0a0830880e3070413581bb05ee1cdc048826500e2054c38893430e3e1aca038c2f700e245a496e918119420bec25c92b284cb06ec17b826b00e202f4129852d0022002c00b826515de08741f388f918ea1df48a485891cd509ae0dd83d121de10f4119827d07ea086a132cfeb079e059419541c18382347471c81bb05ee086c08a825283834d0c1e7903d1f8a05941d7800721de18140c880e317360acc0e0807107b10666321856f243d04be0668a7f0aca2b2200fc7e90f2e1e7c3f393071f96142c00d80cd05ee080c4cf819f132226740cc8f211c7a445488b81b3003e0104097827504ca266a0ccc01b133e1f9c4d480cd040626ac0d3895b133a067c4c885490aea09ac144819921b2265a144c9a9134213b41358377019a0d340d3895b033e264400d83d1079e265c4cd89611be2328c4d284f50b66379213ac5ad0e8640e43f7853d09823862138c1a5152109663f480cd040609641e792ff0f06)) (q (ReplayFast.packedGroup 6 0x138c9d484bb09df05dc3c1837b21fe0982271c0e31231131e0108241098b185434e44bb85ce1f2412a445b82ee090401081bf001e1a72172c1d105ca05dc3c18cce85cb0dec54941d188b62b4456981d112f606844d441d195224d0c53f900914aa3e5456490590fb21ddc14982e50e2201c419d814103de17040e88ab906ca0ff469842e5959219d40a785b706f20b9222dc1a5135626b40bb81a5054205dc82c86a120124d0c9d48f95052626744d385b11e7e30ac45e814110f201c433a80bb23b90e3e35684db21e230ac468858111224122198c68b01a50a4e557876d0975099e0dd822284770dec7b78b3883eb05dc667404f8b4a013a0e0c64709de49620a0c29302ee286208bc1771046095408b814101c2070424e84fb175e49943f287e722ce485c1c7899e8383045c0a080e1024905060bb8140822f05dc08b8141996609cc1424117817a05dc0fa84c304aa045c25a81c10509045e11d811707b619b474c814083eb208c25d80a70d02116c133849d196612d427d811706624994261823b07b60e2435a87c9075e0644004816503e90cc60bb845b0fca1f9c8b38a9f0d520ff4198816b133d130e0bb8a4a898305dc55244bb82ee2a62146c17705d217448ce8197051910ae1c5876283d710ac0f58638876705dc46242d182ee02ba0cfc19f05a20eca25cc681006112de5fe93ad024d12d60bb8a9a894705dc9c384d68923053c05244878ec61da439c838a83d318bc35e4007800e07a223ec007241906c600381b084cf001c133447b800e341a067c007019d092600382488213001c0844475800e2cda023c007008d02460038090808b001c022420f800e083a181c007060511a6003846888e7001c35243ed800e0fb2108c0070421117e003869a88b7001c60e4445800e163a21ec0070d1110ce00385ea836f001c0db42e3800e0b8a079c00701e510b60038860881f001c2be440d800e165a203c0070a590a9600382a48807001c47943ff800e1be21fac0070de50fce00386e887d3001c4df426d800e09b21efc00709690f6e0038d3687b3001c35f43cb800e3eba1e4c0070d310f1e0038406878b001c8c743a7800e2c3a1d2c0071cd9071e00381c684b7001c12d4393800e42521c7c00713790e26003930e86fb001c3474377800e383a1b7c0070a49029600380a486cb001c8d84363800e0f7a1adc00715cd0d4e003913c8473001c11c434d800e42621a1c00716d50cee00387ac8667001c7004331800e305a197c0071ae90c9e0038be0864b001c3d84321800e1eaa18fc0070f5d0c4e0038be28623001c7084309800e35f217dc0071c350bde0038e0285e7001c6ed42eb800e2e3a174c00717490b9e0038d7285cb001c65a42e1800e36ca16ac00719610b4e0038bde859f001c6a842bb800e306a158c0071af10aae0038dd8854f001c6bf429d800e3772146c0071a190a260038ccc850b001c6bb4281800e375a13ac007186909c60038d6084df001c6304269800e312212ec0071c2d09660038dde84ab001c6c04253800e0e341938f76849b2a8c3218a98849711ac93e420d800e094c24e820c8483001c129422f800e22b20fcc0bd050d043e087835a83ab001c0ea8ced059e33e20eac00705b2450a0d9cc19153d06be2f28144832b001c0fc417582ee1f8a0b6c42f0a01054e04e81870ae10516003820c825f10bc1b740fb8c16131a069c0071af50336003819481872ebc0a340af9ba62ccc016407f800e3b0a026c0070e2500c6003825c8043001c0b6401b850a04ba003c177000e09bc05740078186092c0a3824d02ee0a1c018801b019a0bdc03f828d0796054c026800704061e0c62380211d06034c225812680ff05dc00d82f7028a030c125807f028e05dc143801b019a0bdc0a9873702de1f3c00780070f06154c851888320aa008462340c380fe04ec0a381770036033417b80c302a60a340ba882080ff051c0bb801b05ee030c0a9828d000e02ec03f40d382aa1b0c0719276818705dc057c0cd0406096203fcf95265d00c60bb82a102ee01fc057803105ee04540a58baf196d02be00d8d71018602bc00d8cdc8187006c06682d3193502be125807f815e006c6214021849a008400d8dfb1a9201fc6f740af815e029c01081ae815f093400d8dad01f6023c17b80c3105200d486680a7049a006c06686671b6241ac6cb80290686034c05740fb8042006c69d40d390061bec11740c38042006c69d82130036346417b92af1b52188404781f7049a36b40aa85f510021b3c6368da1023212fc27f850108ee10bc22683ff1b2d021668e81910502484a010c0070482093400d80210eee030c82b808502a9030e061814700360bdc010828d04d2090406686c503662082061c007028e006c17b8021051a09a412080cd01f6053c410402184aa05dc0a98147044a03341bb802115222b4456a8aa101860a8497f85b88043051c12a81d502ee001c120824d044a006c066827100421fbc0698f9b104109c60d2825502ee054c0a38225019a0ddc4d5899d133e26bc061829905424bfc4cd425582ee054c0a380cd040609c413a82550c760a240f681a5135626744cb8701135d0a2652a8a9115a226a47b38ad484eb03340bb815304060754120801b0d4209d45488ad113522b543b9857323de254213ac147019a05dc0a9820304e2) (q (ReplayFast.packedGroup 6 0x15bc321814912e209cc3fa82e5018203a433e819702f605f436284cd09a23fbc62b841b0b0a10e41fd8690832f1ddc0c787c923ea3fba074c1770182007c09f84c303a21f645518293029225c43fa82e504e6017432187770b9e03a40cb868105ea47d42818fef099e16542d085450ab210a4213832522221a546a68d3304c631da0cbc177003e07443ec8aa305260524139805d14ea1cbc2b78643032d03a60bb80c1003e04fc26181d10fb22a8c149814912e21fd4172827300ba29d4397856f0c8605ec0be80e90d02065e453818d868e267a074c5a90b320a4c2b7864307961bac3a588ed11ae1b5c35084cd1fde315c0d780ad003903060bb877703a21f6400f8aa30526190c09f805d275206340a484c312e21fd41728273032e23b446b86d70d421b6434080c1256e0e145da80631b0a061c16440c181d2051401081bd0182160c2e0851102f63d920cbc177052629d432181988293007c09f84c303a21f6402e819705ca05dc1498aa314ea1ab40a4419782ee07443ec801f1546017453a82930c86065c0ccc509133d065e0bb801f0d2e12d414988ef11723d2c550418d82ee007c09f805d275207443ec8aa314ea0a4c2b786430282065c7d288e510a223ac4cf413f82ee07443ec801f1546017453a872f05264994172813f0282221c4cf413f82ee007c149926505ca07443ec8aa300ba29d409f86a102933cb44cf413f82ee007c1e881d10fb22a8c02e8a750e5e0a4c2b786430eee1f5c39e813f0cc623b47a1874b07e21bac26b81bb120504fe0bb9265027e007c4b8829305ca07443ec8aa30d1a267a09fc1770526007c93282e5083a0ef41e881d10fb22a8c02e8a750e5e1ddc4cf90ef068e46dc0ac8f2d033223b48f886a107f6198c54f87d719fe312c2df85470ab61d040ee80650a524ba4238803f044501760bb81d10fb2007c551829302ca3c9c350805d24ca0ef409f91f9143104fe0bb926505ca4bfc4b89223110a3e1a02ec17703a21f6479386a1003e2a8c14987770986267c09f82e50fea25c402e84af028101761e7805d075e02e40de8240827f05dc00f83cf02ca0ecc8568970809f12fc0c8401f82ee07443ec813f0526042400f8ac9029207bc53f8f2702ca15ec2e78191009e06320f7c72f068226a40d0815912f647c4561869708262ae20a4c109052604fc321801f159215bc0e883cf07a21f2453f8a550e5e4e3c47688d711a62b0c4d4895d0826449455c413f803e04240e887d90eee0d8c1e783d10f920a4c0a488b5114a04fa0a4c4ed034e3d2c4a68979156e294c89284b9158104fe14984ed0c8615bc9c78a7d129a22d47d681ef14fa16c41498f5d0d0204fc0a441ef82ee135c8f191e8829329f42d884ed0c8615bc0a089d924de0dcc3758539086648c421c413f837608e42f383852565007e0bb8293039a04240f78149003e04fc27685bf0a1607443ec87770b9e0b4c1cc830b1f6a1b6435086811e4e1f5c19288450a8e156c38c91e31bee0aaa185c4ed11aa06941f087530a92064440e80e1132d0b4e149810903de052400f813f03a21f643bb8333070a03cc19b8fe10cb104fe1ca83cf06160d0472f813e803f05240f78293021215bc0e682d3003e0d341e7831d14fd0d360e68293021207bc0a482d3003e0b9a169c3d124ca0a1c56192ff1352171c20e8a7f072e0b4c4a7414983de04243bb81cd05260de433a871d108a10cc340834d1572139c4d483590eee2114340871d0ade207436c88a711b614e43978889087229fc1fd83cf1da205241d7434d82ee37942d98f5c83df0424321829283a305dc3bb81cd05263b740e88f950b7e20c41a684d7085a07bc084837904ba138c20141ef82ee29d455182990c86373a0e8c1770f0613ec0e88aa303de0d9423984b486cb05dc139829308ee0d9428183f71c3913ee3bb8edd052613ec3218747069a0a4c2b783d906ca387c918938f11de22e427e8ab9257a3cfa27ec3fd1e962b2227dc747069a1ddc149864308be0a4c1b284b51c3e0fde1fe8a9e869b1ddc1a691d683df05dc3bb8edd0f060744551873720ae4024350847307ee1ac435a8371078e12b414b81ef00e2135c851916483df05dc3bb8edd03de065c68c43f782ee0b941498365096a13ec62c83f716a5138e14c8f688973190c33b88d2839b479c0e642e582ee2a720b1c177133d04e60e18030801f05dc2da8f3f116e235c27686a10ad206ac36a84b50d0202f4007803082130b9427183bd103a07440c0829309fa097c1e880e121de04245488ac3135204e435084af028246647e28071094504e662d9366821316d408480e107a24d9c2d5819302c605bc48e90ef09fe050409c83c116ee070c25c41098ad2456445b88d70b6a1a8461586d502821a04084931689ff3f141e88737052a49549b3857f02de1df40df8715120513f639f84e3077a20740e88783052613f42b49159116e235c27f850106f62ccc546838f0d5a3164837814115161a042d74501861206946f344ff82ee0b9427183bd03a20a4c27e856922b222dc46b85b5103a1e0c3508c2b0daa05043408071012202bc142800f09f513f60bb81d10f06098400f84e315861ab425d830889c7207407182e50e6e2fe40e884e3123a13bc0bb93a905ce1cfc1ed867d09a215142ac854b0f1e11f2271c17705ca1cdc5fc81d1103a) (ReplayFast.packedGroup 6 0xd5c122824f1d06220c01b861b229e45c4040807719f6071c921834f024603540a343579d06220c30d803706ae0a1c040807703964ddc1e043579d06220c01b861b22e20084143808103964ddc1ab8122870b1e543d94381807613ac2788ab886db0db456943738b8e4e1429f436da6de13021b2c1bb05a10d361e8814684470f449b3420b827a368200dc2230282006c1058cd518190d1e0d282e48187030c1e0434187960cd63818146815f087405743338c8601ba17ac2f501a50c760c9825486271ddc19242f585ea0c22167c0310c220b3a188c031234a090208ed3670325041e08e8106861736fc13d8107820e00ea182c3f9098a0f0c15041fd8c4207f48794301850a1b2c18442f787d6051a17ac6c905610ba65d785ca85a70b9427080e883730b6c0dc42cf8062460c120407980f20a4a164c4210525077624581dc8077207401d417782ee4ea2114c1770451043e0bb810e858f05dc19a402d82ee00b215ec177058d0a960bb82bc840705dc101424782ee091a150c17708a90a360bb840a84c305dc13040bb82ee02ea11ec17704790a2e0bb92ba84e705dc924426582ee237a131c17717fd09360bb8f26847305dc1d4422582ee3a0210fc1771bc907ee0bb839283eb05dc69641ef82ee4c1a0eec177240507460bb8590838b05dc1c041c182ee39320dac17714e9064e0bb87e482e705dc1eb413f82ee0f4a095c17707a9023e11081ff028101ce0fd821f028100962bc8dc28047142c0128e7e801f05dc4588f050046003c039402382ee22c4782802300e7064c0cc402382ee267c1a3872f0ad622d445287510c7638c42fb88b3054206d431e81410102008c1728c290a923f52011c177054205043bb86eb1c8e22044cf834702b21cbc462856b0b8a13840e08a9f0a0a2bdc376880b083e008c530851500e619046f2407389c2120423f80a7027d008e0bb842f1026391c4408159126224cc0b98519208e008c27c8073096a1fdc3fc8a8708ce1774342812b0eea1a8c3358485011e1faa0e0c5bf0aea149c1928e3d096a1a0492041a382ee27f20ccc177154d065e0bb8ffa83273bdc543418d88ba0a4a0b8c5950b4e0c7a0a4c371067504fe34086d2822f26cc2b182d71b0d042626d916c80df05dc0378aa281bb11ac060d063052502be661814081434dbc29a806982ee0a2c53a40658e7e130a00fc177246601a2007c177003e0734007806506f64dbc1304065803e003c084874703e901769108fb6801f05dc0e68293003e130400784c324ca0ef4050805d015e2a840bb873724ca0b9420e87710ad216d444b9159126624c425a88b3116a22747d692710f1a1a0434386830dd60c0454f8b010de2135c060843b00ca040c50c81bb211200c414d8584818305dc26b863f0c8e177450c881b037648f414440af82ee1cdc93282e507a213043b88261015e15a42da9159116222cc4488e47113a030406e863b0c8e28640dd821d0446077408b8e0705361d9c2a48470822f1bac2088789018a1b247f840dd82ee15a48ac88b51f5a4994172841d07a210ec0328103143206ec111875901b9040e0bb806d133d037620e856922b222d47d6843907f622dc46b88b111221cdc48183050efa04ec3eb86a10da2417c3c284b5211a06ca060cee90fa2037454f877d0e2a07141368726814305dc02e8a75001e130c1e8801f09820a4c3f48aa30e5e07d413080af0b6a3bbc06e86eb0bc601c60e2890280bb059400793810985003e007825f0b9e0a4c02e81410c8e0ac417482550cc21d7c3ab828d02ca3a4c577405d80e20284340801f09821a2c25a8469001e01740e681f50e6e03040b283cf1d0e0caa060c17709ae097c53a93a9053212ec167919708f902860bb800f01a60174050897104e609bc1428cb3020609d2050c17704be003c0e680d309ae017400f84c1014229d49d4829901820894753836d054a21743758b408183097c1ed83e9071219b422d86332312045a050c17702de05941e7903d03262bcc0509145017a09941204071850e003c00f84c100e204fc069407182ee097c02e801f001e07d4038891d2752173c0608149224a0ef417286ad05ee0c4c18887c309323a941ed4149a30245140dd89030eb24aca060c0710e6e05c417d866f0d5a44941724069831a29d2007c177003e073405784c10526017413080c1037613b42b49159116e235c459889d0b6a097c3b8806912e2003c48e813f0db21e2431d86eb0b1904fe340868b0da602f425a406982ee0a4c00f84c100ba098406084ed0ad2456445b88d7116222442da80af01fe137c172813f029215142ab80690f0a3d740b38aa282933d7c267413f82ee13b435086b10d6a3ed436b8aa30c761cdc1c587670ec6152491c406982ee0a4c276801f098215a48ac88b11122137c17281bb116a3eb44598e470b6a15142ac8557083601a421d863b049a30043b387170e0e2a7c0d9872702760e440dd891d0b3e062a034c17700d2267a060c17709da15a48ac88b711ae22d47d685b502822ddc878838f0d161a8417284b5224a414c4b8841b0381017602e80c101d305dc55040c182ee038c4b881a3133d01760bb80c5003e130414983bd05ca141c44888b122b62a8200fc177003e07443ec8aa30526190c02e8a750182198c4768198818305dc00f813f09860a4c0e887d91546))))) (q (q (q (ReplayFast.packedGroup 6 0x3406b81bf057601ac02f82bf004a10f420780bd039603fc43742bb81fa0afa0dfc1bf043b0ecc11341bf8b8217940db8f21000e0acc006806b051a07e421e408780e60874043406b81ae0034009806b0c1e0fb2035c0d707be06fc30d8141087a02f4043806b0c8e0aec61082dd17ed0f7e2f283f30c390c0618080d2827302e409c43db81c2048a03cc3eb1c760cac03c811487af18b485743d5817a048a1e9c5950b4e0c921e1c2330d550f06113836a877b179416543b7892a10521dac627215d0ebe1b283108753051425082408227044c01d4393812e0d721c8c05301110c4e0188609215d09960f0831284b309640418264871b0e44264404f82ca0f3c0279300871711ac16f4381817a0a7a1bac0e115e10cee070833b07a2227a1b7c2c9042a133a1b5c0bd00750d5e05e828e869f038c174434181aa0ba219dc3d101c20642194c2c904b10c4e0868258860b03f404c88f485ef0314083411587d6007408a86da85db03f4164826485bf0b2426540ff81fe1bba043c0ff010d05b607f88dc824f03fc0b640f781fe03da01dc1270075048e091803a824b049401d4227844e00ea10ac215007501f603e803a8103020401d407780ee00ea05ec0bd007509fe27a803a8233046401d411b823600ea03dc07b00750396072803a81c3038401d407580ea00ea06dc0db0075037e06f803a81c7038c01d40d581aa00ea059c0b3007502e605c803a81b3036401d423b873208ea0a9c27f02a502d61e880b485ab1cec23142a18b8211ea0a1c6e102850a4e2f2836e805b33a40164231801a08c2147c5e51b99021e2178086851b10bc20b4287885e1982132c4610525096622c829284a313cc149424f88960a4a11ac44d052508a62028292844f13e4149421589ee0a4a03ec07d0525082e22082928103020414941f58c9e0a4a0f0c64b0525076e223829283af194414941c788a60a4a0b0c451052501de03b8292826715d41494115884a0a4a086c423052503f62bc8292816b173c05a40f183a2244a067c427251102c63578140813f0b2c96540998cae0a4a04ac25f028246741508faa811f17042f2831280bf0e3418d832480b3033c069404591063a0c2ba80430c36453c011805f0882011467d87090e1e1c74327831b062a0ed420681ef00b2090c047855d012a16a433f87c5057d02560218e8300be011467d82150c9e220c384831b0c360c5438e870f076a103402c8243229e4eb4220808f0aea008c0f7855d1c962b3404a828f013207d4157409984860ca4132813d0652348c6a08db706d6378204ac8831d0615d4220802303de07042ae408f8c360ed401181ef0132010c17b4059910601143878e8300be33ec30d864f081a07bc38e83b50e120c5418d93ad0086453c0118083004202c412882350ae2023c02c81330039023e44180450e1e3a0c02f8cfb0c36193c20681ef0e3a010c8a783b50046020c22085750aba0afc3a1826511063a0c2ba84b70219011602f80430c36453c7418883008a20a481b864f081a0e3419285f3044e010c41490371d06186c441864f081a07bc8a7857500460c1422740459106010c30d914f2486017c9d68e830aea008c04182ed008a0c9412780b1011e111432584ac811f06ec0e8925100b2027c1a74045808a3a0c02f861b0eee0e3432582be808b06ec4418e830aea017c9d680430c36453c02283df277e418c105405f91063a0c2ba80430c36453c04181c700be1034047833b0b3a02540dd806f1f3a050204ac8831d0615d4011882904420c1431b408f9d06186c441805f081a010c8a78575038e020c67d871d0442078c1328d7080bf186c4418043229e3a0c2ba81c70046020c0478cfb0e3a1e743c9822100be3b04078809517ce15d4230855101324df40eb8efd04ca076c0318e4b02f647ec07e9100812b008433c806280bf020c0478cfb04421e4c3ce88830e3a186c021914f1d0615d40e38023087e08a402f825904ca078404a81ef0ab902562aa83bf02c2026408a405f8f3a18cc07881ef0cf2392c5b28021012a04cc02f801c84b31e740ea42298f3a1c742ba81c7057e1f143a1826503ab0dd46b5410d807647ec086408f8c36220c021914f1d0615d40e3808303aa08a4192838d0c6a023a114c5f3044f0cdc15f41d58106010c4418e830c36453c92181d50f2a15d40e381ef044e15d476084ad05da445a058c0b10243048401d42279106010c30d914f24863a0c2ba81c7087e2d94096822700b2027c00e4227849e020c08341d58aea071c1928777057d071e38784450ecd045601081c9020d027e1db809f067607bc97340c383aa030c64082cd05a9030e0ea8ca68107071c01b8227010602cc08a82291fea01dc0614229806e0d02041c083038e00c2113c1c7010600dc1fa41c7883241d40e381d1088611345fe822707862d940b28146844f15d42f785f3070201bc74f8287010201dc0a082a1069e19144af813d1be1071e83a80370bde453c20c85f30106071c3ce8e4f0e1e03c411382650451089e2ba850b05be089c040828d0453096467b8caf05b2035a0e3c575222e041666480d681072ff401b861b0046220c74191710aea110c1ab85f3038e020c0828229070209941e18b6502ca089a1c0c70f0b850c169cc9242820b0e046b340838076093c0e881bb010645e41828104838f) (ReplayFast.packedGroup 6 0x1dc00e4085896a0d544d1406580b601140dd82cb0282043c6b8406383c20c5202dc1bb076602f4021814700b601942ad806301b6048c08383ab092a46a401081c1010a0552031c0430766156c0088547017a06ec0e8861b00460ba41a7801d01c205ec031849524a2023a031c021010a15c424985bd0076458c031406580b606ec0a383b3017a010c01180650a920254008c01106810256011804303760ecc05e805b00ca15240a3809501b6048c0838703092a11248d485ab0042211404282cb02a90256011804303760ecc05e805b00ca15240a0810f028e0744174801d01c205ec04a83bd1ae1025601092b70cf215c42f384930cbe018a032c14703a202dc05f80d501c200740788069012a0192056d1ab05de3fb202dc1bb028e0ecc05e81d10086186c0118025015a02dc05f80d507d6007402d87170e221cca05fc123020e0e44113405b80460744021861b004a06ec2ae8767014a18ac02d828c816f014c06d8106815b051c05e855b07f21cdc39d86010792008411e8197058e036c0e440a58ece082c2ae408f8c02179419b82cb03d20322044c051011101ae26a81a280bf35541b08d8280b30474165404780b2189c023405980120b4402c404780120b4418040098766001e00385e5017a002402380d700624abc1018be6808f001c1b54009800e0024023852b00be1c3403583b301020f02035c3b30bca0e04234828c80bf001c2f283d307660d5a023c1f9000e0a4c0a7400981ae001c23985c10bca0504004804700be0a4c14f83851fa644dc0a88829008207ec00e81af0262023c123405f8012035c00385c10bca017c21981b7033a073a02fc009017e4aac023814101ae11cc2e085e50e1e1e4c3ac91b5273a047c12381af1eca023a023c5e5019e0c82004c0d7000e1794295800908be0c843bd87b3039e1c348da8371016e02fc01283f9104203ec14681348013035c00384730b8217941e28009053e0a3c1c28fd3105211b423783d303f606bc1b8870d037e030c1bb82d306f20732004c0070bca00248da8829039e10ca004c0d7000e11cc2f281af045e1d640318e09015d001e2f2805f0286001c06b806b0282011c12191ab1a4e20a4107800908e61d6419c8e0903fd002603581410286001c06b8047048620a4107806f06a219142e085e5219a02b4235815f0016002469391ab0c32017c15f833701ee089c14381ca808f17940188007014a03ac07681ef0f26017c2e080bf091a011c91540ed80d6050406b806f06a2001c37584d30bca40bc47688d724461a840768251050e0552076c3d9039a035c139837904a903ae0528007019f1c3c0a7408f839a023c1ad8e091985023e13986c90692023a023c0d72556011a035c1e500de01ac06b80070286017c26985c10bca0874108845f07b207342d1859d0ef2208407f812f0ade190c66280bd016e02fc2b8812701d6148406740eb80de035c39280ed0c160de412e40cf82e21c6420680cf0d7203ac0aa812d030903fe10e805f00d6035c0f2882108be1de42d180070bca094407f82290e3214842068cc503ea043405f8155029618bc34f424781a6091c67182b919e1091e06982cd058236ea052c0d700be029210ec1e5000e01ac02f85c10bca00c4234848d03de1e4c06b80a5255648aa0f2c0070e1e01ac06b805f092101ae06b80070286017c2e085e50486186403581bd0766089c13f821d048e1c3c14684ab20d2083c2cd846d0eb61d641b882211cba079431b8339025a0072123c21d076609fc11380070286090c06b86eb09a601bc321856f0b821794101874d11ca23b44488663055e107421c83fb0956119417b9012843b0ecc11381bd000e18640a1824301ae017c2f292af0232087403782030c8607540e58df9044a0b1c0a5421d800e17042f2870f051a077625590690b520cd207bc107048e03da082ccf30ab9001e0a18007020a090c414843c820b017c082419d90523322047c3790555001e2f2832108661dec0478007076602f421e82bf006211a430d80250b9103b60748a9f033216c40ce8bbb0e5a31bc87e81a30276130c1ca8fed01d9050e1d98142839732a46dc82c30555050e2f280bd004104d608690c281ff117c2ce83d90bca08442e087252192182c72a815480bf017c10e40fb826a0efc8b5406b8b8217942d080230955017e02f8e8d00d6017c2e085e501fe168c3bd8777028606dc3b58e73026a035c0e582a1017a049c929848306e203ec30c806f0c86097465e82d91a05072e07f805f1ce604d43b5877b0eee050c03586e30c2e094c0c28745218618c42f2815481ff03fc24481cb25ce17440a341cb80be185c146804307e503fe843805f0b82179499e8127017a12ac834846d01fe00820dfc63320a2329207fc1470ed61fbc11f4087817a00c2035c05f0dc6134c2e0854101fe01ac3c980870e4a06fc09b8c83267a119406b820300de1bac15f86430e9a239444882af039607743b542af95860d1c4d241cb883a12cc6f386ad0e6a130a0dfce7300bd021e02f806b0f26150c2a086191d1a179424d803080d703fc2a185410dc6179410883b91ce6004c00b800d00d6182c1a98619054206bc05e823f02aa09f4043406b8bca1c9428e806a81ff17943ad870f0e1a39cc006828d00d707e4150405f8b821794003808f036e0c8415982af0026)) (q (ReplayFast.packedGroup 6 0xbcc81c80ba807f415c12a819f14a234841d38dfc80770db406b860f00de0b2c03182868027005400580bd198a09fc113803b06da021c307803f004231d402d80d7255a004c03782cb00c7453437a8ef50bb229447144013807e4ab4391801504fe089c32680650ebe1d5c0e2814b002604b4082405b802a021c307822703760a1c85785e7002a002c1d880bd0042452411f403b802a002c05e843d000e0be401840378b02162a00ac015006e02f406f80f1007607c493180d90012101a01dc037002a02f406f805b0012024a00ac037017a018c06f84a701e2005464280c2802b00dc078803b01be021400a8d8c807700ec01b80df011205ca049cec5190a02ba044c037017a037c04286c304b6038c1254085806e03c406f81f101c6498a01dc0bd094e17c401b806301be03c40498c85007608648578daf0c563fcc5284037817a051c0428123007600dc05080090621021605e808501be0ffc0914085817a036c2538615048a02941ea80bd010a051c01d8189006a173c03180990f920b2c04481b104321d7c3f94089875e0222052c0bd0dfa129c122814706d600d405092730a35028602880d521de007204cc0bd00b617c4300808500c6090400493710202024c1da81bb00c9024e00480c2810b179402d4063812600241d480a5017a016c2f8860101be03742e7833700c6168c33d832d0242021408681c702c215740a3863902ca08aa031c0dd0b9e02f402d8093093e00241d480a50be218042f280df02020b2c75280630141024e05280bd00b617c430085e526e203e404980990596040406e4093817a4dc4052805b0be2180406e8093017a016c06e85cf01f218042f880b701b6179405293710f9e0b2c07e8759211a051c01d807d03b61fcc067853d031209143c840dd814a037406f8a5101e236ba07cc0a5017a016c0d880dd0bca0db406f81cd06f6011c1698d9c814b02941c580c981c6051a052c0bd01be03240528081031a002456f83a8814b037c05e80c9028203e4004829f094e4094052806f05963e7207cc0df017a032401882410bca39741b68201032a13bc16940f78756051a078c193057e0d5c00385e50e220f4a076c627204903261028f190c4e0b1481280c9094d03ae1a6809281cb03840a340df817a0f6c0a340ad815a051a06dc5930b421292067c3a50099016e02d84a68193002412b40c3855236a205fcf8f0c4e432c857875900ea1adc99a40b787f218a432d40a581fa0992050cbb1176a1b345de40958852037c26540638a1e018a000c001118e200a047c295052208cc1df812a810b02040904061866e0c32029c37b0661011e26186ad05c9009633692c0801b0c2c120400b8016093c11a80090035002e004800b001a014c0a2400d8016002401e82408017002c0048025001a011c1188146808f08fc2f083f3082900960128037007a002c00483f30062041c0b681d901ca398a012c00b004a0024029801d07e6011c01884151fc6046c2f085e30c2e01cc11f81e7056a0c0a005c00b00a6002403080b3006101860298060804b0104029802500c300241f98046804b0024030930900490186020805300b7002401840538c260eda023c031028a00f41c940439c4a10ac19940258236006a011c031028a0bd408d8e5d00e50026011805b0012064c042402380a60184021861b004a016c414873702de173c0118767206e03e42de8b290766445488b80bd0d823ca4023405380b60024030861b1052008c02980850eb2051c168816f0b9e023c3b5928d1ce62bbc0f190390a4605ec1a2408f839a035c81e80bb180a0a0415582e1086e0a642dc82ed09c229ea030c08500b6035c004861b00de05d410180611d0a0b441708147207a07342dc8299014206d2030c0d7040601bc1b680d70dea0b4414e4023810a016c00482cb0046016c41480530086186c012808f010a1d640a385d10eaa0ecc1108061012a0fac29e8637069e085a04ac0b301aa041a047c1470086186c012808500b6002441480230ba2064c0b787370ece40dc04c8493091248ac021861b082a3c8c1464053810a016c06b80091052010c30d80230432084c0479171092a125c2498489046a008414680950176080c012873b0efe1c140a385d102ca014c8bb815305d102560a383b30232064c1d587cb03a9023e02d882904260214004808f028e025405d8d66812b2bbc0c9408f80b620a406b808f0766020427680e9069626a2047c3b30c36016c4148219010a00240218081082a0a34165819309da137472b80250e6e1d9c561848f0e0a074c1c6408580b60024032c2d104a9011e023864909510026004804480b7016c30d8043082a01140dd806506da02140b180e90ada0ecc0a3809505aa0294395873704c606640ab84d3011d029602d806511061c5c0a380230086186c20a8133076607443b380a5038e093c1f580b30075025644187170c36010c20a813303a2008c04a873b02ca029204ac141036a0af48ce9314810b016c0dd8065028202141d98094810b01141b68883010a0d5419e89a9133622bc31d84e916e2073204ac14700b60114032861b0086220c20a8095275a02dc02d88830e2e186c02184150266209a04ac21f012a1ed405bc1931ae1025604a84e91acd02560e88ad50e6e359c09e82c901c605e436f408f87b603840598baf024a) (ReplayFast.packedGroup 6 0x234731825f03fa00bc08c8c6c805f319c13d8d10805709147698005007a17ec06382071ae100162fd8245000a023431180c7040e0b8a002c009000a09bc08c8284800b00243398083005e009c2fd803118d60b6c1ee808b000600140158c51039a00cc731825f03fa315402a8279003a318c098836118b900c60138ed3048a046404e8d9f05b606e41ee881b000a2104018403d8f3a0252018c05100563244019801d0262355436e82a30622017a017cd8f02323192004c6cd005e002433982451da600c40418d951872334408885fb007a188c68e8c64807b0cbc1668d648063002476984d30225006e122801a80131b3c018802f1b26002431d801a8063017401786cf1b26002401884d300ae00f403b806519ad01de04b809a80bb13b42738036805f17e421880ad005e18ec1fd84d3031a1b3c61e8077021601746344077805e1b3c2fc8431015a30f41218cd709a6015c31d83fb031a019603b80810282066c0ae402f886217e43668ed3015a30fc76982450bf210c40568c27005e09d405584d30c7601943c180990f3a30dc62082db02b641ec1d6881b103e13ac26c8869100e0e0c68e83990736034461140ad822211e40148eb08157310c66e802702224202032c0651da610c42698d1d015a02ac057808e8157310c0558c6c815f1aec0c940ad9a3a409433e82de81331f24056809901fa0892056c10d0592466a041c0830c260162052c6130ce2016c06040a187a605c4375875924de01ba00bc297002d000600081d8813700041ae409980020962022c0010089020e0008082812b000416740938002131a047c0010279022600082a4810f000449d408580023f92032c0012301018e0008fd080c300048a2405d8002449a02dc00122d10166000869c807f00044d1403b800212d201bc001157100d63b981cc804300840da402d8dd604ec05880d6804716a404a40219dee073200ac99725c626ba009c7c9032500061d98000800f039c08a40018026005413f82270002001c2f285c1017a002c662831f095641a421e846d0e361c4438583ef00de0afc3218021006206ec01a814080431d046ea8139006207ac00e81bb0159000600a822700020504323836d04fe134c01181030041008e00a822700020504323836d002613bc158402185ca03a402e915a801b00340394001817a0084000802301ca041a011c07b262e051a010c31d00020db400a8193017a09fc11384d300b636bc1e486bd0bd2077c008868105a20f9c199803e80230d940184001802a09fc00086c314a2064c6d74001805a0054009802104fe08340088023092a127400d807b023212640fb85cf08ee398c04580371d4a05bc15b8289000209a43e180f6806f0bac1938037068500461b684ef00420054113827f06da00b4106801309a60b9407484c3008e16d433b8109018a032c0d182d1017a00c408384070d021264300807b02fa3964008926b0a92153c03780b5090d00b60098015044e050432382b1002a089c13f8141005a13bc1b640218026005413f8227004205043238035805a0ac41f18d68805b0b94074838f098500860098015044e008403782cb0c860d9412e40218376004c01a80bd004200b4083809d0d8a0b4417a402d806a005405e8021037a035c009827f023200ec2de814f005a0bd478c83c51fb21b1201dc0bd002a002c0ee403582de035c2e7836d002a134c24a849d0c2a091401d8107006a084c300805903e64a6c13b802d07122954529826b046d016694c8560807718540b785cf037a180401d80150232004c3b18561044207cc8418147030e016201dc0150232180424c849502de173c009827f253207cc04d929b254617a478c8061030e0bc411040378c0e031a009c063002602f41e4801504fe089c1b6803b0c4e3e3c01b8031041a0c4c3048233219609f48a687590436013403d80be806f018c1b6803b0d4202f431d801504fe089c269860f076a06ec06b806500421a0436888db1172456c0748ac306fe107401b900480cb0054031836d0076115c00980bd0506041a031c015001602f4113843d000e1794388803103760a1a01dc013017a0f2400a800b04fe089c01d8cc500620084307823301d6073430787830c76134c0c98063007e0984168837b0f0a1e1c0e881bb02720b941398e29050e42bc05b810917da1d74316862b018a430429e808e80771e0c31d801504fe089c26986810076064c01f806385f6016e03f8272807f07343c1826106f6456c13993b68077182400980bd0792005411385cf007600fc3ac805b0c9a0eec2b08061065a3ca40f983d1079a04dc0bf83c30559016e30483d7215e17a402d840f01ae240c577814680b709141a68128807f182400984b1028d00ee30486810f06134c1658287229a040425891730bd205bc0dd828b039a1dc48ad85b5116622742c38788802718ec00a827f044e134c00986810bca03b41b686d911b622e48ad8a5515861ab41308308802f0bfc06b40138026005400580bd198a09fc11380310042183c63a803b03a206ec14390af0bce17a4315805b0eb21d7c21982ff00b219f411f84ab002e164c19182b48077005413f80bd004231d40188013001633141138007007609dc01f405ba0ae07c201fc36d0062035c0108c75007e064c3ac805b008e0dfc124827105ae0a9a02dc2d1028e))) (q (q (ReplayFast.packedGroup 6 0x1f67a5801a80f70c3c0014077963e006a03ad38f000501c68e6800280db40b400d406ba38e006a032cde90035018e299801a80c30df400d405f8e9e000a02ed04d0035016e28b801a80b3245c00d40579f32006a02ac4130035014e1d0801a80a33b3400d404d80fe000a025d12f003501261b18002808f2e5c0014043920e006a01fd007003500f61fe801a8077119c00d40398b66006a01bc355000500d61ac800280630e5c001402f8342000a014c1a50005008e1bc8002804338d4001401d8696000a00cc3990005004e1cf800280230e74001400f87ca000a004c3b30192048c05c80b3028e2ebc00e80230e0500160a3801b00421e0c00280190012064c009800f0021002600d80030d161e0c0048ca100b5006600187830052006c0018019076600840e6833b0476295200cc00300420064980833e8033000c3c180288023006c001868b0199003e00d8783000a1cdc0078085002218243b3804d135203f42bb813b029e2b2406780190066099c0a0402180061e0c0108029832601fa010c003003600843c181cd06f6014c59c889711ee23fc0d2855f0a6215a444888d70052413477f89a50c760854052832880531a8419d8de701c60dba010c1a70005006600d806d0051004630a8062801f1cdc7bf8062800701ac00d80e9000600840cc83cf260205940c880350d420314872803105c9000e00d806b01d213a400c800f06da0044001803902c5004600d800f00d600640088061004206641b680050e6e0b94074856918b2011c0e683d1112e0b44042807100c5004600d836d0d160b9423380e909d216cc0698163007222cc45a88811f5a1214053800310da00440a04003803603a445988b711ae22740108199000a1cdc2d980fd005e000c3b3402f803600840cc863b03c2075c77f832d0d42088c023400f803606d4074806b005e00dc03784e90b66003c9704037803613a401081990fb23e5423a832101ae1bac11c81b2805f006c00c82e501d201ac01081990bde17cc19b802f00de402482c87d9008e03b462c80fd0ed100be00d8681003203a427485b300d600840cc92e1116e235c01783d1008e1b52017c01b01d213a42d992e10d0222dc46b8021033217cc2f783370eee1f5c35086d48033006c07484e90b6600ec350801900de4b8445b88d7203a006c0da8021033200ec35886b5003201bc074856b000a0db427485b325c222d4452803d005e00dc03583cb031d00f637583ef202e035a017c01b01d213a42d9801900de4b8445a88a5116221440108199000a0db43bb81b50e5e00ec35a86b1072a1f343e4802f153e404406b83ef064212b40b1801f1e8900be079840c8033006c010819900761a8401b802f01d2058c2b680191efe06ac1b640038dd6000c0e64019803613a40b1856d225e22dc46b802103321cdc35a86b10d4207343e4801901fa00f41b68fc11dfd00f61b883c70ec21a049264019803613a40b1856d225e22dc46b88b31c8e00840cc90f1028200641b88f95153e26cc09d82390d5e035a00cc01b09d244bc45b88d7116622742d9836d1dfe225c00180190c760b4437580428077006c01b806b00420664932802f01d213a42d992c109a219f4232803b20b20db40b1868b007222cc4408485014e024a01dc01b00d603a427485b3036a01bc00292e1001e0db201bc03100d500be0358037005e00c61d980e2805f006c07485b300d600dc1648f3f116e235c45a8fad114a15a401081990b9e10a42a585450ab249948888427083613a40da8191031616642d58163076646dc013806f028200c425e86b10f9205240174037803600d420d80e909d20b9401b84671fcd00d600d803501d100de00d82e50836156407484e9004206640c883d1008e3b3401ac891116244ac2b68162805f006c35085590a8a0db40178eff0f9218ec195807b044100c600d88b711ae22cc44e85570a8a073482c836d0006059c5e2402f8036021c71040218042058a015c01b0b66119c5a340298c8e2d62013c64701e900860a3801b01d213a42b6912f11623c1401284c3006a008449482e4804b40c40e6402193c2008200dc03b007e069401b4019804a328402c400d8102099a002c005001a03a2004cdfb07c6034a002c4d5039a00642dd84e900de4b8445a88a511662274002878305962ce4261816307660dd40da80090a1100660d1800d8f060b2c03f400580de07343c1868b09d216ec97088b711ae00140a088b5114a22cc44e88b110a215ac12f8c6f10962ce40cc80d7034606ec0b1809f036a05dc00c40098b7613a497088b3113a1a2c3b887890e9235c2002c6450db1000e3e9877106f600ec345840880033b4c122863b0002041c0068e648003000c122800919a6002c66885f91da604640028647028201d403d8147048a0eac174855907d605940518233027e00040c18cdc800b309c0058cd100520464629808d0152200c73d807d0802051c2898cdd175e053401e8c790a2a336a001ced3000600141038c32800b3b4c0018009187600145f7800b187217ec12281410102190c0d4881f11c2216c13a8c33059a0f8c85e835f0f060c1c030809504da240c0448c4118620ff436e86fe800b000c76980091876002c61c8673086a0824116804b009230bc611827b256d000e31d801b048a3b4c002803d004e0024015808b0006) (ReplayFast.packedGroup 5 0x1401a85bf1e3a0c9409986810c86229a00cc003000e3f0c0008a7f00de051c00f85050a2600f40a7914700362b0c00c8a5501c20f448779317242e00cc083401980061cbc0ac825f0d5a0234010841f0c7619140a081bb010201cc7f58c0f045a336200bc003000e000453f806f002a005c01a8c8a802f000c3758fc314fe007c037813b02d6005c42888e5249646dc0a08081010e302c28a800b1811005e001813b0dd601bc3978159006a0c649cd8016802b00c40e64001828e000c0148001009e0022000c003000a1ddc81c86a1003e001c7e1806f158600843218003000a001c0378fc3003e1ddc81c86a11586008431d83cf002a05040138a551e32009434080010636015c0e68633018a00640b44025800a000c00a8141079e001c0378fc3003e1ddc81c86a11586008431d8027004a0732013c0810fde03848ea817d037a01e2012ca55012200640dd82e70046035a010c003006a1b5c46888d5112222947898050802b0014001801f000e01bc01a8fc30eee051c32280152071007e2698009011d005635086d711a2236c46a889111722224452804b0ea214e401380510027006c5614007800a1f640264003800a13541d989911352019401c8003003626940038997002a004c9a1806f25c222c44488053018a2462009c3b30006006c0038de7135226944cb80651336007c009806e803f00144d483b30006006c4d280071bce018c4cb801500ca03f40e687d91f2a1cdc1c389a700960c5c458863b10a222443b0805d0e2214ec01080d68027004c031803b00721714970801f116222f4428889110f20174007853b0a6e0c6456e81cc800f00141d980030036269401d89a90072019426a8991039a038401589af20120f4403781ed1c764b8445988b511022294012801f1336022c651924b23fe050403080810466000409c8006804b13540338990800700144d484d513220ecc03e88b111223c14023806f005a26bc02189a50012038c0059167134e00944cb81cd0006004497d8ef702821a847ed899a804b26a403e88b1005a26bc7828024805b0014023806f135201f445b88d7117a21e44598e4700ca13544c881cd20124d0c82c8f9500f61a844d390f1007e0164044802c808f26a403e88b711ae22d4452856909aa26443a3864300ea266c02389af049a1a840364047935201f44588f05008e0732001c0050012002c01e807d116a3eb445280390c8e30ac5bb80851b221a84340841b0006134200dc2150011000e0508002802b000c00a801a811b0dcc00d4005800a0db2045c4a30005022600181170035021e00285da810b139400d4083867e000a03fc3a30005)) (q (ReplayFast.packedGroup 3 0x8c13840078006000456a877300220ecc0038fc300de00d49e98fa90c760032003c00503760ecc0008ad503ee051c0c083070e8e1c442b39199060a0a6c0d68077079604e40778ac28003000c0178003005200140018001003e001c03780351f861ddc53f81590e5e0054004807100be239447388511c8e0c640e6802306d20d9c06b800b002e2b2402a806b0025005e002871d0035002e002801f07f6002c02d8d9f0e3a2b22004c00114fe01340a38015003e005c00c800b008200246c1931715861f2452a86ad1b3900660028003002e001c0008a7f00de3f0c375872f003e00d43bb801b159200646b2401b8006) (q (ReplayFast.packedGroup 2 0xa5c002871105fa0bfc02281c30bad002e12f800a8003000c014800115a9002e0038001027e0122004c001057e0132003c003005207340018005028e000400383b3003e2b540a08011006e0dd47448a5525f62b2c486891100de235c43c86d721e2003c31d80fd0046035c38888f4800f000c00380d7003a) (ReplayFast.packedGroup 1 0x600bc00180070052020c0018001000e073401480090016051c0348a5502b24cec77b80e101ae242c5d7885500fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30117 : (runProg 6 (evenMask 217) (s30117,get4 s30117 0) p30117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h56 h64 h76 h78 h81 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s30117 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,(R (R Z5065 u14 14) u78 78),Z998,Z998⟩,⟨Z1755,Z6801,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z7771,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z3641,Z186,Z186⟩,⟨Z1189,(R (R Z5135 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1965,Z7196,Z1965,Z1965⟩,Z2734⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨(R Z1357 u92 92),Z5342,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2100 u112 112) u120 120),Z7477,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z2972⟩,⟨⟨Z724,(R (R Z4767 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1541 u22 22),Z6218,(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2299 45),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5082 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u107 Z1815 107),Z6876,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z7839 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1276,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1276,Z1276⟩,⟨Z1988,Z7246,Z1988,Z1988⟩,Z2787⟩,⟨⟨(R Z402 u88 88),(R Z4100 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1398,(R Z5527 u112 112),Z1398,Z1398⟩,⟨Z2197,(R Z7523 u92 92),Z2197,Z2197⟩,Z2994⟩,⟨⟨(R u16 Z794 16),(R (R (R Z4912 u14 14) u76 76) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1578,(R (R (R Z6454 u24 24) u88 88) u92 92),Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1126,Z1126⟩,⟨Z1866,(R (R Z6980 u24 24) u88 88),Z1866,Z1866⟩,Z2636⟩,⟨⟨(R Z295 u78 78),Z3767,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1312,(R (R Z5172 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2034,(R Z7292 u64 64),Z2034,Z2034⟩,(R Z2836 u120 120)⟩,⟨⟨Z475,(R (R (R Z4172 u14 14) u78 78) u112 112),Z475,Z475⟩,⟨Z1420,Z5664,Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R Z7591 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z923,(R (R Z4958 u22 22) u76 76),Z923,Z923⟩,⟨Z1604,(R (R Z6486 u24 24) u88 88),Z1604,Z1604⟩,⟨(R u109 Z2363 109),(R (R Z7696 u64 64) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1159,(R (R Z5117 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1888,(R (R Z7109 u24 24) u88 88),Z1888,Z1888⟩,(R Z2679 u120 120)⟩,⟨⟨Z334,Z3847,Z334,Z334⟩,⟨Z1328,Z5198,Z1328,Z1328⟩,⟨(R u56 Z2057 56),Z7435,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z554 107),(R (R Z4746 u76 76) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1467,Z6034,Z1467,Z1467⟩,⟨(R u43 Z2243 43),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3099⟩,⟨⟨Z970,(R (R Z5016 u76 76) u112 112),Z970,Z970⟩,⟨(R u16 Z1631 16),Z6574,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2507 113),(R Z7742 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z5070 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1770,(R (R Z6822 u24 24) u88 88),Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z7777,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3658,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1193,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1193,Z1193⟩,⟨Z1970,(R (R Z7227 u24 24) u88 88),Z1970,Z1970⟩,(R u56 Z2746 56)⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,⟨Z1361,Z5353,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7498,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2978⟩,⟨⟨Z767,(R Z4863 u112 112),Z767,Z767⟩,⟨Z1558,Z6308,Z1558,Z1558⟩,⟨(R u45 Z2308 45),(R (R Z7664 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1063 u22 22),(R (R Z5087 u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u107 Z1828 107),Z6940,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z7852 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3722,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1290,(R (R Z5157 u14 14) u78 78),Z1290,Z1290⟩,⟨Z1993,(R Z7252 u92 92),Z1993,Z1993⟩,(R u56 Z2795 56)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),Z5588,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,Z7534,Z2203,Z2203⟩,Z2998⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4916 u14 14) u76 76) u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1582,(R (R Z6462 u24 24) u88 88),Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1131,Z1131⟩,⟨Z1874,(R Z7008 u64 64),Z1874,Z1874⟩,Z2648⟩,⟨⟨Z310,Z3803,Z310,Z310⟩,⟨Z1316,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2043,(R (R Z7423 u24 24) u88 88),Z2043,Z2043⟩,(R u56 Z2841 56)⟩,⟨⟨Z505,(R Z4236 u112 112),Z505,Z505⟩,⟨Z1424,(R Z5711 u93 93),Z1424,Z1424⟩,⟨(R u107 Z2230 107),(R (R Z7596 u64 64) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3067⟩,⟨⟨(R Z932 u81 81),(R Z4967 u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1608,(R Z6496 u92 92),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7704 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3246⟩⟩,⟨⟨⟨Z159,Z3602,Z159,Z159⟩,⟨Z1163,(R (R Z5121 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u45 Z1899 45),(R (R Z7114 u24 24) u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2694 49)⟩,⟨⟨Z341,Z3860,Z341,Z341⟩,⟨Z1339,Z5234,Z1339,Z1339⟩,⟨(R u56 Z2063 56),(R Z7443 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2942⟩,⟨⟨(R Z559 u76 76),(R (R Z4754 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1473,(R Z6062 u92 92),Z1473,Z1473⟩,⟨(R u43 Z2247 43),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3103 u92 92)⟩,⟨⟨Z980,(R (R Z5042 u76 76) u112 112),Z980,Z980⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6646,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2512 113),(R Z7746 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u24 24),(R (R Z5074 u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1778,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7784,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R (R Z7232 u24 24) u88 88),Z1976,Z1976⟩,Z2769⟩,⟨⟨(R u16 Z368 16),Z3886,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1365,(R Z5371 u93 93),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7506 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2985⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4904 u14 14) u76 76) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1569 u78 78) u93 93),Z6342,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2313 109),(R (R Z7668 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1068,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z1068,Z1068⟩,⟨Z1849,(R (R Z6971 u24 24) u88 88),Z1849,Z1849⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3758,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R Z1304 u81 81),(R (R Z5163 u14 14) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2009,Z7259,Z2009,Z2009⟩,Z2827⟩,⟨⟨(R u65 Z440 65),(R (R Z4149 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R Z5612 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2212 43),(R Z7551 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z883,(R Z4927 u76 76),Z883,Z883⟩,⟨Z1586,(R (R Z6470 u24 24) u88 88),Z1586,Z1586⟩,⟨(R u45 Z2330 45),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R (R Z5108 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1878,(R (R Z7041 u24 24) u88 88),Z1878,Z1878⟩,Z2668⟩,⟨⟨Z324,Z3826,Z324,Z324⟩,⟨Z1320,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1320,Z1320⟩,⟨Z2048,(R (R Z7427 u24 24) u88 88),Z2048,Z2048⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z510 u78 78),(R Z4404 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1428,(R Z5756 u112 112),Z1428,Z1428⟩,⟨(R u107 Z2235 107),(R (R Z7634 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z941,(R (R Z4986 u76 76) u112 112),Z941,Z941⟩,⟨Z1618,Z6526,Z1618,Z1618⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7731 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3260⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨Z1167,(R (R Z5126 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z1930 109),(R Z7134 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z345,Z3864,Z345,Z345⟩,⟨Z1343,Z5257,Z1343,Z1343⟩,⟨(R u56 Z2069 56),(R Z7449 u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2952⟩,⟨⟨(R u16 Z582 16),(R (R Z4758 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1489,(R (R Z6124 u24 24) u88 88),Z1489,Z1489⟩,⟨(R u43 Z2251 43),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z985 u81 81),(R (R Z5057 u14 14) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R Z6736 u24 24) u88 88),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2518 113),(R Z7754 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z5078 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1782,Z6850,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z7791,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1255,(R (R Z5148 u14 14) u78 78),Z1255,Z1255⟩,⟨Z1983,(R (R Z7236 u24 24) u88 88),Z1983,Z1983⟩,Z2779⟩,⟨⟨Z386,(R (R Z4064 u22 22) u76 76),Z386,Z386⟩,⟨Z1383,Z5402,Z1383,Z1383⟩,⟨Z2177,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2177,Z2177⟩,Z2989⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4908 u14 14) u76 76) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1574,(R (R Z6402 u24 24) u88 88),Z1574,Z1574⟩,⟨(R u109 Z2317 109),(R (R Z7673 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (R Z5095 u14 14) u22 22) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1858,(R (R Z6975 u24 24) u88 88),Z1858,Z1858⟩,Z2626⟩,⟨⟨Z285,Z3762,Z285,Z285⟩,⟨Z1308,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1308,Z1308⟩,⟨Z2021,(R Z7271 u64 64),Z2021,Z2021⟩,Z2832⟩,⟨⟨Z455,(R (R Z4164 u14 14) u78 78),Z455,Z455⟩,⟨Z1416,(R Z5656 u93 93),Z1416,Z1416⟩,⟨(R u43 Z2222 43),(R (R Z7570 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z908 u22 22),(R Z4942 u76 76),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1590,(R (R Z6478 u24 24) u88 88),Z1590,Z1590⟩,⟨(R u45 Z2335 45),(R Z7692 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),(R (R Z5113 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1884,Z7092,Z1884,Z1884⟩,(R Z2675 u120 120)⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨Z1324,(R (R Z5191 u14 14) u78 78),Z1324,Z1324⟩,⟨(R u56 Z2052 56),(R (R Z7431 u24 24) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R u43 Z522 43),(R Z4700 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1432,(R Z5854 u112 112),Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R (R Z7639 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3089⟩,⟨⟨Z960,(R Z4999 u76 76),Z960,Z960⟩,⟨(R Z1624 u93 93),(R Z6554 u92 92),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2495 49),(R Z7736 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3291⟩⟩,⟨⟨⟨Z177,Z3619,Z177,Z177⟩,⟨Z1185,(R (R Z5130 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1956,(R (R Z7190 u24 24) u88 88),Z1956,Z1956⟩,(R u113 Z2720 113)⟩,⟨⟨Z350,Z3874,Z350,Z350⟩,⟨Z1353,Z5276,Z1353,Z1353⟩,⟨Z2088,Z7455,Z2088,Z2088⟩,Z2963⟩,⟨⟨(R u45 Z637 45),(R (R Z4762 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1520,Z6190,Z1520,Z1520⟩,⟨(R u107 Z2276 107),(R (R Z7655 u24 24) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z991,(R (R Z5061 u14 14) u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6781 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7762 u64 64) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R (R Z5066 u14 14) u78 78),Z999,Z999⟩,⟨Z1756,(R Z6808 u92 92),Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z7773,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3653,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1190,(R (R Z5136 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1966,Z7200,Z1966,Z1966⟩,(R u56 Z2736 56)⟩,⟨⟨(R u16 Z355 16),Z3879,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1358,(R Z5347 u112 112),Z1358,Z1358⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7482 u64 64),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z2973⟩,⟨⟨(R u16 Z732 16),(R Z4779 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1544 u14 14) u22 22),Z6226,(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u45 Z2300 45),(R (R Z7661 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5083 u14 14) u78 78) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u107 Z1818 107),(R (R Z6889 u24 24) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z7841 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1279,(R (R Z5154 u14 14) u78 78),Z1279,Z1279⟩,⟨Z1990,(R Z7247 u64 64),Z1990,Z1990⟩,(R u56 Z2790 56)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4104 u76 76) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1399,(R Z5532 u93 93),Z1399,Z1399⟩,⟨Z2198,(R Z7525 u92 92),Z2198,Z2198⟩,Z2995⟩,⟨⟨(R u16 Z795 16),(R (R (R Z4913 u14 14) u76 76) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1579,(R (R (R Z6456 u24 24) u88 88) u92 92),Z1579,Z1579⟩,⟨(R u109 Z2323 109),(R (R Z7678 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨Z1867,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1867,Z1867⟩,(R u56 Z2645 56)⟩,⟨⟨(R Z298 u78 78),Z3769,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1313,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1313,Z1313⟩,⟨Z2035,(R (R Z7399 u24 24) u88 88),Z2035,Z2035⟩,(R Z2837 u120 120)⟩,⟨⟨(R Z480 u14 14),(R (R Z4180 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1421,Z5669,Z1421,Z1421⟩,⟨(R u107 Z2227 107),(R Z7593 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z926,(R (R (R Z4961 u22 22) u76 76) u112 112),Z926,Z926⟩,⟨Z1605,(R (R Z6488 u24 24) u88 88),Z1605,Z1605⟩,⟨(R (R Z2381 u78 78) u112 112),Z7697,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3241⟩⟩,⟨⟨⟨Z139,Z3596,Z139,Z139⟩,⟨Z1160,(R (R Z5118 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1889,(R (R Z7110 u24 24) u88 88),Z1889,Z1889⟩,(R Z2680 u120 120)⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨(R u56 Z2059 56),Z7440,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z556 107),(R (R Z4751 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1468,(R (R Z6054 u24 24) u88 88),Z1468,Z1468⟩,⟨(R u43 Z2244 43),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3100 u92 92)⟩,⟨⟨Z971,(R Z5018 u76 76),Z971,Z971⟩,⟨(R u16 Z1637 16),Z6590,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2508 113),(R Z7743 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3405,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,(R (R Z5071 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1772,(R (R Z6823 u24 24) u88 88),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z7781 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3672,Z194,Z194⟩,⟨Z1194,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1194,Z1194⟩,⟨Z1972,(R (R (R Z7228 u24 24) u88 88) u92 92),Z1972,Z1972⟩,(R u56 Z2748 56)⟩,⟨⟨(R u16 Z362 16),Z3883,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1362,(R Z5358 u112 112),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2979⟩,⟨⟨(R Z772 u80 80),Z4868,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1560,(R Z6310 u92 92),Z1560,Z1560⟩,⟨(R u45 Z2309 45),(R (R Z7665 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1064 u22 22),(R (R (R Z5088 u14 14) u22 22) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u107 Z1830 107),Z6941,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z269 u14 14),Z3733,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1296,(R (R Z5158 u14 14) u78 78),Z1296,Z1296⟩,⟨Z1994,(R Z7254 u92 92),Z1994,Z1994⟩,(R u56 Z2796 56)⟩,⟨⟨Z429,(R (R Z4140 u14 14) u78 78),Z429,Z429⟩,⟨(R Z1408 u92 92),(R Z5593 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,Z7536,Z2204,Z2204⟩,Z2999⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4918 u14 14) u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1583,(R (R Z6464 u24 24) u88 88),Z1583,Z1583⟩,⟨(R u109 Z2327 109),(R (R Z7682 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1138,(R (R Z5105 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1875,Z7010,Z1875,Z1875⟩,Z2662⟩,⟨⟨Z320,Z3813,Z320,Z320⟩,⟨Z1317,(R (R Z5180 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2044,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2044,Z2044⟩,(R u56 Z2843 56)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4296 u112 112),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1425,(R Z5714 u93 93),Z1425,Z1425⟩,⟨(R u107 Z2232 107),Z7597,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z933 u81 81),(R (R Z4974 u76 76) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1615,Z6498,Z1615,Z1615⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7709,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3252⟩⟩,⟨⟨⟨Z160,Z3603,Z160,Z160⟩,⟨Z1164,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R (R Z7116 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2705⟩,⟨⟨Z342,Z3861,Z342,Z342⟩,⟨Z1340,(R Z5247 u93 93),Z1340,Z1340⟩,⟨(R u56 Z2065 56),(R Z7444 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2946⟩,⟨⟨(R u16 Z576 16),(R (R Z4755 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1477,Z6066,Z1477,Z1477⟩,⟨(R u43 Z2248 43),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3104 u92 92)⟩,⟨⟨Z981,(R Z5044 u76 76),Z981,Z981⟩,⟨(R (R Z1674 u80 80) u92 92),Z6694,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z7747 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z5075 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1779,(R Z6839 u92 92),Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7787,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5145 u14 14) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1980,(R (R Z7233 u24 24) u88 88),Z1980,Z1980⟩,Z2770⟩,⟨⟨(R u16 Z371 16),(R (R Z3980 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1371,(R Z5372 u93 93),Z1371,Z1371⟩,⟨Z2155,(R (R Z7507 u24 24) u88 88),Z2155,Z2155⟩,Z2986⟩,⟨⟨Z776,(R (R (R Z4905 u14 14) u76 76) u78 78),Z776,Z776⟩,⟨(R (R Z1570 u78 78) u93 93),Z6344,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2314 109),(R (R Z7669 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1071,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1071,Z1071⟩,⟨Z1850,(R (R (R Z6972 u24 24) u88 88) u92 92),Z1850,Z1850⟩,(R u113 Z2614 113)⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5164 u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2017,Z7263,Z2017,Z2017⟩,Z2828⟩,⟨⟨(R u65 Z443 65),(R (R Z4151 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1412,Z5614,Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z7552,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R Z904 u22 22),(R (R Z4932 u76 76) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1587,(R (R Z6472 u24 24) u88 88),Z1587,Z1587⟩,⟨(R u45 Z2331 45),(R Z7688 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),(R (R Z5109 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1879,(R (R Z7070 u24 24) u88 88),Z1879,Z1879⟩,Z2669⟩,⟨⟨Z325,Z3827,Z325,Z325⟩,⟨Z1321,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1321,Z1321⟩,⟨Z2049,(R (R Z7428 u24 24) u88 88),Z2049,Z2049⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4496 u112 112),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1429,(R Z5774 u112 112),Z1429,Z1429⟩,⟨(R u107 Z2236 107),(R (R Z7635 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z957,(R Z4988 u76 76),Z957,Z957⟩,⟨(R Z1620 u93 93),Z6528,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2456 u64 64),(R Z7732 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3261⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨Z1168,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1168,Z1168⟩,⟨(R u109 Z1931 109),(R (R Z7136 u64 64) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z346,Z3866,Z346,Z346⟩,⟨Z1350,(R Z5258 u93 93),Z1350,Z1350⟩,⟨Z2076,(R Z7450 u92 92),Z2076,Z2076⟩,Z2958⟩,⟨⟨Z589,(R (R Z4759 u14 14) u78 78),Z589,Z589⟩,⟨Z1490,Z6174,Z1490,Z1490⟩,⟨(R u43 Z2252 43),(R (R Z7652 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z986 u81 81),(R (R (R Z5058 u14 14) u22 22) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6751,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7757 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5079 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1784,Z6851,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z7795 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1258,(R (R Z5149 u14 14) u78 78),Z1258,Z1258⟩,⟨Z1984,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1984,Z1984⟩,Z2780⟩,⟨⟨Z392,(R Z4072 u76 76),Z392,Z392⟩,⟨Z1384,Z5417,Z1384,Z1384⟩,⟨Z2178,(R Z7512 u92 92),Z2178,Z2178⟩,Z2990⟩,⟨⟨(R u16 Z785 16),(R (R (R Z4909 u14 14) u76 76) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1575,(R (R Z6404 u24 24) u88 88),Z1575,Z1575⟩,⟨(R u109 Z2319 109),(R (R Z7674 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1091 u81 81),(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1862,(R (R Z6976 u24 24) u88 88),Z1862,Z1862⟩,Z2628⟩,⟨⟨Z286,Z3763,Z286,Z286⟩,⟨Z1309,(R (R Z5169 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2023,Z7281,Z2023,Z2023⟩,Z2833⟩,⟨⟨Z459,(R (R Z4168 u14 14) u78 78),Z459,Z459⟩,⟨Z1417,(R (R Z5658 u93 93) u112 112),Z1417,Z1417⟩,⟨(R u43 Z2223 43),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z920,(R Z4949 u76 76),Z920,Z920⟩,⟨Z1591,(R (R Z6480 u24 24) u88 88),Z1591,Z1591⟩,⟨(R u45 Z2337 45),(R Z7693 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R (R Z5114 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1885,Z7098,Z1885,Z1885⟩,(R Z2676 u120 120)⟩,⟨⟨Z331,Z3831,Z331,Z331⟩,⟨Z1325,(R (R Z5192 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2054,(R (R Z7432 u24 24) u88 88),Z2054,Z2054⟩,Z2893⟩,⟨⟨(R u43 Z528 43),(R (R (R Z4733 u14 14) u76 76) u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1433,(R (R Z5982 u24 24) u88 88),Z1433,Z1433⟩,⟨(R u107 Z2240 107),(R (R Z7640 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3090⟩,⟨⟨Z967,(R Z5012 u76 76),Z967,Z967⟩,⟨Z1625,(R Z6562 u92 92),Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z7738 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3294⟩⟩,⟨⟨⟨Z179,Z3620,Z179,Z179⟩,⟨Z1186,(R (R Z5131 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1959,Z7191,Z1959,Z1959⟩,(R u113 Z2725 113)⟩,⟨⟨Z351,Z3875,Z351,Z351⟩,⟨(R Z1354 u92 92),Z5297,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),Z7456,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z2965⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1523,(R Z6194 u92 92),Z1523,Z1523⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7656 u24 24) u88 88),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R u109 Z3139 109)⟩,⟨⟨Z992,(R (R (R Z5062 u14 14) u78 78) u93 93),Z992,Z992⟩,⟨Z1731,(R Z6783 u92 92),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z7765 u64 64) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1003,(R (R Z5067 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1768,(R (R (R Z6819 u24 24) u88 88) u92 92),Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z7775 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3654,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1191,(R (R Z5137 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1967,(R Z7201 u64 64),Z1967,Z1967⟩,(R u56 Z2737 56)⟩,⟨⟨Z357,Z3880,Z357,Z357⟩,⟨(R Z1359 u92 92),Z5349,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7488 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2975⟩,⟨⟨Z750,Z4798,Z750,Z750⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R Z6304 u24 24) u88 88),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u45 Z2301 45),(R (R Z7662 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R (R Z5085 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R (R Z6905 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R Z7845 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z3719,Z244,Z244⟩,⟨Z1283,(R (R Z5155 u14 14) u78 78),Z1283,Z1283⟩,⟨Z1991,(R Z7248 u92 92),Z1991,Z1991⟩,(R u56 Z2791 56)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4124 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1401,(R Z5541 u93 93),Z1401,Z1401⟩,⟨Z2201,(R Z7526 u92 92),Z2201,Z2201⟩,Z2996⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4914 u14 14) u76 76) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1580,(R (R Z6458 u24 24) u88 88),Z1580,Z1580⟩,⟨(R u109 Z2324 109),(R (R Z7679 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3202⟩⟩,⟨⟨⟨Z87,Z3559,Z87,Z87⟩,⟨Z1128,(R (R Z5102 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1869,(R Z6996 u92 92),Z1869,Z1869⟩,(R u56 Z2646 56)⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1314,(R (R Z5176 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2038,Z7402,Z2038,Z2038⟩,(R Z2838 u120 120)⟩,⟨⟨(R Z484 u14 14),(R (R Z4184 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1422,Z5671,Z1422,Z1422⟩,⟨(R u107 Z2228 107),(R Z7594 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z927,(R (R Z4963 u22 22) u76 76),Z927,Z927⟩,⟨Z1606,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7702,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3242⟩⟩,⟨⟨⟨Z141,Z3598,Z141,Z141⟩,⟨Z1161,(R (R Z5119 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1890,(R (R Z7111 u24 24) u88 88),Z1890,Z1890⟩,Z2681⟩,⟨⟨Z336,Z3858,Z336,Z336⟩,⟨Z1330,(R Z5224 u93 93),Z1330,Z1330⟩,⟨Z2060,Z7441,Z2060,Z2060⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z557 107),(R (R Z4752 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1471,(R (R Z6056 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u43 Z2245 43),(R (R (R Z7645 u24 24) u88 88) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3101 u92 92)⟩,⟨⟨Z972,(R Z5019 u76 76),Z972,Z972⟩,⟨(R (R Z1647 u24 24) u64 64),Z6594,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7744 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1010 u24 24),(R (R Z5072 u14 14) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1774,(R (R Z6824 u24 24) u88 88),Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z7782,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,(R (R Z7229 u24 24) u88 88),Z1973,Z1973⟩,(R Z2759 u22 22)⟩,⟨⟨(R u16 Z364 16),Z3884,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1363,Z5360,Z1363,Z1363⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7503 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2983⟩,⟨⟨(R Z773 u80 80),(R Z4871 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1563,(R Z6312 u92 92),Z1563,Z1563⟩,⟨(R u45 Z2311 45),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1065 u22 22),(R (R (R Z5089 u14 14) u22 22) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1833,Z6943,Z1833,Z1833⟩,(R u113 Z2605 113)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3735,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5159 u14 14) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z1995,(R Z7255 u92 92),Z1995,Z1995⟩,(R u56 Z2797 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z4144 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5595,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,Z7543,Z2205,Z2205⟩,(R u43 Z3005 43)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4919 u14 14) u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,(R (R Z6466 u24 24) u88 88),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,(R (R Z5106 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1876,Z7011,Z1876,Z1876⟩,Z2663⟩,⟨⟨Z321,Z3816,Z321,Z321⟩,⟨Z1318,(R (R Z5181 u14 14) u78 78),Z1318,Z1318⟩,⟨Z2046,(R (R Z7425 u24 24) u88 88),Z2046,Z2046⟩,(R u56 Z2846 56)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4312,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1426,(R Z5715 u93 93),Z1426,Z1426⟩,⟨(R u107 Z2233 107),Z7618,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z934 u81 81),(R Z4979 u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1616,Z6506,Z1616,Z1616⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7711 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3255⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z1165,(R (R Z5124 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z343,Z3862,Z343,Z343⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u56 Z2066 56),(R Z7447 u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2949⟩,⟨⟨(R u16 Z577 16),(R (R Z4756 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1487,Z6094,Z1487,Z1487⟩,⟨(R u43 Z2249 43),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3105⟩,⟨⟨(R Z983 u81 81),(R (R Z5048 u76 76) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6706 u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z7749 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R (R Z5076 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1780,(R Z6843 u92 92),Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7788,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5146 u14 14) u78 78) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1981,(R (R Z7234 u24 24) u88 88),Z1981,Z1981⟩,Z2777⟩,⟨⟨Z380,(R (R (R Z4052 u14 14) u76 76) u78 78),Z380,Z380⟩,⟨Z1381,Z5379,Z1381,Z1381⟩,⟨Z2175,(R (R Z7508 u24 24) u88 88),Z2175,Z2175⟩,Z2987⟩,⟨⟨(R u16 Z782 16),(R (R (R (R Z4906 u14 14) u22 22) u76 76) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1572,(R (R Z6354 u24 24) u88 88),Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R (R Z7670 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1072,Z1072⟩,⟨Z1853,(R (R Z6973 u24 24) u88 88),Z1853,Z1853⟩,(R u113 Z2616 113)⟩,⟨⟨Z277,Z3760,Z277,Z277⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5165 u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2018,(R Z7264 u64 64),Z2018,Z2018⟩,Z2830⟩,⟨⟨(R u65 Z446 65),(R (R Z4152 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5641,Z1414,Z1414⟩,⟨(R u43 Z2214 43),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z905 u22 22),(R Z4939 u76 76),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1588,(R (R Z6474 u24 24) u88 88),Z1588,Z1588⟩,⟨(R u45 Z2332 45),(R Z7689 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5110 u14 14) u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1880,(R (R Z7083 u24 24) u88 88),Z1880,Z1880⟩,Z2670⟩,⟨⟨Z328,Z3828,Z328,Z328⟩,⟨Z1322,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1322,Z1322⟩,⟨Z2050,(R (R Z7429 u24 24) u88 88),Z2050,Z2050⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨Z1430,(R Z5791 u112 112),Z1430,Z1430⟩,⟨(R u107 Z2237 107),(R (R Z7637 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3079⟩,⟨⟨Z958,(R Z4992 u76 76),Z958,Z958⟩,⟨(R Z1621 u93 93),(R Z6534 u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2490 49),(R Z7733 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3262⟩⟩,⟨⟨⟨Z173,Z3617,Z173,Z173⟩,⟨(R Z1173 u24 24),(R (R Z5128 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1939,Z7137,Z1939,Z1939⟩,(R u113 Z2718 113)⟩,⟨⟨Z347,Z3868,Z347,Z347⟩,⟨Z1351,(R Z5261 u93 93),Z1351,Z1351⟩,⟨Z2079,(R Z7451 u92 92),Z2079,Z2079⟩,Z2959⟩,⟨⟨Z618,(R (R Z4760 u14 14) u78 78),Z618,Z618⟩,⟨Z1491,(R (R Z6186 u24 24) u88 88),Z1491,Z1491⟩,⟨(R u107 Z2270 107),(R (R Z7653 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z988 u81 81),(R (R Z5059 u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6755,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7758 u64 64) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3491,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5080 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u43 Z1789 43),(R Z6855 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,(R Z7822 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1266,(R (R Z5150 u14 14) u78 78),Z1266,Z1266⟩,⟨Z1985,(R Z7238 u92 92),Z1985,Z1985⟩,(R Z2781 u120 120)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4076 u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1385,(R (R Z5463 u22 22) u93 93),Z1385,Z1385⟩,⟨Z2195,Z7519,Z2195,Z2195⟩,Z2991⟩,⟨⟨(R u16 Z786 16),(R (R (R (R Z4910 u14 14) u76 76) u78 78) u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1576,(R (R Z6450 u24 24) u88 88),Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R (R Z7675 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1863,(R (R Z6978 u24 24) u88 88),Z1863,Z1863⟩,(R u56 Z2633 56)⟩,⟨⟨Z289,Z3764,Z289,Z289⟩,⟨Z1310,(R (R Z5170 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2028,(R Z7286 u64 64),Z2028,Z2028⟩,(R Z2834 u120 120)⟩,⟨⟨Z463,(R (R (R Z4169 u14 14) u78 78) u112 112),Z463,Z463⟩,⟨Z1418,(R Z5661 u93 93),Z1418,Z1418⟩,⟨(R u43 Z2224 43),Z7585,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z921,(R (R (R Z4955 u22 22) u76 76) u93 93),Z921,Z921⟩,⟨Z1592,(R (R Z6482 u24 24) u88 88),Z1592,Z1592⟩,⟨(R u109 Z2360 109),(R Z7694 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),(R (R Z5115 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1886,(R (R Z7107 u24 24) u88 88),Z1886,Z1886⟩,(R Z2677 u120 120)⟩,⟨⟨Z332,Z3833,Z332,Z332⟩,⟨Z1326,Z5194,Z1326,Z1326⟩,⟨(R u56 Z2055 56),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u43 Z531 43),(R Z4734 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1434,(R (R Z5984 u24 24) u88 88),Z1434,Z1434⟩,⟨(R u107 Z2241 107),(R (R Z7641 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3092⟩,⟨⟨Z968,(R Z5013 u76 76),Z968,Z968⟩,⟨Z1626,(R Z6564 u92 92),Z1626,Z1626⟩,⟨(R u49 Z2505 49),(R Z7739 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3297⟩⟩,⟨⟨⟨Z180,Z3635,Z180,Z180⟩,⟨Z1187,(R (R Z5132 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1962,(R Z7192 u92 92),Z1962,Z1962⟩,(R u113 Z2726 113)⟩,⟨⟨Z352,Z3876,Z352,Z352⟩,⟨(R Z1355 u92 92),(R Z5329 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2097 u112 112),Z7458,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2968⟩,⟨⟨(R u109 Z659 109),(R (R Z4765 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1526,Z6198,Z1526,Z1526⟩,⟨(R u45 Z2297 45),(R (R Z7657 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z993,(R (R Z5063 u14 14) u78 78),Z993,Z993⟩,⟨Z1742,Z6788,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z7767 u64 64) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1004,Z1004⟩,⟨Z1769,(R (R Z6821 u24 24) u88 88),Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z7776,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,Z3656,Z190,Z190⟩,⟨Z1192,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1192,Z1192⟩,⟨Z1969,(R Z7217 u92 92),Z1969,Z1969⟩,(R u56 Z2745 56)⟩,⟨⟨(R u16 Z358 16),Z3881,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1360,(R Z5352 u93 93),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7492,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2976⟩,⟨⟨Z764,Z4859,Z764,Z764⟩,⟨Z1556,Z6306,Z1556,Z1556⟩,⟨(R u45 Z2306 45),(R (R Z7663 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3178⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1057,(R (R Z5086 u14 14) u78 78),Z1057,Z1057⟩,⟨(R u107 Z1827 107),(R (R Z6934 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z7848 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3721,Z247,Z247⟩,⟨Z1284,(R (R Z5156 u14 14) u78 78),Z1284,Z1284⟩,⟨Z1992,(R Z7251 u92 92),Z1992,Z1992⟩,(R u56 Z2794 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4128 u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1404,Z5550,Z1404,Z1404⟩,⟨Z2202,Z7531,Z2202,Z2202⟩,Z2997⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4915 u14 14) u76 76) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1581,(R (R Z6460 u24 24) u88 88),Z1581,Z1581⟩,⟨(R u109 Z2325 109),(R (R Z7680 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3203⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z1130,(R (R Z5103 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1873,(R (R Z7000 u64 64) u92 92),Z1873,Z1873⟩,(R u56 Z2647 56)⟩,⟨⟨Z309,Z3774,Z309,Z309⟩,⟨Z1315,(R (R Z5177 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2041,Z7406,Z2041,Z2041⟩,Z2839⟩,⟨⟨Z495,(R (R Z4188 u14 14) u78 78),Z495,Z495⟩,⟨Z1423,Z5692,Z1423,Z1423⟩,⟨(R u107 Z2229 107),(R Z7595 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3052⟩,⟨⟨(R Z930 u81 81),(R (R Z4965 u22 22) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1607,(R Z6494 u92 92),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7703,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3244⟩⟩,⟨⟨⟨Z158,Z3601,Z158,Z158⟩,⟨Z1162,(R (R Z5120 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u45 Z1892 45),(R (R Z7112 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2688 49)⟩,⟨⟨Z340,Z3859,Z340,Z340⟩,⟨Z1338,Z5225,Z1338,Z1338⟩,⟨(R u56 Z2061 56),Z7442,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1472,Z6058,Z1472,Z1472⟩,⟨(R u43 Z2246 43),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3102 u92 92)⟩,⟨⟨Z979,(R Z5020 u76 76),Z979,Z979⟩,⟨Z1655,(R Z6628 u64 64),Z1655,Z1655⟩,⟨(R u113 Z2511 113),(R Z7745 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u24 24),(R (R (R Z5073 u14 14) u22 22) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1775,(R (R Z6826 u24 24) u88 88),Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z7783,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3677,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z5142 u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R (R Z7231 u24 24) u88 88),Z1975,Z1975⟩,Z2768⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨Z1364,(R (R Z5368 u93 93) u112 112),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7504 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2984⟩,⟨⟨(R Z774 u80 80),(R Z4878 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6314,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2312 45),(R (R Z7667 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1837,(R (R Z6947 u24 24) u88 88),Z1837,Z1837⟩,(R u113 Z2612 113)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3756,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (R Z5160 u14 14) u78 78) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z1996,(R (R Z7256 u64 64) u92 92),Z1996,Z1996⟩,Z2807⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),Z5609,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,(R Z7545 u64 64),Z2206,Z2206⟩,(R u43 Z3009 43)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4920 u14 14) u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1585,(R (R Z6468 u24 24) u88 88),Z1585,Z1585⟩,⟨Z2329,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2329,Z2329⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R (R Z5107 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1877,(R Z7035 u64 64),Z1877,Z1877⟩,Z2664⟩,⟨⟨Z323,Z3823,Z323,Z323⟩,⟨Z1319,(R (R Z5182 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2047,(R (R Z7426 u24 24) u88 88),Z2047,Z2047⟩,(R u56 Z2852 56)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4400,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1427,(R Z5716 u93 93),Z1427,Z1427⟩,⟨(R u107 Z2234 107),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z936,(R Z4981 u76 76),Z936,Z936⟩,⟨Z1617,Z6518,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7726 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3258⟩⟩,⟨⟨⟨Z162,Z3614,Z162,Z162⟩,⟨Z1166,(R (R Z5125 u14 14) u78 78),Z1166,Z1166⟩,⟨(R u109 Z1925 109),Z7125,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z344,Z3863,Z344,Z344⟩,⟨Z1342,Z5251,Z1342,Z1342⟩,⟨(R u56 Z2068 56),(R Z7448 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2950⟩,⟨⟨Z579,(R (R (R Z4757 u14 14) u78 78) u93 93),Z579,Z579⟩,⟨Z1488,(R (R Z6122 u24 24) u88 88),Z1488,Z1488⟩,⟨(R u43 Z2250 43),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z984 u81 81),(R (R Z5049 u76 76) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z6719 u24 24) u88 88),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z7753 u64 64) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1025,Z1025⟩,⟨Z1781,Z6849,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z7790 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1254,Z1254⟩,⟨Z1982,(R (R Z7235 u24 24) u88 88),Z1982,Z1982⟩,Z2778⟩,⟨⟨Z383,(R Z4056 u76 76),Z383,Z383⟩,⟨Z1382,Z5401,Z1382,Z1382⟩,⟨Z2176,(R (R Z7509 u24 24) u88 88),Z2176,Z2176⟩,Z2988⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4907 u14 14) u76 76) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1573,(R (R Z6356 u24 24) u88 88),Z1573,Z1573⟩,⟨(R u109 Z2316 109),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3188⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1078,Z1078⟩,⟨Z1856,(R (R Z6974 u24 24) u88 88),Z1856,Z1856⟩,(R u113 Z2617 113)⟩,⟨⟨Z283,Z3761,Z283,Z283⟩,⟨Z1307,(R (R Z5166 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2020,Z7269,Z2020,Z2020⟩,Z2831⟩,⟨⟨(R u65 Z449 65),(R (R Z4156 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1415,(R Z5653 u93 93),Z1415,Z1415⟩,⟨(R u43 Z2216 43),(R (R Z7569 u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z906 u22 22),(R Z4940 u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1589,(R (R Z6476 u24 24) u88 88),Z1589,Z1589⟩,⟨(R u45 Z2334 45),(R Z7691 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),(R (R Z5112 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1882,Z7086,Z1882,Z1882⟩,Z2674⟩,⟨⟨Z329,Z3829,Z329,Z329⟩,⟨Z1323,(R (R Z5190 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2051,(R (R Z7430 u24 24) u88 88),Z2051,Z2051⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R u43 Z519 43),(R Z4572 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1431,Z5796,Z1431,Z1431⟩,⟨(R u107 Z2238 107),(R (R Z7638 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3083⟩,⟨⟨Z959,(R (R Z4997 u76 76) u112 112),Z959,Z959⟩,⟨(R Z1622 u93 93),(R Z6542 u92 92),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2491 49),(R Z7735 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3263⟩⟩,⟨⟨⟨Z174,Z3618,Z174,Z174⟩,⟨Z1174,(R (R Z5129 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1943,Z7158,Z1943,Z1943⟩,(R u113 Z2719 113)⟩,⟨⟨Z349,Z3873,Z349,Z349⟩,⟨Z1352,(R Z5267 u93 93),Z1352,Z1352⟩,⟨Z2082,(R (R Z7452 u64 64) u92 92),Z2082,Z2082⟩,Z2962⟩,⟨⟨(R u45 Z634 45),(R (R Z4761 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1519,(R (R Z6188 u24 24) u88 88),Z1519,Z1519⟩,⟨(R u107 Z2271 107),(R (R Z7654 u24 24) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z989,(R (R Z5060 u14 14) u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6759,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7759 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨(R Z1038 u88 88),(R (R Z5081 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z1802 43),(R Z6862 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,(R Z7826 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1275,(R (R Z5151 u14 14) u78 78),Z1275,Z1275⟩,⟨Z1986,Z7239,Z1986,Z1986⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z401 u80 80),(R Z4088 u76 76),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1397,(R Z5521 u93 93),Z1397,Z1397⟩,⟨Z2196,(R Z7522 u92 92),Z2196,Z2196⟩,Z2993⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4911 u14 14) u76 76) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1577,(R (R Z6452 u24 24) u88 88),Z1577,Z1577⟩,⟨(R u109 Z2321 109),(R (R Z7676 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (R Z5099 u14 14) u22 22) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1864,(R (R Z6979 u24 24) u88 88),Z1864,Z1864⟩,(R u56 Z2634 56)⟩,⟨⟨Z292,Z3765,Z292,Z292⟩,⟨Z1311,(R (R Z5171 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2032,(R Z7291 u64 64),Z2032,Z2032⟩,(R Z2835 u120 120)⟩,⟨⟨Z474,(R (R (R Z4171 u14 14) u78 78) u112 112),Z474,Z474⟩,⟨Z1419,(R Z5662 u93 93),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R Z7590 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z922,(R (R Z4957 u22 22) u76 76),Z922,Z922⟩,⟨Z1603,(R (R Z6484 u24 24) u88 88),Z1603,Z1603⟩,⟨(R u109 Z2361 109),(R Z7695 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1148,Z1148⟩,⟨Z1887,(R (R (R Z7108 u24 24) u88 88) u92 92),Z1887,Z1887⟩,Z2678⟩,⟨⟨Z333,Z3845,Z333,Z333⟩,⟨Z1327,(R Z5197 u93 93),Z1327,Z1327⟩,⟨Z2056,(R Z7434 u92 92),Z2056,Z2056⟩,Z2916⟩,⟨⟨(R u107 Z551 107),(R Z4741 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1435,Z5994,Z1435,Z1435⟩,⟨Z2242,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2242,Z2242⟩,Z3095⟩,⟨⟨Z969,(R Z5015 u76 76),Z969,Z969⟩,⟨(R u16 Z1628 16),Z6569,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2506 113),(R (R Z7740 u64 64) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3303⟩⟩,⟨⟨⟨Z183,Z3637,Z183,Z183⟩,⟨Z1188,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1188,Z1188⟩,⟨Z1964,Z7193,Z1964,Z1964⟩,Z2731⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨(R Z1356 u92 92),Z5339,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2099 u112 112) u120 120),Z7459,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z2970⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4766 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1532,Z6206,Z1532,Z1532⟩,⟨(R u45 Z2298 45),(R (R Z7658 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z997,(R (R Z5064 u14 14) u78 78),Z997,Z997⟩,⟨Z1754,(R (R Z6794 u24 24) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R Z7768 u64 64) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30117 ok30117)
