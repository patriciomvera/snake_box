import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s40020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 801737494453698608) (lf 57349)) (node (lf 1044931881915957384) (lf 8855446045267516456984) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147913) (lf 9150485886046581620800) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 792710503989641228) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793297612932) (lf 3391869) (lf 130855843250256) (lf 7379454317793297612932)) (node (lf 1450033) (lf 1080973869248479260) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 116008410005524) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452495) (lf 1062977064938602600) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087250813060) (lf 878307492533633076) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772796951) (lf 8855247897879028072492) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885001) (lf 950373882396278832) (lf 16711885001) (lf 16711885001)) (node (lf 1135043460841767092) (lf 882798996190953514) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 29140078370853) (lf 900803493189877784) (lf 29140078370853) (lf 29140078370853)) (node (lf 516151) (lf 9372080995515052818484) (lf 516151) (lf 516151)) (node (lf 876611) (lf 93467615510536) (lf 876611) (lf 876611)) (node (lf 1148555359906676926) (lf 8707664933691781955620) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 104465416306736) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1134999473395925020) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 9371954901322555981888) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052578913616040) (lf 8707718963693170966540) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1946263557) (lf 810737553325326360) (lf 1946263557) (lf 1946263557)) (node (lf 7583703081) (lf 1135043453861691420) (lf 7583703081) (lf 7583703081)) (node (lf 1728659) (lf 950362885400789012) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 738671706507608084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573011789929414664) (lf 14227767331) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772813337) (lf 7600959372857044434988) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1728568) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363702) (lf 103364830920760) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526037914533249156) (lf 9297915701458217795608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 9298059833138968330294) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 127552476479496) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 8781505953182282924068) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 104465550524466) (lf 10000375941)) (node (lf 103915728511147) (lf 1008905279020367900) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906611341) (lf 9298239990318203011150) (lf 15906611341) (lf 15906611341)) (node (lf 110016824881924623630630956) (lf 855774098683838500) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 149536802701320) (lf 109962102112284) (lf 149536802701320) (lf 149536802701320)) (node (lf 133602945179827) (lf 113260972589096) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777875) (lf 129756533358700) (lf 1777875) (lf 1777875)) (node (lf 1085498367919587536) (lf 97866467393556) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 9371765743541136310324) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321693) (lf 1071984268823871592) (lf 6510321693) (lf 6510321693)) (node (lf 17114833147) (lf 1062977066146562152) (lf 17114833147) (lf 17114833147))) (node (node (lf 22542605918217) (lf 9150395792063801491480) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 139650862661696) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 6936642381429482881036) (lf 1876165) (lf 1876165)) (node (lf 3522845) (lf 855775192826708006) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8560172059089269456956) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 13825064988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 950340894362599432) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 1062946278613024816) (lf 16980484325) (lf 16980484325))) (node (node (lf 46731190542357) (lf 1134999476013858856) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 8855446054063609479208) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385289) (lf 14966620196) (lf 5973385289) (lf 5973385289)) (node (lf 16309199029) (lf 801730904363253796) (lf 16309199029) (lf 16309199029))) (node (node (lf 123708011454617) (lf 1135012670153392192) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 9298023803242437673012) (lf 106115557138605) (lf 106115557138605)) (node (lf 193520556802136) (lf 7674512142180183867400) (lf 193520556802136) (lf 193520556802136)) (node (lf 16980484285) (lf 7010528450110397169700) (lf 16980484285) (lf 16980484285))) (node (node (lf 57727649128457) (lf 136349643374616) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503777927) (lf 136353669906516) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 6567779557548658819084) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 6936777505910978658346) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 97868346441776) (lf 1204357)) (node (lf 129204227498123) (lf 9372026936926361485336) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668971721) (lf 8265069192104676802624) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 8707655913298387664908) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 4362477609) (lf 1008919572671741980) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573321) (lf 116010289053744) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788374734) (lf 15973073006) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 188435) (lf 12214255651) (lf 188435) (lf 188435)) (node (lf 105015642841255) (lf 8264961094718503436332) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 1062965522348212272) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 801737501433020464) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274414891845003001860) (lf 1080947480969052184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117047) (lf 116560447045686) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 7010564463514253410312) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 855774093315080228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 129754184122416) (lf 2483101701)) (node (lf 59926403964941) (lf 11543085084) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906513099) (lf 9298276011418640646208) (lf 15906513099) (lf 15906513099)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 864780748853870616) (lf 11610988677) (lf 11610988677)) (node (lf 132504104607917) (lf 98967321215016) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544200349672429731860) (lf 14161182740) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13577312605488242360368) (lf 6494019607249497178132) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88520954929301) (lf 15033720928) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023607) (lf 8265069181109560524844) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056415) (lf 1044951124644003900) (lf 2056415) (lf 2056415)) (node (lf 1693419988264484920) (lf 1310776) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691421873) (lf 9371954895824997842998) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 747675612864626700) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 127554355527716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 1071960072789655608) (lf 13221666949)) (node (lf 95119232770189) (lf 1144013269854748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298791052) (lf 9298276022413756923988) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104396091627) (lf 855775198195466278) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023082331209736) (lf 123156241842204) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1089970077883973778) (lf 136350717116456) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777815) (lf 1004393987374891044) (lf 1777815) (lf 1777815)) (node (lf 1085497268139327664) (lf 9932570644) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 51131384569869) (lf 17047249022) (lf 51131384569869) (lf 51131384569869)) (node (lf 94300641436780481776779288) (lf 116560312827956) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 15101305045) (lf 15973638254) (lf 15101305045) (lf 15101305045)) (node (lf 17114816747) (lf 15839002732) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727649128487) (lf 7084369463003828371480) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295834821) (lf 131954818023496) (lf 14295834821) (lf 14295834821)) (node (lf 7449944167) (lf 738678309214519308) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 7010609516003201613862) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899151881) (lf 3506545) (lf 127555966140476) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 16643981340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 122604673761288) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 103363622961208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 83417800140907063963435012) (lf 819749701120606252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058227) (lf 9150666016837537234984) (lf 12685058227) (lf 12685058227)) (node (lf 8120967257) (lf 122606687027238) (lf 8120967257) (lf 8120967257)) (node (lf 16711983317) (lf 11007164452) (lf 16711983317) (lf 16711983317))) (node (node (lf 15033958561) (lf 1008916280780783688) (lf 15033958561) (lf 15033958561)) (node (lf 105565801316524) (lf 9298059832039456702516) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709622460577) (lf 855771899257929736) (lf 123709622460577) (lf 123709622460577)) (node (lf 2089087) (lf 792723698129174564) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402149) (lf 7822284261949826400280) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 136354475212896) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 7674584201973245181964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 855777391849963562) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1062946276330897456) (lf 1204359)) (node (lf 1053936882281627786) (lf 810740295393411100) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560226109437932765320) (lf 9371873836529263165504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 97865930522636) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 7583834161) (lf 1117009263874179100) (lf 7583834161) (lf 7583834161)) (node (lf 16174948553) (lf 127557509955688) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 792721505279934484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 878307492667850806) (lf 10268893319) (lf 10268893319)) (node (lf 855784546461073558) (lf 109962706092076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007699) (lf 950362887414054962) (lf 1007699) (lf 1007699)) (node (lf 17114800375) (lf 1044931881311469616) (lf 17114800375) (lf 17114800375))) (node (node (lf 125905692598437) (lf 6715371531134182948888) (lf 125905692598437) (lf 125905692598437)) (node (lf 17047224511) (lf 138550679928886) (lf 17047224511) (lf 17047224511)) (node (lf 1925351) (lf 7231970428395444469768) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1071946878650089508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 1062947375842525234) (lf 4630618117)) (node (lf 33538393350157) (lf 1080958476085461020) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906463885) (lf 9298086864632337252424) (lf 15906463885) (lf 15906463885)) (node (lf 16846282987) (lf 9933275156) (lf 16846282987) (lf 16846282987))) (node (node (lf 113259295359110) (lf 107214463729692) (lf 113259295359110) (lf 113259295359110)) (node (lf 131954281685164) (lf 9297969753449839362088) (lf 131954281685164) (lf 131954281685164)) (node (lf 729159) (lf 116010289201200) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 792714902036152340) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307280490633) (lf 16107724912) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 9371954890327439704108) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 14966816828) (lf 1728667) (lf 1728667)) (node (lf 16712130793) (lf 12617777212) (lf 16712130793) (lf 16712130793))) (node (node (lf 819747502366670982) (lf 9371720692151699734552) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 869299194305052832) (lf 9372080996614564446262) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778560549) (lf 1062927586781134860) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 792724797640802342) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 13959299128) (lf 9597689991)) (node (lf 103915728511141) (lf 927841584031383580) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028197556295) (lf 9298276029010826690656) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 93468018278442) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 136350381572124) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 7822284270745919422504) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023647) (lf 116009483042852) (lf 2023647) (lf 2023647)) (node (lf 16846348531) (lf 103364025614356) (lf 16846348531) (lf 16846348531))) (node (node (lf 10478164998020038606860) (lf 954868685058244672) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738221912093) (lf 138550545711156) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353237) (lf 6493884492663606050824) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065690684) (lf 747687701855387684) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 31339370061861) (lf 9297978751853001097240) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 116562057658446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 87970325921804) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 129753513033766) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 8560172060188781084734) (lf 92919001325703)) (node (lf 7449485355) (lf 927847081589604380) (lf 7449485355) (lf 7449485355)) (node (lf 62127843434569) (lf 14161084424) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 936852086116188220) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516071190661) (lf 1008900885470511148) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 9372062974519473537064) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901657) (lf 14161330214) (lf 8120901657) (lf 8120901657)) (node (lf 16980418741) (lf 846768000148668454) (lf 16980418741) (lf 16980418741))) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 1135012671898681516) (lf 9371873829932193398836) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1013431976714698912) (lf 6125057697579801018376) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1720444884563640382) (lf 8560081973902582349860) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 97318121808009) (lf 9371810764144247308312) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 138554572243056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 6494019602851450667020) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359031) (lf 8707709972986590625834) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 8707709976285125509168) (lf 1335435)) (node (lf 33538393350187) (lf 900812289282998300) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 9371900858127027437632) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 7010609501709550452748) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 1144037459110920220) (lf 62126769446957) (lf 62126769446957)) (node (lf 696403) (lf 116009215361044) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 855771900063236116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819738705199775878) (lf 13087801408) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107989974220062870) (lf 131952938975276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007643) (lf 127557509644344) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 97867272749106) (lf 16577880247) (lf 16577880247))) (node (node (lf 125906229502117) (lf 7600815246673852039192) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356228145) (lf 9150449851752004452406) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 7231979435594699227144) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 8707709969688055742500) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 8560136024794692288562) (lf 9463472261)) (node (lf 59927477723173) (lf 12080021532) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832771213) (lf 9298276015816687157320) (lf 14832771213) (lf 14832771213)) (node (lf 15772246187) (lf 114359947870288) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288440841) (lf 1335324) (lf 3288440841) (lf 3288440841)) (node (lf 11289920813158069854242) (lf 9297978760649094119464) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 974919) (lf 116011094507580) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 96766955749396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972865490711134356) (lf 16644595832) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 66524279119913) (lf 7084369478396991160372) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956932425629850) (lf 1062965524495695952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 12751994942) (lf 8523849851) (lf 8523849851))) (node (node (lf 1035927981061849222) (lf 7379508360984463310872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115489988768) (lf 123158187999296) (lf 106115489988768) (lf 106115489988768)) (node (lf 15638241445) (lf 6051198665889813790732) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 96768163708966) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 8707718990081450033212) (lf 10134610055)) (node (lf 130304007577741) (lf 1135007169977434140) (lf 130304007577741) (lf 130304007577741)) (node (lf 1504262754050629702) (lf 9372063014101892137072) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 132507057823917) (lf 96766553161776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 8855364989270316662824) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 1044957720103157796) (lf 2023575) (lf 2023575)) (node (lf 16712098005) (lf 129752305074196) (lf 16712098005) (lf 16712098005))) (node (node (lf 157234323734550) (lf 1080969474624847936) (lf 157234323734550) (lf 157234323734550)) (node (lf 68723570810925) (lf 7822284277342989189172) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089183) (lf 846754804398522376) (lf 2089183) (lf 2089183)) (node (lf 1711436585126035516) (lf 91270471270436) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 138552290541646) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 1062937482385784844) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 7010555475006696325162) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 129755123646526) (lf 110512261243017)) (node (lf 7449436199) (lf 1116998268757737500) (lf 7449436199) (lf 7449436199)) (node (lf 7583965263) (lf 950362884863918092) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 12617629756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810731505810817156) (lf 819754099167117364) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846776247694688404) (lf 7379508371979579588652) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368537) (lf 116010288349232) (lf 14564368537) (lf 14564368537)) (node (lf 1135043461781422260) (lf 792727003643379754) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 1368227) (lf 810731499300290584) (lf 1368227) (lf 1368227)) (node (lf 69823350956087) (lf 9298239976024551850036) (lf 69823350956087) (lf 69823350956087)) (node (lf 942181) (lf 6494001586253917896712) (lf 942181) (lf 942181)) (node (lf 140204578824383) (lf 6936777502612443775012) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 792726454291169416) (lf 9371846792941266337816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485861384) (lf 139654889193596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 7010528436916257636364) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178809) (lf 107763548586026) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 6936777509209513541680) (lf 77978150488493595035746308)) (node (lf 1044931881915941000) (lf 9298167903037351002136) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035269) (lf 9298059838636526469184) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 6936768482219049484300) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 900812294652502150) (lf 3416479) (lf 129757942218856) (lf 900812294652502150)) (node (lf 4362477613) (lf 1117002666804314140) (lf 4362477613) (lf 4362477613)) (node (lf 14027448521) (lf 14161281166) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 15570419816) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 9150395803058917769260) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564270233) (lf 1004417077924724784) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 1044928582776586282) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 927825091356753944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 105565330604086) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 6936768480020026228744) (lf 942147) (lf 942147)) (node (lf 1148553160883421374) (lf 8781451909986754379812) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3457359) (lf 107763951239216) (lf 1089541)) (node (lf 59926403964965) (lf 1144006672784883740) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 9150666030031676768320) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 104463000387596) (lf 1925227) (lf 1925227))) (node (node (lf 3020136461) (lf 878301993096364056) (lf 3020136461) (lf 3020136461)) (node (lf 7583834161) (lf 1144050653250650140) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 1044951121959649300) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 7674584206371291693076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560988180) (lf 14228414548) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136309) (lf 8265042159511796252716) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810587) (lf 1826872) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 104464342564920) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 9371702677753190219800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702576) (lf 9298086854736732602422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1597603) (lf 129751499767816) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 104464611000356) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 129754318340146) (lf 11074117765)) (node (lf 97318390292621) (lf 1080962874132037660) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472298791108) (lf 9298276019115222040654) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13429734148749317144620) (lf 1062939681543258148) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 149538950184968) (lf 109964249595932) (lf 149538950184968) (lf 149538950184968)) (node (lf 819754100241744018) (lf 116559507521576) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1827033) (lf 1728672) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587504) (lf 846758097833099284) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 237595) (lf 17046683683) (lf 237595) (lf 237595)) (node (lf 66524279021593) (lf 105565196386356) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369941) (lf 15570985064) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 1071984265401319528) (lf 16980599027) (lf 16980599027))) (node (node (lf 57727112241189) (lf 9297969744653746339864) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 113263120072776) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 7010429357724455305228) (lf 1876133) (lf 1876133)) (node (lf 3359007) (lf 1044926379994841126) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 107764756545596) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 14227767324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 1004392885984198664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 11812323376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 1135014319756378152) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363464596172608667668) (lf 9150593959243499175976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901717) (lf 950356289538883622) (lf 8120901717) (lf 8120901717)) (node (lf 16980582629) (lf 90170691354660) (lf 16980582629) (lf 16980582629))) (node (node (lf 12886220952) (lf 1135014321366990912) (lf 12886220952) (lf 12886220952)) (node (lf 139101174472885) (lf 9371810779537410097204) (lf 139101174472885) (lf 139101174472885)) (node (lf 193520556802128) (lf 8559955857719852957704) (lf 193520556802128) (lf 193520556802128)) (node (lf 16980353213) (lf 8707628904894762926116) (lf 16980353213) (lf 16980353213))) (node (node (lf 57728185999369) (lf 138548666662936) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486430125394151096454) (lf 138552693194836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 738667308461096972) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260715) (lf 8560090984400371990570) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 846773490995888176) (lf 1335429)) (node (lf 94569476931722) (lf 9298275989428408090648) (lf 94569476931722) (lf 94569476931722)) (node (lf 128107132035209) (lf 8855365002464456196160) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 96766418878476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 401449) (lf 1135020364117164060) (lf 401449) (lf 401449)) (node (lf 132505178595529) (lf 14161133624) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788341966) (lf 738678309751390228) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 188423) (lf 12215148598) (lf 188423) (lf 188423)) (node (lf 105015642841239) (lf 9150404810258172526636) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 1071972721602969648) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 96767761121328) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414894044026257412) (lf 1116976278524887064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12886466742) (lf 123157516910646) (lf 12886466742) (lf 12886466742)) (node (lf 1990885) (lf 846751500763332616) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 936838887815708708) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 130853695766576) (lf 4630585349)) (node (lf 33538393350181) (lf 900814488306286620) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415693) (lf 9372062987713613070400) (lf 14027415693) (lf 14027415693)) (node (lf 16846266603) (lf 127552744914956) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567463469188) (lf 878307490654584856) (lf 94567463469188) (lf 94567463469188)) (node (lf 132504104607913) (lf 7600869298665473605672) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832803989) (lf 116009483894820) (lf 14832803989) (lf 14832803989)) (node (lf 13577312604388730732592) (lf 8707628896098669903892) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 9150512896649229615148) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 1062965523153518652) (lf 1826971) (lf 1826971)) (node (lf 1693419988264353848) (lf 855787294031331388) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 100616656707719) (lf 7600833261072361553944) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691421857) (lf 9298239977124063477814) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 792711609138413580) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 129753378816036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 12616958008) (lf 13221798021)) (node (lf 130303739125925) (lf 12214255644) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970471896088716) (lf 9150666047623862812768) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177963) (lf 1062940781054885926) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 123158389325852) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177395601554) (lf 138549740404776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728711) (lf 1004396186398179364) (lf 1728711) (lf 1728711)) (node (lf 2023667) (lf 7010609506107596963860) (lf 2023667) (lf 2023667))) (node (node (lf 10478020865789331144716) (lf 900825489529700416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 123157382692916) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 15973736558) (lf 1843421) (lf 1843421)) (node (lf 1144052860663513322) (lf 15973220462) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 31338833174537) (lf 7379517368183718068248) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369576645) (lf 136352864600136) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 747685508469276684) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 8560136018197622521894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3252619) (lf 129754989428796) (lf 4899282953)) (node (lf 8707709976289488437388) (lf 16912449564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 950362884595482632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 104463134605368) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 9298239969427482083368) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 950362886608748582) (lf 6510288921) (lf 6510288921)) (node (lf 16711983285) (lf 765703206855852070) (lf 16711983285) (lf 16711983285))) (node (node (lf 123158188531864) (lf 1008922877850550356) (lf 123158188531864) (lf 123158188531864)) (node (lf 138551351550132) (lf 9371846808334429126708) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714764496) (lf 936836692550746120) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1720444884832141422) (lf 6936768495413189017636) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 97318121824393) (lf 8265006119719660945432) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 138553498501216) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 8707601870102859120652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 1062942977796014122) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 11811618864) (lf 1335431)) (node (lf 128654337392778) (lf 819747494782369820) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560262138234951729288) (lf 8265096213702441074752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 855760899175546892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403045515) (lf 3441023) (lf 10403045515) (lf 10403045515)) (node (lf 925745) (lf 1080987063388209180) (lf 925745) (lf 925745)) (node (lf 16175079633) (lf 130856044839022) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 801728704534691860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 1135007172595253302) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161190) (lf 113261241024556) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679963) (lf 1062965522482430002) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 1062946279820984368) (lf 16712130791) (lf 16712130791))) (node (node (lf 99517145063557) (lf 92369177608216) (lf 99517145063557) (lf 99517145063557)) (node (lf 139650863194294) (lf 139650191573046) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990887) (lf 7674692286165279014920) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 11006312484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 1071954575231483954) (lf 2483200005)) (node (lf 59927477755949) (lf 1116987273641295900) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832771269) (lf 9371954905720602493000) (lf 14832771269) (lf 14832771269)) (node (lf 16040943819) (lf 96767761825840) (lf 16040943819) (lf 16040943819))) (node (node (lf 13825597578) (lf 100066497314844) (lf 13825597578) (lf 13825597578)) (node (lf 131954281685160) (lf 100066832859176) (lf 131954281685160) (lf 131954281685160)) (node (lf 974937) (lf 122607358967856) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 6936768486617095995412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307817394313) (lf 16643981347) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953542169) (lf 9372026947921477763116) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 14161526846) (lf 2056395) (lf 2056395)) (node (lf 16712016089) (lf 882809991307231294) (lf 16712016089) (lf 16712016089))) (node (node (lf 1035927981128999074) (lf 6715425574329711493144) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115624304816) (lf 109964048269376) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906709733) (lf 1071934786035892236) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 6936768496512700645414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 15570108472) (lf 10134560903)) (node (lf 97318390243469) (lf 954863182198259740) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551622) (lf 9372063005305799114848) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906726061) (lf 846770197963964458) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403111059) (lf 138549404860444) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 8265006128515753967656) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826967) (lf 122606552809508) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 104463537258516) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 954870336271843392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311917) (lf 139650057355316) (lf 68723839311917) (lf 68723839311917)) (node (lf 2072797) (lf 76974940848136) (lf 2072797) (lf 2072797)) (node (lf 1711436586065559612) (lf 6936723459416915230756) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 26940786647049) (lf 9371765728147973521432) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 123159127523406) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 846764700271607820) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 6567833617236861780010) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 107764890763326) (lf 110511187370119)) (node (lf 7449485351) (lf 954868679756480540) (lf 7449485351) (lf 7449485351)) (node (lf 5436465225) (lf 116009215295500) (lf 5436465225) (lf 5436465225)) (node (lf 8523735119) (lf 1044938477173276732) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108257235077) (lf 1008913530458210348) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685058213) (lf 9372080988917983051816) (lf 12685058213) (lf 12685058213)) (node (lf 15101272277) (lf 14161362986) (lf 15101272277) (lf 15101272277)) (node (lf 16980287669) (lf 855775199403425830) (lf 16980287669) (lf 16980287669))) (node (node (lf 352291) (lf 1144052856904466556) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 8855446060660679245876) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 6493992579054663139336) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544902529086) (lf 8707655926492527198244) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 128104984289445) (lf 7600959361861928157208) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135164195684672269221896) (lf 139654083887216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 6567806579146423091212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 103365502009386) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 8781496952580097933360) (lf 1597579)) (node (lf 26941055131661) (lf 1008898681950502940) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 8855446067257749012544) (lf 1695947) (lf 1695947)) (node (lf 8855486620552901755048) (lf 7674692288364302270476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 89620398440472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1117024657037197340) (lf 7583703085) (lf 7583703085)) (node (lf 1745107) (lf 950349691261059092) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1062937482922655764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 13423108168) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 136350985551916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388744587329562) (lf 127558314950712) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 17114783975) (lf 846774597218435122) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641602578041397330052) (lf 8264898033328603856920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010417) (lf 9298023804341949300790) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 8560145008904202862600) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8781496945983028166692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8781496953679609561138) (lf 10000343173)) (node (lf 59926403915789) (lf 864790088797028380) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513037) (lf 9372081006510169096264) (lf 15906513037) (lf 15906513037)) (node (lf 9224444023324234301610) (lf 127554087403624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435924489) (lf 1597468) (lf 5435924489) (lf 5435924489)) (node (lf 92487031301390908245950482) (lf 9371765736944066543656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 581655) (lf 122608298491966) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 801722101290909716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972861642219094152) (lf 16912449571) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279119897) (lf 8264961099116549947444) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 1071972723750453328) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 1062957274937262148) (lf 8389615731) (lf 8389615731))) (node (node (lf 1384489) (lf 7600869289869380583448) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 6124985642184786214924) (lf 1941733) (lf 1941733)) (node (lf 3440925) (lf 801731996895559718) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 8781505966376422457404) (lf 11208351879)) (node (lf 103915460010125) (lf 1144014369366392860) (lf 103915460010125) (lf 103915460010125)) (node (lf 1504262753983479878) (lf 9372081028500401651824) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16980517101) (lf 846773496498847792) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 9298086847040151207976) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002143725928598) (lf 1062965521542905892) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712097973) (lf 130851816718356) (lf 16712097973) (lf 16712097973))) (node (node (lf 19193643034) (lf 1080971125838446656) (lf 19193643034) (lf 19193643034)) (node (lf 68723570810909) (lf 8265006135112823734324) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 9530572808) (lf 1843297) (lf 1843297)) (node (lf 16980599021) (lf 6494019616045590200356) (lf 16980599021) (lf 16980599021))) (node (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 139651802185806) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 10738565132) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 8707655929791062081578) (lf 3211559) (lf 3211559)))) (node (node (node (lf 756688309476966532) (lf 3187075) (lf 130854635290686) (lf 756688309476966532)) (node (lf 7449600043) (lf 1144019866924613660) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192777) (lf 1062965519932293132) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 12751847486) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954846693886673028) (lf 878301994975412276) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 7600869300864496861228) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 122607358115888) (lf 15101272265) (lf 15101272265)) (node (lf 1135043461781291188) (lf 801734202898137130) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 1400995) (lf 819738698689249304) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 9372026952319524274228) (lf 532543) (lf 532543)) (node (lf 876647) (lf 7010510420318724866056) (lf 876647) (lf 876647)) (node (lf 140204310388927) (lf 7010564478907416199204) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1044931881915957412) (lf 8855364980474223640600) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455614661) (lf 7600959383852160712768) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 8707628891700623392780) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 114360618450986) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 7010564485504485965872) (lf 1106053)) (node (lf 1400875) (lf 9150666008041444212760) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9371846814931498893376) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 7010555458514021908492) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 900812294652502148) (lf 3441021) (lf 130857453863016) (lf 900812294652502148)) (node (lf 401453) (lf 1135017065582231580) (lf 401453) (lf 401453)) (node (lf 15101206735) (lf 14966587534) (lf 15101206735) (lf 15101206735)) (node (lf 1144046262788374758) (lf 1071986463216615532) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 204823) (lf 1080962877555081268) (lf 204823) (lf 204823)) (node (lf 34638307680295) (lf 9371756731943835041836) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711884953) (lf 1044951123838697520) (lf 16711884953) (lf 16711884953)) (node (lf 8523817079) (lf 1062942981286101034) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274414894044227608610) (lf 954846689523630104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 109963377180726) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 8560081958509419560968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 97867541135396) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3490127) (lf 114361021104176) (lf 872488965)) (node (lf 33538124898317) (lf 810742494416699420) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772246155) (lf 9298239982621621616704) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 10939990040) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751766697) (lf 1144052852273938460) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544200349672429731908) (lf 1062965520469164052) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13577312605488510992464) (lf 90169885884436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560988168) (lf 14227767363) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 8855337969871575646252) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 950367286131720252) (lf 1827027) (lf 1827027)) (node (lf 66528440295481) (lf 107762877497400) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 9150593966940080570422) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 87970460827660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 107763145932836) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 855787287454646328) (lf 13221601413)) (node (lf 130304007577771) (lf 1116991671687872540) (lf 130304007577771) (lf 130304007577771)) (node (lf 990906280788394124) (lf 9372062995410194464846) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13429788191944845590572) (lf 11007016996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 149538950479884) (lf 116559171977244) (lf 149538950479884) (lf 149538950479884)) (node (lf 1089971177462849698) (lf 123156577386536) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1777863) (lf 1826976) (lf 1777863) (lf 1777863)) (node (lf 1085498367919390896) (lf 855765297222058004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403070090) (lf 17046986878) (lf 10403070090) (lf 10403070090)) (node (lf 94298575369917379513745432) (lf 109963242962996) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6241820701) (lf 1071986467847127148) (lf 6241820701) (lf 6241820701)) (node (lf 16980599019) (lf 15570567272) (lf 16980599019) (lf 16980599019))) (node (node (lf 31339370061863) (lf 9371756720948718764056) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940559313576148996) (lf 116561655005256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 8707529812508821061644) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 1062940778772758566) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3457393) (lf 8560226102284798001212) (lf 1122313)) (node (lf 8707655931444491223180) (lf 15033171996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 1004399483054063624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 846774596010475570) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509573) (lf 810742501865848876) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996995749) (lf 9298167911833444024360) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385241) (lf 1004399485067329574) (lf 5973385241) (lf 5973385241)) (node (lf 16980582613) (lf 846766900637040676) (lf 16980582613) (lf 16980582613))) (node (node (lf 15033704600) (lf 1144019869408149568) (lf 15033704600) (lf 15033704600)) (node (lf 139101174472877) (lf 8265042163909842763828) (lf 139101174472877) (lf 139101174472877)) (node (lf 193520556769360) (lf 765699906710355976) (lf 193520556769360) (lf 193520556769360)) (node (lf 139104127525053) (lf 93469494558756) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 97318121824421) (lf 139648178307096) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 139652204838996) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 6936714439023520940044) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 8707664936990316838954) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 855780690384846896) (lf 1597573)) (node (lf 128654404575394) (lf 9372062965723380514840) (lf 128654404575394) (lf 128654404575394)) (node (lf 8560262142083443769540) (lf 9150512907644345892928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 6936777489418304241676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 1144027563506122780) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353743) (lf 14966439992) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144045712696983758) (lf 747685509006147604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 450583) (lf 13087719478) (lf 450583) (lf 450583)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 14161412144) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 846773497706807344) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413531813) (lf 1134990677302804504) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650863194294) (lf 131953610063926) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876163) (lf 855758700152291336) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 1044925280483213348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 846774590507515954) (lf 1409392645)) (node (lf 26941055082509) (lf 927836086473162780) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906463941) (lf 9372081002112122585152) (lf 15906463941) (lf 15906463941)) (node (lf 15906726091) (lf 129751768203276) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597698182) (lf 107213658325020) (lf 9597698182) (lf 9597698182)) (node (lf 105564995944616) (lf 8264952085320225423400) (lf 105564995944616) (lf 105564995944616)) (node (lf 14295802005) (lf 122606553661476) (lf 14295802005) (lf 14295802005)) (node (lf 132507192107241) (lf 93468420816916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954929289) (lf 16107044899) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524279136297) (lf 9150539918246993887276) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728715) (lf 1071972722408276028) (lf 1728715) (lf 1728715)) (node (lf 13872496543862660726840) (lf 1062952876890751036) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 127005875314855) (lf 8855211858086892765208) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691323553) (lf 9298276005921082507318) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 846754804666957836) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 765703199876530214) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1062953972912341048) (lf 1105927)) (node (lf 103915460059277) (lf 864791188308672540) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472298741900) (lf 9298240000213807661152) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507057873069) (lf 1071947980309643302) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 131952334995484) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 950356289404665892) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 7231970434992514236436) (lf 2056435) (lf 2056435))) (node (node (lf 10478164980977407000588) (lf 900827140743299136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738221977629) (lf 131953475846196) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980386013) (lf 639588122027458568) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 6494001601647080685604) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999399) (lf 8264961083723387158552) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369674949) (lf 138551887888456) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 765699906978791436) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 103365233573926) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 130854501072956) (lf 40134926082057)) (node (lf 3288686631) (lf 17046683676) (lf 3288686631) (lf 3288686631)) (node (lf 1712209) (lf 1044951121154342920) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 1163320) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170917) (lf 9372026945722454507560) (lf 12148170917) (lf 12148170917)) (node (lf 8120901705) (lf 1004417077253636134) (lf 8120901705) (lf 8120901705)) (node (lf 16711852213) (lf 792724804620124198) (lf 16711852213) (lf 16711852213))) (node (node (lf 123158188531864) (lf 1117015865977405536) (lf 123158188531864) (lf 123158188531864)) (node (lf 138551351550124) (lf 8855364995867386429492) (lf 138551351550124) (lf 138551351550124)) (node (lf 8302034753247350751392) (lf 1062937482117349384) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1720444884832141374) (lf 7010555471708161441828) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 128104984289447) (lf 9150449835259330035736) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 90169349013516) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 11408965674) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 7010609521500759752752) (lf 1597575)) (node (lf 1417261) (lf 11274616860) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 8855392024062220468288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 1062926485121597452) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 1117015860944044060) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353737) (lf 1728654) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 87970862792724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 116559775957036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007691) (lf 14161428530) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 1071953479075741744) (lf 16712130743) (lf 16712130743))) (node (node (lf 125906229469349) (lf 7084306412609045069848) (lf 125906229469349) (lf 125906229469349)) (node (lf 17047216310) (lf 7600923349557583544374) (lf 17047216310) (lf 17047216310)) (node (lf 1892547) (lf 8560136001704948105224) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 7010609514903689986084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 11945836594) (lf 4630683653)) (node (lf 59926672416781) (lf 1144008871808172060) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906513093) (lf 9298239987019668127816) (lf 15906513093) (lf 15906513093)) (node (lf 16040943787) (lf 10738581560) (lf 16040943787) (lf 16040943787))) (node (node (lf 13825597574) (lf 107214597963804) (lf 13825597574) (lf 13825597574)) (node (lf 1080969475564863656) (lf 7084369471799921393704) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729111) (lf 116010423418930) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 7010555462912068419604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 720660063086346376) (lf 16644333688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023605) (lf 9372062976718496792620) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 14966833214) (lf 1663131) (lf 1663131)) (node (lf 136905708339416) (lf 936853186835775550) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1035920284480454790) (lf 98966247473176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115624304800) (lf 113262583201856) (lf 106115624304800) (lf 106115624304800)) (node (lf 1908965) (lf 9530605580) (lf 1908965) (lf 1908965)) (node (lf 3522841) (lf 7010555472807673069606) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 15838576696) (lf 11208302727)) (node (lf 130304007577765) (lf 1008906378532012060) (lf 130304007577765) (lf 130304007577765)) (node (lf 1504246261309063238) (lf 9372081019704308629600) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 139104396091621) (lf 1044928581568626730) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 138551552344092) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834789) (lf 8855301938875533361192) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023623) (lf 950362886474530852) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 107762072190996) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020038557708) (lf 1008911880586788928) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 68723839311901) (lf 7379562419573154644020) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 87970460794888) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 7010510435711887654948) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727649128485) (lf 105563317338136) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 131955220676686) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 882793497290637324) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 792726996664057898) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 8560226103384309628990) (lf 110512261111943)) (node (lf 7449600049) (lf 1008911876090232860) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192783) (lf 122606285062156) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 1062952875682791484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136316053) (lf 1080958479508570156) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058197) (lf 6715425585324827770924) (lf 12685058197) (lf 12685058197)) (node (lf 14564368585) (lf 14966669354) (lf 14564368585) (lf 14564368585)) (node (lf 15369674933) (lf 1062940782262845478) (lf 15369674933) (lf 15369674933))) (node (node (lf 417827) (lf 756688302966538264) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 9298167918430513791028) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 8560027915313891016712) (lf 843877) (lf 843877)) (node (lf 140204578889967) (lf 96768029491236) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104447385737) (lf 8265042148516679974936) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 138555109113976) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751456828358694338600) (lf 765688906225369100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506487) (lf 8707718980185845383210) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 103365904662576) (lf 1335443)) (node (lf 59926672416811) (lf 1080956277062172700) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925323) (lf 9150593972437638709312) (lf 1925323) (lf 1925323)) (node (lf 9150634525732254580904) (lf 8707709956493916209164) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 107212584484888) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 1135039055815114780) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 950350790772703252) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 10738630676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759285257) (lf 13423370312) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 138550008840236) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 129756532932664) (lf 1810643) (lf 1810643)) (node (lf 17114783927) (lf 1062947379332612146) (lf 17114783927) (lf 17114783927))) (node (node (lf 8412526040113757855906) (lf 8855193843688383250456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779568176) (lf 9371810780636921724982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 104462731952136) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 103365099356196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 103366038880306) (lf 11074084997)) (node (lf 59927477723149) (lf 900818886352863260) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611397) (lf 9371954909019137376334) (lf 15906611397) (lf 15906611397)) (node (lf 1941613) (lf 1310862) (lf 1941613) (lf 1941613))) (node (node (lf 5436219405) (lf 105564055535644) (lf 5436219405) (lf 5436219405)) (node (lf 11289920812058490978322) (lf 105564391079976) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974871) (lf 116011631378500) (lf 974871) (lf 974871)) (node (lf 132507057660081) (lf 7010564470111323176980) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972865490711134344) (lf 16912769148) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35737953443865) (lf 9150404814656219037748) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321749) (lf 1071979320820219984) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 1044949473497514064) (lf 8389615723) (lf 8389615723))) (node (node (lf 26940786663461) (lf 8264952076524132401176) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 136352327729216) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 8560090982201348735014) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 104466221613116) (lf 13355835527)) (node (lf 130304812884133) (lf 12885426204) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967755) (lf 9372081032898448162936) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 855780695753605168) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190509587) (lf 13087604776) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538930286613) (lf 9371873823335123632168) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 1071972720797663268) (lf 1777753) (lf 1777753)) (node (lf 16980533461) (lf 765702107344224292) (lf 16980533461) (lf 16980533461))) (node (node (lf 19193643030) (lf 1116998271643877440) (lf 19193643030) (lf 19193643030)) (node (lf 68723570745373) (lf 8855301945472603127860) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401323098192) (lf 720657313366704136) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16980598973) (lf 6567806592340562624548) (lf 16980598973) (lf 16980598973))) (node (node (lf 31339370061833) (lf 123155503644696) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503843527) (lf 123159530176596) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 6272631652368769122316) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 96768432144426) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900803497552822404) (lf 3219847) (lf 129755526299716) (lf 900803497552822404)) (node (lf 7449600039) (lf 927851479636181020) (lf 7449600039) (lf 7449600039)) (node (lf 6510223433) (lf 14161117196) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 1071971070053826640) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087250813074) (lf 12080930868) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930803) (lf 7822230229749414133804) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711950553) (lf 950362887279837232) (lf 16711950553) (lf 16711950553)) (node (lf 1117025763797401780) (lf 93469226237994) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 1466531) (lf 10200776728) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 9298276004821570879540) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183)) (node (lf 1148555360443678942) (lf 7674647265562168016932) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8560081976655523119240) (lf 9298086838244058185752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 93467883945996) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178813) (lf 127554758180906) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 1138821) (lf 3473729) (lf 8707664940288851722288) (lf 1138821)) (node (lf 10994736873683535806474) (lf 9298239960631389061144) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 7822347334334842257472) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 7674638245168773726220) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3473789) (lf 130857722298476) (lf 1138699)) (node (lf 7583703085) (lf 1144024264971190300) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 116009483747364) (lf 16174948559) (lf 16174948559)) (node (lf 1080995317913796814) (lf 15838855276) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691192343) (lf 1135006073083625524) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 100067101294636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9150593986187708924056) (lf 1044957720908464176) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8121147447) (lf 11409817642) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 1008889885857382424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1040447) (lf 113261912113206) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 96766150443016) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 846766893926121508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 127555160834096) (lf 1409359877)) (node (lf 59927477723179) (lf 819749693805658140) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027415749) (lf 9372026958916594040896) (lf 14027415749) (lf 14027415749)) (node (lf 7315742763) (lf 8707800028486463782924) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 13087473688) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833321) (lf 94569274638376) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762089264516544363790356) (lf 1071972719723921428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 7010510426915794632724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573028832560971784) (lf 14228676692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 9150485875051465343020) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 950373883201585212) (lf 1827019) (lf 1827019)) (node (lf 1693419988264484952) (lf 129753110380600) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3691323431) (lf 6715389545532692463640) (lf 3691323431) (lf 3691323431)) (node (lf 1441187618913452080) (lf 9298167919530025418806) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 738668413609869324) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 114360215797796) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1044938474622779448) (lf 11074183301)) (node (lf 103915460059301) (lf 1135006070465789980) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963874826322060) (lf 9372081009808703979598) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13429788193594314358828) (lf 846767998940708902) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 149538950479880) (lf 116561319460892) (lf 149538950479880) (lf 149538950479880)) (node (lf 8929043885775664726162) (lf 131952670539816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023641) (lf 950350791846445092) (lf 2023641) (lf 2023641)) (node (lf 1085498367650955440) (lf 936830091722686484) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 33537050976269) (lf 17046683715) (lf 33537050976269) (lf 33537050976269)) (node (lf 94300641436780481776877592) (lf 113261777895476) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 8389369885) (lf 15839420524) (lf 8389369885) (lf 8389369885)) (node (lf 17114816755) (lf 1071986464424575084) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786663433) (lf 100065759117336) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 123158724870216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 11140530214) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751668233) (lf 3482023) (lf 114361826410556) (lf 2751668233)) (node (lf 8707709976289488486540) (lf 16107044892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 116007603994632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 855781795265232946) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 878300894926897196) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 9371954888128416448552) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288969) (lf 116009617260582) (lf 6510288969) (lf 6510288969)) (node (lf 16980582581) (lf 1062939682751217700) (lf 16980582581) (lf 16980582581))) (node (node (lf 123158188531864) (lf 1144021520621748288) (lf 123158188531864) (lf 123158188531864)) (node (lf 139100905971885) (lf 8855337974269622157364) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890896033) (lf 87970057486344) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548160517701820) (lf 6567833613938326896676) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 92919941079177) (lf 7600923333064909127704) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 131956428636256) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 7010501415318493364236) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162419) (lf 97867943788586) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1044931877552980016) (lf 1138823)) (node (lf 1053936882281627786) (lf 9372080980121890029592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 9298086860234290741312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 8707664920497642422284) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 532529) (lf 1080980466318344220) (lf 532529) (lf 532529)) (node (lf 15101206729) (lf 116011094360124) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 765699907515662356) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 864791194952532022) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 105564659515436) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 14966718512) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 936845490254381104) (lf 16712130803) (lf 16712130803))) (node (node (lf 95119098552453) (lf 1143997876691763224) (lf 95119098552453) (lf 95119098552453)) (node (lf 139650863194294) (lf 136351656640566) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876131) (lf 9127264264) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 1062939679261130788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 936846584397103154) (lf 2483134469)) (node (lf 59926672416805) (lf 954857684640038940) (lf 59926672416805) (lf 59926672416805)) (node (lf 13624713357) (lf 9150512912042392404040) (lf 13624713357) (lf 13624713357)) (node (lf 15906726059) (lf 765693310043242516) (lf 15906726059) (lf 15906726059))) (node (node (lf 113259295359110) (lf 98966985670684) (lf 113259295359110) (lf 113259295359110)) (node (lf 131953275011240) (lf 8855247895680004816936) (lf 131953275011240) (lf 131953275011240)) (node (lf 8117540287063797563540) (lf 122606956314666) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 6567833605142233874452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954912905) (lf 16107462768) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136281) (lf 9150593961442522431532) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056403) (lf 14161510460) (lf 2056403) (lf 2056403)) (node (lf 1693419987324829752) (lf 1071960076145508412) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 127005875298439) (lf 9150359763266782461976) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115557105825) (lf 9372062982216054931510) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693605) (lf 936826797214531596) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 93469628776486) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 12751192120) (lf 2617319431)) (node (lf 130303739125901) (lf 900819985864507420) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 9372026976508780085344) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 11141234726) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403094675) (lf 131954482479132) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 7379562412976084877352) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728663) (lf 1004399484933111844) (lf 1728663) (lf 1728663)) (node (lf 1990835) (lf 8560136008302017871892) (lf 1990835) (lf 1990835))) (node (node (lf 10478164998020038606868) (lf 927847087293972544) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723839311925) (lf 136351522422836) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810645) (lf 720652915320127496) (lf 1810645) (lf 1810645)) (node (lf 1711436586065690716) (lf 6567788577942053109796) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 57727112241161) (lf 9150404799263056248856) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295801989) (lf 139651399532616) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 792721504743063564) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 104464745218086) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 7674728344649111994430) (lf 79791760605869319544422404)) (node (lf 4228259883) (lf 900825483422728220) (lf 4228259883) (lf 4228259883)) (node (lf 53331750412361) (lf 1062965519663857672) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523751535) (lf 855787292823371836) (lf 8523751535) (lf 8523751535))) (node (node (lf 117108257235091) (lf 900814494413422636) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170901) (lf 9298275998224501112872) (lf 12148170901) (lf 12148170901)) (node (lf 5973286937) (lf 1062965521677123622) (lf 5973286937) (lf 5973286937)) (node (lf 16980418773) (lf 91270202982438) (lf 16980418773) (lf 16980418773))) (node (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 138551150149804) (lf 9298086853637220974644) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976714764448) (lf 10738532360) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1720444884832075838) (lf 7674638258362913259556) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 128104447402121) (lf 9298023787849274884120) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 136355548954736) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 91268860657676) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522869) (lf 7010609518202224869418) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 8560136023695180660784) (lf 1204363)) (node (lf 26941055131685) (lf 864783491727163420) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 9298113881832055013440) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 9395699724) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 4362477613) (lf 1135030259721961500) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898670280) (lf 1826958) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913489) (lf 846764700808478740) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 12886237248) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 123156845821996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 614427) (lf 116011093688376) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 11812470832) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413499013) (lf 7379454317788934766616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 103363220307976) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 8560136017098110894116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7010609522600271380530) (lf 4630814725)) (node (lf 33538124849165) (lf 819754091852234780) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027366541) (lf 9372026963314640552008) (lf 14027366541) (lf 14027366541)) (node (lf 16846250155) (lf 104464343220286) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259295359110) (lf 286748) (lf 113259295359110) (lf 113259295359110)) (node (lf 11289650596080848748562) (lf 9150404808059149271080) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 680007) (lf 14161281080) (lf 680007) (lf 680007)) (node (lf 132507191877809) (lf 8707655917696434176020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969714099905612644488) (lf 16643981379) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638497305) (lf 100067638165556) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056347) (lf 1062965523690389572) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 1062953976402378814) (lf 2056315) (lf 2056315))) (node (node (lf 8486322021408760414342) (lf 7084360455804573614104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624206496) (lf 116561118134336) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241477) (lf 720657313635139596) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 8560081975002093977638) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 8560145037491505184828) (lf 13355786375)) (node (lf 103915728511117) (lf 1116992771199516700) (lf 103915728511117) (lf 103915728511117)) (node (lf 1504262754050629706) (lf 9298276037806919712880) (lf 1504262754050629706) (lf 1504262754050629706)) (node (lf 16175177957) (lf 11409670186) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 139648916504604) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 9150449844055423057960) (lf 33538661834773) (lf 33538661834773)) (node (lf 1630359) (lf 1044951123033391140) (lf 1630359) (lf 1630359)) (node (lf 16980582643) (lf 114359142055956) (lf 16980582643) (lf 16980582643))) (node (node (lf 19193348118) (lf 1008913531800387648) (lf 19193348118) (lf 19193348118)) (node (lf 33538661785629) (lf 7600923348458071916596) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 792711608869978120) (lf 1827023) (lf 1827023)) (node (lf 14020088513050138345532) (lf 8560036937906308562980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31338833158153) (lf 109961363914776) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 136353267253326) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1044923083876270092) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 6936768498711723900970) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325701) (lf 3506553) (lf 127556100358206) (lf 92919001325701)) (node (lf 4228210727) (lf 1080969471201902620) (lf 4228210727) (lf 4228210727)) (node (lf 6510223439) (lf 950356287794053132) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090831) (lf 1071960074937548860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283269) (lf 1116987276527599660) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148056213) (lf 98967589650476) (lf 12148056213) (lf 12148056213)) (node (lf 16711885013) (lf 950357389721616432) (lf 16711885013) (lf 16711885013)) (node (lf 1135043461781422292) (lf 11141382182) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1351843) (lf 774702701744455704) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 9371954894725486215220) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645)) (node (lf 140204578889919) (lf 801730897383931940) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 128104984289417) (lf 8855337958876459368472) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 139654620758136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 6936741460621285212172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522871) (lf 104465013653546) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 8707718983484380266544) (lf 1597587)) (node (lf 33538124898341) (lf 1116985074618007580) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663115) (lf 9298167925027583557696) (lf 1663115) (lf 1663115)) (node (lf 9150666052579047833768) (lf 103363488743436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1946263563) (lf 774708756306296856) (lf 1946263563) (lf 1946263563)) (node (lf 62126769446953) (lf 1144046255204073500) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990867) (lf 116008409301012) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 6493992585651732906004) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330428896601853558792) (lf 13826023502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813353) (lf 139649520484396) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 130856044576824) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 11946688562) (lf 16577781943) (lf 16577781943))) (node (node (lf 8412490009117514285188) (lf 9150341748868272947224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 8265042165009354391606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 8707718976887310499876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 8560145031993947045938) (lf 13221568645)) (node (lf 97318390292645) (lf 927840484519739420) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906414733) (lf 9150666037728258162766) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930605) (lf 846766899429081124) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436219401) (lf 107215269134364) (lf 5436219401) (lf 5436219401)) (node (lf 100617462112403) (lf 109962437656616) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104419557378146326) (lf 127557510103144) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132506789224625) (lf 7674647256766074994708) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972865490711117960) (lf 16912449603) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 66524816023593) (lf 9297978767246163886132) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 1062977069569114216) (lf 8389402717) (lf 8389402717)) (node (lf 8523833451) (lf 13959954512) (lf 8523833451) (lf 8523833451))) (node (node (lf 31338833174565) (lf 8855247886883911794712) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 6493920523659648335884) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 846767993437749286) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 7674728343549600366652) (lf 11208417415)) (node (lf 130303739076749) (lf 13422362652) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967751) (lf 116008007303176) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 936845489046421552) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004497941) (lf 878307491728326696) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 8855392010868080934952) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 14161313828) (lf 6510288981) (lf 6510288981)) (node (lf 16980533429) (lf 792723705108496420) (lf 16980533429) (lf 16980533429))) (node (node (lf 157234323734550) (lf 1116999922857476160) (lf 157234323734550) (lf 157234323734550)) (node (lf 11658900736126696718380) (lf 9150449850652492824628) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1585320401323098192) (lf 666607515399782408) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 139105067180221) (lf 6936741473815424745508) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57728186064937) (lf 131951596797976) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165191) (lf 131955623329876) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 6493992581253686394892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 801734195918815274) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812293645844612) (lf 3375485) (lf 127557308317776) (lf 900812293645844612)) (node (lf 1360147564766560294) (lf 1008916274136809500) (lf 1360147564766560294) (lf 1360147564766560294)) (node (lf 7583965257) (lf 14966423564) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 13959807056) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087049461892) (lf 13087703092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 8264952087519248678956) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 950367285326413872) (lf 15101272217) (lf 15101272217)) (node (lf 1135040162306883764) (lf 846770199171924010) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 1351717) (lf 864774695634042904) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 9372062981116543303732) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 91268592222216) (lf 942187) (lf 942187)) (node (lf 1148555360443547838) (lf 8560090981101837107236) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1044928033423917192) (lf 9371873814539030609944) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035271) (lf 8855337980866691924032) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 6567833600744187363340) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 129753781469226) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p40020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7e447839ea3a70de48e991dea317462c446439f90020e7a917c67d08c547ee8fd87c2a45b1184343522b8e921d1c2d252298f9647b41d1522788361112912c53f100220f443f83a30ac61a843aa5223901246640ad52218b6619a290fc09d02a1487614883a6a437211c422521981a20b0a90bc7b90f5d48560a1810523020562042d0ab0245020e04180050109484e14783a2a343180c8d05211864e0e9289bc5cd0b6644da907c66b0d51483625a8560a41740f47ce82d12095482636d86eb0b49481e14883a4a4031c442ac86d70dc61d04900520581c2469e24c91a6a4070d3c79852018efa47fe33a86790b4947f62828138a3f7223c41e51f98ac220f444787c3111a46b28fbc505233d46be2a391aea3eb211c3df814ea367139424c91b28fef20343fb51f3a12a47c61d091ef908a47b64238808a3bb14f48ee51eb8a02183c39a51b5a36a20aa8f4c739212a47648f3c83d23cb223c44651b9893246e28f1c60f0d9147862a9865b0ecd477e38683790ed9477607191baa3b720f484a51d98e1a0e143b651af86fe46ba8ebc4eb0ac147563b691d3911a223c40083a0a3a319bc3b751cf86fe473629f9185236e22042598883107e15828d4c5552351472e14883a2a3930f5c20a51c7a1821d4a8e2c8831101470e442882d09514706418884711121d4a40cc82b110620628dfd0c1212920b6439882ca37b15148ddc49909be46e625490cd212946de39c91850eda22048dac883112146ce2548123236320ac44187aea35f1ce48c2888111061f1444891ada17205628d5c82b11061f128d4c4fd232d469e254882d10e61eec0a751a58b9a1df28d1c7530ac243068608880a3431c442ac85f70b4a1d2433a877ca33f044c09c519d89361ba486985a4a3371b5c37185a4a333211c3e547b991061ee28cbc54d0add46563959193908a211c43b519186ee198c8c7c3a1231b1f0c8c5c88f10014626089871d0629461e2ac87110efd461639c8752a307050c3319181829e45fe3e1888f0f6d10962128538a1f3155487c4187806e061a8bec54f079212ba8bdc34109e204928bcc08f21f945de2ee85db09b545d631a8684a2e716642ce80d7059145c62ce859100aa06d28b7c87722db211c3d9516b811e02aa8b4c7e70f9d459e2e084ad0e0109362da8618842305ec047824d0421093e317808f049e0842899c5d3226545968a58260a2c717643425161812e14e28afc50109b54576317820ca2b7136409d51598d7616cc2e981ed0c3145460be9150a2af170437c51558ba607b488c50df898a131c86f51538b9a1a128a8c0d105de44028a7c095041d0f1e1dd83c6902b20ec40a514d8fb21f3a8a5c431088214e28a4c3d90829451e02080f8a28b189c3225143848608428a0c3db004144fe04480a4a27b13d426d513b8b6a186a89cc049095a03fa89bc6ad0c3521464358850a26b18a4334513380b606e2898c5990d091e1e3c38002a25f16fc334512d8d3217c2895c6370a7144a6435885aa24f1d943af908a85e305dc02382f10345449621e842d0a711f9e43d87e6a24704943cac7950f69448629984489097161442b887b1095017602e84daa23f018426d511d8b9a186a88dc1770086096c0cd511980b606d287fc01101fd217e0bb90fe8f231e4442f47d990f61f62316c177009617140d0462b8c5618b429c51178b4a00840d785a500421c7c08b8318a1f705dc87d511183ca05dc88a819f0b0e16248885115800a001c0da8591041d1fae317820e856f032c15b478b8f161faa889c3bd009617141e847df90f61f7a888c1b5001e083a226c4c90631111e226851f088d1e7e41d879ea21f1e74886c86b1025442e0bb804b0b8a067a884c85b0fa321ac3e851078b5e00cc0c551058c720264108510381a2440636782c8a1ff170c36782c90012068a87ec635041d43ee16182c50012162c0d150f98a9213cc2b650f78f4243d644787c2816b173484f40b38166003c05a50f38d9e0bb437e50f1867e0ca41a08990a1df0cb41a189c8a1db08040fc85b90c2d43ae04c8538a1d31b3c2da86f6a1cf02543178212a1cb1764314868ca1c71c1439683a521c321c44398804a1bf15542b4877d0a66118a310c8671039187e31085870c3d43762aa849b09e6136a6bac1c9037a35d286dc55509fa15ba86cc555090a106c23244698aae11a286bc08f048602aa86ac6350d0d1b4631b820e8d07434c341441789b614e436885a50e921c82208c417098a1042869c6330c6214e2868c5030275433e281813ca19b20fc865c8831055432641688730f75431e2a0814d218b157c861c7b92183220c41f50bf82ee05e40ff48258ab2136c3bb85388f271e4c41250bd89f6155424490b50a3e15aa85dc0f5027542e625e876ca16f155c1eb841b09061192234c3d708d142d61eb855509121192859c555091e152c2b550b18836110a857c6d505911a2e31a82128d131a2c2c88688a15b0494855c7c3111e1eb2854c71d0721429e282813ca14b1db4851c7cb108e225a09fc71f0b4904d609f84c90269428604b8210a13f16d430b509d8c9e425e33085a48cc7050c84b46518ca2198c2d2509b89aa131c03c8412a13313c4197872aa12f0ddc849509589be14f42b05093821a0562848c481211f13ac2b2508d89d61572845c08d012214e2844c16f030d) (q (ReplayFast.packedGroup 6 0x21960828158900f4c4c3a0855916362c644d48b170bd60a7c278854d10ca2014403887308da21c43d8856b0e5a13cc25e926f1629219647688eb0e8215641d383a506960d341b9876715ee1dfc3c086df0de218a493f48078ab22014403887310ce21c4432872d0d521c0c335877ca4fb2c948718741111e2c3c553933d230e0dcc4d4833d163226a414f927c964b223c5878b250a0a13fc99f8b16a54f11ec354524b82ee492a592d0e3164a2c3c55387410dca461c1b98b150a8a4a9c58b86e702862bdc1a692fb2166138458852a7a12a21144238809254e4b12986c5eb26192c96587888f267e2c6c58b82b521662c9299fcaa7267b4cf419f8b1aa67b2c6c58c84e924ca17ac422933b908e21dc397533981b6047a99bd18b0749438e4478b0f21c62a9c58c829f056a1b9c809833115ed438e4478b0f154e2c6c58c8b1f067e0a7c2f582b521c60da457b834d2039438e3798b1509c60dfc871533590020e8a999c7450e86169240dc87310354cc691d811e8f8719543e1488f911e2c3c55386e706d24c9c57b833120954ba637392e8a3db03843728b148f971f2c8f6839ca64f0d34962c6e715ed223e5538b0f111e4b143a084c709861df447588ed0e824cc2962d2c509f6140c27a93268f8320343e05327a62626a458b8b1501c24254420932190e61ec4985c067023d4b1696293212626137458d8b1f13522c4458b870500da17bc279872d162a21dc07088470f66047a962c4ff26422c5a928d30b0249223e5878aa724a24c9c447932b162d223e4478b1a8f8719242d2439f8f860a241cf488f8e82499441e888f0f860cfc2ac8663160e1c74962877ea64f2a9c993932b8a9a49e2993cb1b162e0cfc9328845108e20249678b1ea4a34cac2ac93270a9a4942993caa7161e4c9c58b5331a3c20da4997c6df265b1bc48ff532b96222a9c5878b1b163e0cfc2f784ed06fe0a7487153298aaa465a993d3210e822c44273855916360cfc93285ef107a211444788470f8621dc3968703097a1dfc992c3732647050c0ac5321a6422c423f4c86b0fd14c862738b1b163e0cfc93285ef0e0a4c7e8c9872ca34f151427091a6a3f347e425a931d89664a7a98dc7150e694c0e0359302a6330cb498bc7070e593bb614581a71dd9129e24c84a6a62b15540b1856ea6270cfc19e89aea62303848d9530f80d60322986c3a51002201444788730f8621c40ac930b897a1cb2984c7b910051fce3e388730fe64b1a983c62925014c1619f83a4964b2a9c19f829d0c3e4c1459285ef201d4c162f59026a6074b5c063881b10e61e92980c3d507ed1f9643387e504fd4bfe40f87a0a5fb1cd42e884daa5f7039c8d3483b81ce053a3c6c00310761e3297cc54102864902953c331254d43f60bd90fc8b6716cc2d252f7820a048a97ac06702494b161b992c4a5e7036c0a752f1870a424a977c1e31aed12a624c80db095148be1eb922ea5db1ee43d14831908e20c2975c61f1e891ea640687a8a5d30cf419889a4903f223c40f52e7807601ea972c03901554b8638292e08fd705ec3f541278f4a031a08fc127096a047a3dac7b508ae203441352e387064b1a970c66f0d521dc48f28862a5bf1464285814ea5bb48e440252db896a12cc18352d98932138c0738545095145f624d917ca5af17bc276806b07aa11cc1fb52d590924aa640583a6a3df49948f792a8a58b0a2496252d38d524b464338864a59f0a241be83a4a59b20041d252cb89ca49ba93ed27d24893ed61458fb4a593154c3b352c3867e4b0a963c1a7060d11a62458468a58b49f493252c385120e92960c895257f219c3f252bd81c2053a440c72b06270c4c44052bb851e4ae691183a2a56f151c06f924f242e048a95ad2890e554ace39c92aea563126407084a8a55f0d6c94352ad883614e2955c6dd0b494aa619a92a7869a0e82930c53f0e724982415c54310554a9607392a38a8a469a189c88310dd0c4618884d906254a863df8847111120ae39c87050932138c4155255a4aa1c9a94fd0a502b14a7638e9272a537044c94cc4f9027149ce2ac9272a52f126425452958a8e13c4902529382b24a468c683a4a51b1554946528f88c202ca946c4ff0add4a2e8c583a2905712a441588311106211c437889111121c9c3b586910e9d4a26865886ea36f1c148db528789d24a1629f91a28fe3223c3f85283a3ca21b241ac88f106a12fa940c71724ff1c6c2d2527da3de0e9293dc51923b149e62aa849509f615aa93bc2d51dc5202e406880aa4eb2254411c867104549ce3a0877ea4e301a4092526d828649b2937c0e1024549261c29248a4db15042b0926b907a49a644787c324cf0e04849526589d2498e2a08560a4c31db48f38560a4bf13b492ec5e90e59496e1c391d08abb139c23d855ca4b3174c30d5257a116008292ac4b907ed494e2a59251892615aa927c0df06b6053a926c0690241492e2dc819ca4931ce491ad2352125491e273847d0abd49162a091d6a41b2004404888f108e1f0c422920d02b122361bf866f05220e8c400888f0f8622340ac84bd0ee1490e33786a8a483475c082884902b21f3640687cca47f21cc3f9523d8a8213ac8eb81232477210491cc8730f6148de389870f0b4948d685191d8a31f463c0ac5233910622043aa52319002202444788470f8621140ac850d0ac1) (ReplayFast.packedGroup 6 0x157a425c84b0c8950863a0941f8e221df2a0ec4c509ae04eaa0dc70d26fd506630585a4a4ab206c40b9254a82f141409d470187aa1c02874d0e905f150564118842a82712ec22a54118cda503e22c84570976503628b8156a8170dcc3bf519d89e64672a04c05503f5501e27d84950ae550163dc814ca807152c86d53cf89ea154432d849122fa0f249e752cb820e0cbc96547b5820a1ed409154018b9a1a1a9ffc06924a94ff622992750ed54fee082812127f348e49a453f7a1964a5a9fac3d527e64d228d8d1b1252d4fce40d83f6a7e3038c8d893ef8a86038c94b53ed8a66112a9f5c03f00f94fa604e844aa7cf014403e53d78e0a4f5a9f2c07d27c7004407c53e190461f229efd3330a714dc627580e326e14f7639c876aa7b70cec09193d9897a1caa9ebc66d0ed54f56299844927a7110c02283d0a7a315342b553cf8886111c20f93cd808202aa9e5c41d0b494ad695a92d8a79314543b553c78a321db29e2d0f523ca49ee93d92f0a78718942d385f32783190c9dfc837109d4ef639c93bb8e0a1daa852c387214a05728b7d3a522de4c5a9dcc03b00f94ede00b80f8a76b00e422253b38b6a427c9d8c5930ded4ebe04a90fca6931f1c4109348a7374e948b79098a3b30e149cd91d8a75b18f435353ab8e0a1db29d4c6730ee14c5e19793169cfb19c473e53a7883e11129d2c107065e04929d1c70524c14e861ea8454a4ab17a492a539f8526031a9cec5bb0cd1440e08b9102a737225c8cc815ca73313f42b55397870e4be29cac1050286055a9c9c7390e9d4e4629e9095219a12929c7c5410ac2050c9c6c83d271743d40ab5389a2fe055a9c3c1a503f94e1622c92750edd1e4e3c98868a707047479453818e0a4dfe39c876ca6fb0d6c9bdd2df0ea54de64428752a6ef106c23153758a9a15c2380c67108b11bee380858b0df54dce27e8572a6e314f49b7c55f26db433494b536b90320fca9b4c5d903714d9e3e89088a6cb1d043c053638cde1dc241ac71d0efd0f9e1f38834a36346c409043f187e21c9a9b0c54909e615aa9afc81726b14d7602585c503454d6e8c9856487e312e41f853598bd21cba9abc83d0ac94d1633e93038e821df2971d3210ef9493e3dc8870a45f135439a52058a9615aa8ddc73924b546be1eb840ca33b15242b7515d86564d128a1c03b007e12ba88ac117220f015c26d5103822a0082877c6d9233942ee28288449aeb11cc98148838a8a481243ec70d25c521ee29e91ba90e70d548d748718a8e493a435c48b245d061e2d8818690cf05e48ae486182f6457242cc17b2285215619f90ee909b071c6ba42b785ce440a0bac175056d211e0bd9114907305bc883480d89f242ea15dc17505750ae60ba82b8857b05d415e420782e6081a1e2c3bb078906160b78184831705bc0c544a5893212920c4c16f0311060e0b781828fdf20343f747bf908e1efa3c4c86b0f11204643e8810906f21f442c47a790ce1e9a25fc873097d205e43988708a37220c28d47ff8ffe21523fdc7ff102d1e3e43087fa8f0f21ec3c34585909a161228dc8390a3512fe41b84be80071e3c00147898f12000a0d4c5cb02e305c40d45355841a16641059353802e0b2284cc707213146962ac91a4a637141498d521982fa48628cbc559232d44ce0bc9132a29f05ec8a7511982f244628bcc17b22f1439e0bd90e6a1e7170c879510182fa440242fc2ed10bd4d4617690fa8da305ec36850af82fa42ba345c17b0d15068e0bb81a2834305dc0d043d1877a0f42850c17b2141036625080d8833b05dc0ce419f82ee067a0cdc177033506de0bc81b6837305e40dc420b82f6082a2b8c5550ae115be2aa856e8adb15542b6456b8aaa15aa0dac179036906ce0bc81b2836305e40d844af893612ba232c55708c915ce2aa857287c70efc1f1421382f6084a106c17b0419083e0bd820e88cf155c23344638aae118a235c55708d51e162ac87848efb15643be47818ab21e02164c17d05910b2e0be82ca858f05f416342c382fa0b0a162c17d05894d3e08990a68eff15643bf47838ab21e0a962c4fb25894d363a09186a53b0e2494e424f82f6093a8aac17922a944160bd9104a22308fc88850b389f642ca09bc10f026d4d2e1ec84daa693055c9a3c51708a94d16083934389d6049491d908ca68313ac8919094a67f106c2245123a2462122941d2830e554cf601c807aa67714fc3d8481d8a7e1ce4382881ca64f041c18351a58e364692990c6ef0dba47fa1fac5ef07e919263249280a627155c1eb84daa5f7100426d52e98832027422452c58aaa152c247856ca2530a8435448138c8644a4409527f828649228e1c4990a8e0d6c8e1527d90622222929c55524a549be2dc861aa3db044c09d51c38ea6039c8e148458e221cd436d91a08f63475c4228841108e21cc43b87b123d90fd603684f106860fd425e87b3824a4cec3d9525189e2151c95851ed89e20d0c03685ef24a1438e2a3835b25f522060a19266903b13a444043f5893613c41a185ef21c61cb425d887510ee219c423881d0f660fd408f83c301b612ba871c4f1068601b42f78b25824a45bc39648ed8836152c2428442910322043a9488f81ea4a6a403c88f21c61d04403918706e62c945878aa716320a7c97489a923da4c9c1ce93211009201e93e8b2521c6223c5878807154d))) (q (ReplayFast.packedGroup 6 0x2d3aacbc34b09b2131c09c80db2b262e3aacac1f10335564e53485412b23050ca1e958fa4d21edaac5d58b2b1e401c10b8f80ab1f08741118f66ab1b005c07f558b9fca3f4c1178f5cab13422c97180aaab0f561c19d832f166d561e4da8323138d561627192a4ab074a741b186d31e3d560600e801f250155fe2df819caafb010407f557b8016003494054298bb250a20aac0a3162d052e0a5850d02a955e62748560aaef115c284855eaaeb1e043c1871b245555ce30994f8aae313ac23e80690aca48ec9d2556f8d921184361556d808e012c257556b8b2a166c343555d8b1e168437c54ff890e5572a71c10d0e0e13a41c294ff296f52dc2b046498c921d9a9adc49129c54976274847b26b64972ab4d2d10d4d559e1ae8150a80b1f2441187c707aa12fc2878454a2df50143e2412389e2048a36ac4f122dd114e28a84528ca319443b346d3858a1b54369877ea92f0e14a4b92f0aacb4ccca295563a2ee06e28bec4f522f94b8e0208045095d19263a0864925c555869408782aa1f010ca87555f811602c2aaec67d08361b1c23185fb0c0e1354a44534388fa4d0aaadc7ff0fad55660a1926b2129555e2998442aaab02543455553a1ea2202aa8c4c909ae104aa4cd4992125553e1178f60a70f17849c3554d8b82104aaa5c5990df949863869260a37314f48dc5549a8d20f12aa3c6cf0589551600b820ea32b46542b050978c52425aaa1c5530cce1d9a001c0a1000554d6a9a89daaa83098ca9fc26b011e084a95ac4e3256954f632e8766a367038c8d9553b91321dc2a9cc2930189520693987410e2e52043b355378e0e1c1452d553581be3a72a7dc54b29f554ce0708e9ca62315140839310aa63050c432552f89e201a49d254c181c653023fad1990fe9057ea61815ea367150c8d953fb87aa4fea8e0d1c1252d54b61059522aa571f443ce552984c2439c1355523aa4654aca948fd7046e37c2a95c217045a08ac6fb5529843e08847015523aa463dac6ef82251eb5548ea918ddd04623d7aa93c217045e08ac7f85525843e088c80c5523843608646f25521819a0462a8fc0472a3b170c0d1551b8cde41eaa8cc5e925c1545e1c08b8e810b04140428864a68701a49a153fb80d24feaa8ac50b0ac1102620483ff09b5173e2e885cf09b5544e29e929693eb137c27284e113e9544610f822b1fb9439687286c6aa1f16fc12f81a2aa1b15641ca550b820e048aa84d23b0ac149f693e9184a5071ce4941876caa0f1cac8c9855eaa0b1c1438389d2a8f713c4a3d5503800e083aa60c543298154062468570a907023ca4154ff8a1a142c94f54fd854a09aa3fbc7f7113153ee24985709b4b13ec2b74d559b4a355405c8e32a9f30f5c2458414a9ef12042b154f589d2515aa79c377021a53c691883a0a9df01e408990cea8f714fca3d8560a65b1dfc3c08717265952fe06f94bea7ab4cac2a684930cb64f548f054ed8cb642c2a45c10d291553ae3dc8150a9d313f492954e78e2a47aa866d0cd25b104062a9865b088503f6080800901f9539619d8af6a9c7196c36454e18a02183c20654c1820e5302a6fc5d30371536ea6d8b14a9bb001c03e54db935228a4a6cc105028613940708545252e4e2c41454d7a5e253568cc889729a70e143869362a92b1534a4a51ab82b246ac94b549589fa5252a68d1c50ea5533e06f833b2479533606f83212479000e04f83c50ff6000aa65c0430155490e2f0829324854ac62a292b0a99326a486594c8a6db1514070936d248953269288b1aa25f18bc89754c7870e2c7aa62c14324ce43d441e9244a9874f8422c54c1864246caa5fc32102454bd61a192f4a97b205c84c54bb811e083aa5cd095296f4f1441e54b58fe21eb2a59c10502b952c61e08538a95f170c37b54ad85560ecaa55c06b018d52a60818314a94f0f0c22254a590921ea406354a3870e0572a50c53d0abd527e33e8462a93b43d4a4dc83d248d52668fd9094a92f428c3b854958e821c449a6877d07561cd43b386e30dae1734a3e54938e2a0e2439a877f0f061baca48c5cd245545be03485e922dd523e3bf87830e6a1d243a3948d8b9a16d42d2548b87020572a44d22b0ef949ee3fa923f2332224c93d54878086068aa42c7050e55520e2c4820e8c1b180430685a4a90316ec37e547f8b7651f631485a4a8f7464c84c54798702413a2c2c585102a0f12a3bc60d07961032a3ac06728e60d0c43b916d024951ce1a185eb0e5d5036a068456a8e3185439a546f871248ac3bf546d833e00140da546b83a6404aa34c7fb0fad1a06340867f0b49518e3be877f0cd60dcca318458a5e3050c978546787c6136aa32c0e71da14a269448726a893206c25f83f702065122a31c8270f9a056aa09d41302ad518687a815aa8bf16d484f945d8b261be292ac06524a9516e20f844aa8b350f4a2bd0c30ac1515690d8560a8a71b3437c5451822201faa27c08b01555136191872aa897036c09d544980ca04f2a23c113027951161eb8462a88720fc9bdc7b9238a4dea1f8c54f095e0f0c1f8544185be3e72a1fc81710360fc2a1ec143029d50ee0388111282d50e633e877c8c93195432454378a0a50bca1ac4d9027150ce02294318b820f42a17c505285b184439a542b87a216f4224542980b606e2a13c5ef263142c624390b0a84b1c4439a5423a3f6) (q (ReplayFast.packedGroup 6 0x19cc3b74f7b89fe058409c4ec789b21df43bf85d9061a06e2751cea31d8e3e2c16c902e9ef316d42e68635213e3d3e36c85a49d7f0b7c1698f669d473a8c75f82df1ef93a8e16882d31d453d1e7a382df05a63e027a3cf8f05b240c27a1ce9d1dd20b7c7944ed79dae3e9c16f90508cf719ec1ee84629e2b154c9ef403f880e16dc01f83d09ca3139c2b24e1389da17a4a1f4e0da3e2158247bce031ed608ec80c48f5aa7e0832477cf471e2a1a7c7a142118aa61d042ac82111ca20f0493984cd0a72007cadc489f89d2227c2b248e9a5a2210a44fd5691085084670982110e8205f40bb817b113e23a447a8553087e1d9a474c8e924e61c6c9a682a5055209347a748e982f608440bb88e8913f0844939871b0e821e049a6889f11de093435a83b291df05ec108817d02ee384c4778f5d11eb3834475489f82f608440be81771c263d3ca7588ef113e3dfc81c8fe3043e23aa477c17b02ee084415288e98cce098a44fcf4f02f605dc0be8e13042249cc26a84c7269a4a747ae8e0d11ee23a447a85e911de42cc209909b11e2019444f84e927353d76005801901553d3e709817b02fa05dc0bc88db1ef23d747bd82771e9d3de67bc817902fa070c7de4f7982f605f40bc8f789af32a042f58a189ae728742f48a189ae335cc0ea81c903c235c26b9cd7303b6070c6bc503fa07e425c80e4d73ab2e35ca84bcf75046e382a81fd03f1f3a08b470f503f845608c46f64fe1834e37ba7dec1d91f753de67f18fbd04ee40fa728c74124e61c6c38b8781212e3942706cf791c1a3f8411b8df29c1b087c1108e0c9ef33d747bc82251bc15706ae08f651bfa08dc7f955c1ab5e089410f8decab5f56bc7ce55bf81a20b2a7f4d5bf1fd237dc1118de49fd308a47f455bf9c3a3e641108ff0ab7b56f411282371ec556f66fd821f1bd556ee003801701f55606002801101f5394610887412591384e10887411c264b22710ce512b023fd41128e20ab03089c11e8df89ca341647f782291c31384e3a087811ca218a43588e1324e61c6c38b84cd0ab21a1c37895810aa6106c29c81450032006c34055b980360512adbc12f00f556d67ec8f6d043e4052ad9d5b32b6a3e7c1198f94ab6b08ac1179058ab673db480f8239202956862df819eab371d04aa15593854a0eca9b7c4df26dd384e2a98e12a9d70844a5654818f5221227efc32d2b25394610883b29c27084493987410f021d9c314934d29021bbcac084cd0ab2384c728801b07823eb60a285389c2708443a087671c26199c4754e13842a154c3a0878124e608443b38fad253a566ca758e5102f2242c70982d52b41384e7ef82150aa6566c94e94eb1ca2242c19187410f0249cc10887671f5a384c0bd95af1f0d56c6242856aab5f387c1108ff2a9d708542a9874104221e049398767269a18a48f094eb1c263f7c38d83c1077a1114ad786870906427c48e85e920d156be2a9959b06ae22eaacdc8fd11fe3942abdc161265153ae49789311ca14c1e2e1819ca237373410f8dc8a0130a545544fe984763d7a7efd34d126a24e42a98e509f13010c0cd4e51842249cc3a08781269a52043b386ef260d384e1089273099a131c3a0934d0ab2154cac49480967b53ac3e24211a69a0d947c48b1b050a56bc10846d3814629a2108cf8922362cf41d78365269a2c6c10883812019084693987410f020d8c1b28211253a1b4c728911a842356c47f48e130c6a08427c4d11b167a0ebc94e836306ca49cc26684d9098e1d043c085592af60584acd900920263f7cad94e139c2608b411a8f889fbf3f7cad18df5042e08746f18fad1c293f7e10d822d046a3f7c7d68f929f133e247d6904cab6728a458b810d028613a42a08e17017a56b6a118156a0131b4c8048323050a2bdaacdc553211602ac01c8041027555ee88d83632b5a566c88d929d06c61b4c1b287410f0239448274fdfab463faa728c26f1ca13eb631485bf2af6068a728d5a31fbe0c147d694291ca156c610b821d04363e24826950f1c25566e88d8b3d075e4a741b1959aab5f4a741b18b3d075e446c3699009a0420bf4804559bab3656b6191832f1369566e36987410f02400480683051f6250a472c511b86c60d9494e86d3167a0ebc88d959b2b57402480982d305a23ae4a8f8f74ab531ee40a5559b86ca4a741428b06ab33430c0a8558782ee05ec7b2558381c23ae288dd29d06c62cda791cf751bda08d47d54b3dab063c8cacc8b3d06ca0d8c3a08781253a568c59b9587223655fc6ed8f4904523c1aac3cab303020ce47c955839e460d8c94e8b371e46560c93984c726520d941b184d9253a561c1db95a903e204f4acd8b8d1716271c5c4848126e156a679495a785a23ba2850d0a10a71566e2a884c702ee55b40d185890b1a566aacfcff72042085c10e821b1f4641e4a878e22ab0f0aac1db4f23967a560c93984c706c6136494e959f076e569c82782ff2b0e3c8c7e755a785fa3ca2acfd58324e61c6c94e81b32b4a3f3c17f959eab4b0c1417e8fc6ab4718d410655a19f460c147ac559fa09e0c147e3559d834e3f1aacdc6ef2501566659e836506c64a7457b8b0706463ca2acbc1cf1e99564e27485eb263e1582791c1eb02792cf694e934d06c6560c93984c726522fa4acb834b2a2e3c8cac989cf167a295c16985412429564e791959305a6) (ReplayFast.packedGroup 6 0x4746b656ab86120b2ab54c31106320454164567383f659cc10156a7820a055ab52c71d0f05589eb1393808987130c29c56a38d9e59e2b50c3db08295a7e2df81a2ad3b0a2c73154f9815a0144a7c569b8b860682b4cc38717d94a0e3829282ad2f43d4a4556959fe63f741158f64ad270f7c23556918e821d9ab47c2630e8a23d2b46c55707ae44f2b45c2ab1cc55a260d58020a813502410143d987b2177ab43c2a907655a161c483b28c9b19342d2444d898e1132b41cf9b031a5026a04807cad030e241da567f86e60842b3ec4e90ac2210440b923927b55136383944cacf7015403f56798b861be2b3bc5bb2a8159d619792f6ace701540dc554b8b12552ab38c17705f159be28c815aacdb0ddc5c9566b869e0e848c788030a3259a68e2834f0ea557c614887050cde0df4af85667800a001c05651c989f612248e4529186f64a440ae5665a7561464432472d89e20d043964b2589e22c92189c3130e9d598e2fd8607245559867b995251fb5597e3838705173959766848d3f0d323512b2dc18d03f159661078589034535e61df849d09b535ce6bc85ef1ae504de27c80ef026d577e7c9901320a6577c70b56578982133c09c5435898e50d26dccdc51b7208bc6df565582fa05e418b565380a200e403f4c8d991a322c26d48c7918a231c0105651916a22cc01047298e5212cc397564f85f21b3c165564d80f204d2b25c4fb091215b2a5fc5eb0bd2265a632c17918c93dfe11d8f7ea96f1504a5b4fdf8e0e3f7a9f8c4e527e151ce08394bea5eb13c497a535989e251ca8ecc10d23b14aee273935895bb0dec95d4ad995ba2b62adbc03b2b6d59261b09592a6df14f49b75525842e54929c8c4df27214c5e2789316a74b13c49d256478a8250f2439c14310e558b62ac962cac131704b0456458e72477aad8c54b2b613b1e02f8ec6a05f014c8175595807a56529f7c095041521ae27293ee830f1564435416f82de061a433c24510cd590e1228860856f05f415b560b89e6582aabdc4ff2af5547e17b951eac8315349cc4f7b82263deab1fc3292321470e27191c2a92b52548d4562f81ce58bab1ec73906fe47e2b1dc55d08f6210c96886aaac7305848ce56378e361c5c91591ff0f0144f624d913c901b044c03c880cac6b015c1fe83e2ac670be436786f6a387438c28c91c2ac6301a49cf562f8a7a137ca2c562d893a0efc282871109b558ae0da8316ac53134429c5627912247143a75625a38a4612b11c361077158862a5856eac3f1c4481c4d85877a167c2c684f9095e03d437c412b8256136a6bec68508d535c60f8819e909b35c46c2884d1eae074c6be561d877a0efc2818412ac3712f40ac561985561844100561785560ee2b0ac17f1fd208e4ade56138f82054ab08c4e1254940ce2a29032ac1f156424e83bf20771c7481d4101890e0ef41e081009beb380470a821d1be936166b88d851ee207047db54e1877a0efca7055998a7a566484d51ab83e6579a8c1c4f7095d4126282849d077e1c5481dc11309b540ce073814323553e461a68f909f37063415282029f23039c2a291829f073e0c7cd8f9105aa41227cdc2d1059e3e6a7c1cf8320660b6c81d560d83460a940d04859811e21628d7c48b235d582e2a484aeac1312b41e85607aa42033400280f8a83317fca0c488389ca220ab02c5cd0c621692b01c4fd0e22523a3acc29b2c051d463a8850b0eb1580e31f86a69653155c2aa9603165211cc591560388ee11f459055c982865722b00c56323f6056aaffc15d0f9a22647be53a98f9a22649d455fda1ea0572920c50b0a324902afdcaa72bf33384698822b1a1d51b62e981e50b7251b2afbc1f3033d57d6105820d000e57a28b4d169057957ce02a807aabe30e948c58770abdf48c41d255ed82f6083c2cd8020abd705ac66255a180865682af4c589033d32be6578cac9967023c1054caf9966085c65755e78b725796021819eabc7155426984c302d204e2af0c5d30365577e0ea822d154d33ee2dc81f519d300f40cf4ce583de577a0dbc5d9036d334e205807e999f174c0db4cc9999233ec66781bf19c933266698cc903a233a2669c1c5037a334aaefc5d32bbb01540db55d787020e1c5c94b25820a2c9265dd5d71975576e2ec81b2abb3016c0d855d786f61564aeac3871781572e312864298d300ec03f4c658ba6572a631ccd918c631a467d81bf03ae3192631ccd90376333c66981c503ba3324ae78c6298d306ec0de81d103a633a4ae78c6898cb06ec66c8ce52b9e3192ae9c0550369574602a81b0ab9f0154576c5d303692b762ab855915b92b662ab855915da19cc56c4add8ce22b72ae6c38715992b763378adcab9706d400a85a4ab931ce48fc55c787220c52ae2c1eb2b870154adcc5d90369565e2aa8168aad3013c0b8553f8b9217caa75c5590721528602a8020a7bf4f7c5664c978aae02cc64b46538ca616929efc38515654e6e0a18541029948b641e909aa3e31cd42fb9208a137137ca5050978bb2446268dc05b016d336666c8d1b19f6075466950398a0a1cd266cccd91a0e07646674cd983a2077c66c502f825654827f1c02921113ef6030805b08c93e2e3178245229d3dfe2d7857b1eef44243214ebb8c521764357922c8af700bc84445758aea15ec3214ea19d423aec1708f769d430b5c16a8ea09efb)))) (q (q (ReplayFast.packedGroup 6 0x11ec2378bd4ae8f2f0c23a8bc8a7035d1c43b51b5a70246d4ba95747a4365d52b9cc59d0cd13f5631e8df5045208d47ea50ad820a42b40ab573786b25d628e0c54323815b1e23686a8acd70144010542789da509ab26c3a32612054279ec105021a27423d9cf3d0f6550ae0a192a2a4ab54549d54baba856111240cd30907451ece92a88191e520ca43d9973909fe29640a1828f06f65d745d5815b0f924b44962854b174215b42f4847f090a1aa43388ba2a74f14240a847b39e520d0419f9255103229ac5fc814310321ecc38e89e309fe223c089919f288e583c5f196551596036c07880ed00ca01c4271854500420dec147815b0f8a1f243dc90cb0f4e053425380c7013a0f0c236854b274d4a4e1bb810d2525495640c925517d557a6021808f049257a41075255a4aa4994b1fc83d21ea050cba15501aa02056a92ac81914d53cf63b4837f14a73ce41cb8390949f5b5c0d38ef690335d2c40c8f3d24aa5d2c3d9929109d2541c41f90cb0a7e293c06d80f52d8e294a948c4e92a0e20f487a9736949f13a4a8388490f524a4419f813500ca284cb269747149d4a4627495071082205c9ec9290a4ab5d2c92a55fd85d2571a92acf3d0f66223c274950710921ea441f90cb0a7e3ca419f8a63142a5b1ca7780db14be04d403297469e7b5c4c79e48199032299279ed74b12f92066a7d92551e7a58fcafe8a4b09fe044c53392c50a96297c2b685e908fe121440c8a60ac7f49548ce8a62a4ab495479e84ff2eb949561aa963f02863cf427f87b3258a152c2b6846d090a59ac27192a301b6467c5c684e306aa050c95180db2c7e2e145c385e907aa2064081813524aa4d22b35c4ff0a9615b423683552c7e59ac5c68b8901ea13fc2a5856d090a11b4962854706aa58fc5c48b85170e582c27685e907aa0f0cbad8e13097a4d22b35c88f288e467c03280db2cd61ef43d38bdf0546031abaec54b092615b2afec4e306ee0434b8495fd10d915e615e857903153cf6a7d8f3cae97050c1aa8adca76702cc71e4f3dae2646744ef92c527661c8c79e89d6a767277c962846d090a275c4ec85e905465d2a3c9c6710f253cf623f85e927663cf2badc72710da21bc40f91c508aa14543a957598c7e1d42914c05b0159437e91481588a3f437c33e848d0a3e148423184d50ef95d5e3f38174aeab13a4a83566b82860d54b3557538a865b1aba8c0db253520662a183d509da04e409e80db00ca5b1c40c83f6ae9f132c29c51ef879210423d9d1ef0f662d428e5d20d239547be3d991ef169613a4a83884910160dec14783a32e9b0d5451c574b8ce20f543c9574985464ae2ba3c47d2e330a3c0635453852257ba8f7c723233a1bea4fdc4850ad91ece4fd87b317d60dec8f78a6a879b1bec299852128a60f342dd8442acd7151c0a755078a7e15828c7c53f186b13a4a8347b393f630d42a5928d0f6545ee1a68a6a8f670cd49628bcd0f66278a61ad17b13f630d23c9c6a90f2611623d9c1050f6545ee2a5928c986b4b142a5857108da124c2428a07186a3104082917a93f70dec8c749f388f211fc4f949f793ee11cc4fd51b3820a46ca8c7c34f066a0e84402881727b259ac286918ea7b312d49ec472f8e5e0a8cb8c5157a2ae12baba2c80306f60e8aba1c37b02b5221e9688886ae833c5c6b781d31dd11cbe2f484ed0e5d5cfe0a18adcae7b050c1bd8158ae774b443de573986520d044e8573786ee04340ae573589d20ca4a79571f86725c7ab99c38517055cc655f85eb179155ce03c9572ae5f18f4362534b8e3e4d2aaa6c50300f20634a0e963321d2553289ed14302750ff62ac81130e3a44f41fe90d0ae5b1d04b95c38b0efd5ca6089972780f24342b92c38f20823b4c16c8fa2ae471bc436f85a4ae4313ec244856aae3f17ac394571d851e0312b8dc4bd02ad5c6640283a6ae2f13ec1eb8489081d45061df91408e5f205c397517b80d20f549fc917aae2b17840ff5669acd221bab89c341020a4a42a80d0f70189437e33e848d2a02437c2b557118d021df2b87d1ff0ef95c3638e877c8f6713c403485e90f65470607191c0ae17085c7ce57098e0e0ca439557078b7658ca919c8030a3248cab82c38727014a461479290accb43d48f29664ae071d04a9e570197720dfc5f656ff80da0492a2ec0432d353b0e2c3945c9d433a847c3902d05b23b0ab7ec58d0b3e1be2b7dc5d90401185e2c685950c2d5be62e786169afb16541df859b078235f2b7bc39507695bd6ae9813cade70cb459d56f181165baab77c38117515bb60f896b0add7014405656e986320c4438c82c8adcf0a941dc56e58d5e1df2b71c0831add5b8619d832f167d5b7e02381a0964b019c59256dd808e5a7ab6dc0d105915b262f496c8adb3041485256d7836206cc02f9176adab21b48f294d2813302641094d4ba20a14e256ccad91a955b4e0bb817b04c15b46101860d2d955b3e5f6838517155b3616b9034ad97080c0fc85d3213d5b2614992e0a9fb0634a7e56c789c64a5ab62c34313495b0e2df81a0ad830aa41dc56bf898e132418a56898992131c18b96552d115af6366874a87b70f6c03a8412ad7716242cc86f8ad731b343a5858928a55ade028807aac4f1ce4b1356ad871220d2793d6ad1e4d5ad62c485990ded5ace39c8accad63170c12995e4ad5f0d0c79456ad9d36) (q (ReplayFast.packedGroup 6 0x20cc3e0814a9bcb014403e8007016123de47b8de487ef12d425d83f6b0f30584a6d587791161d4ac3ac4e90ac961ce40f91e5279161c627c854f22ad523e1c4871d09ee523a233c1a704fd0f7e231846707be02b2c37c00f036961b637f91830df161ae123820ab0d307542bd4f8d9ed23e340e48f50b0cf0cdc19c89ae91ef619c47b822b045a387247bd8671c1208dc47b5867847208ec1178e029bcb619c6f28ddf047a23da6f2c2331bc9619e7b98deb04623e62c32d17728cd618e31b820cb0c3037c90a5413903e43d4a09585f819e03e2c2ec49b093e1bfac2dc37d26c55ed623f9630a40f185403c91c88a3711f4bda44b786ea481a228c4b708a2146ac2cc71d0f094f2622c845709724f22c12c71d042618dc3be575f88ee55dc41e98252ebd615e0ae815b097612f428b851908b649d43b958558012001c123820f0b320b22c29c0250b4e61461f683c4b09f092cb4f584d85860b1400885930371370607383571b81612e089934f23ee1c5498d915103ee573c18b584986ee04340a190deb08f1c44a1752d585464b54a7b58458c5e453ac21c0e10109533e08294ceb08301540f581b4b07f045c18a583d81c24852b37c37f2cdd60ee0818156b073044c38a9654b06f00fc22558358c1e4c6a304c38b269917f630485fd24555eb60ae815b096a5eb2abbc81f21ea503a258c7c92aee208c2588458aebf158c2b285092ebd60ce29f8562b06343d440f934706e61e0c335940eb03311dc9a3883d30315f4e00980190159544e26f95128c73137cbe940998c720262a24c4ed28910fc627683f0ab13126cac4547589e251d29edc4f127b558f629f963c9ef305ec7bc55ab859a56aaa02c473280950fe276943ea8df1c74a3751b189ca46c2c17c41d0c7560b630a8412b0571b3c37f581b907a605e1c3966ea45f1314917522d88ee606c916566fa1ea59bcc0b581988ee60642b2850d0a1212c40ad93e108a960a604a9228aebf12d4baf5827870e59bc92d58258a1a158abafd75f08ad608e1bd828f04fd503623b98190ac60dcc41e878521ea207c335940c8fcb0a2c0d387e50f9160862409813a78a604ac0fc1ed0565607606d887ab03711dc9a34e5188fa3942c0cc4770ac64d1c41e561ba1ea47943b787710a32586a912d1e5244954562e186fea1730dfc40088092462479490d95152171474e39c834f063a474ab61c2672d860982c0bd1e521ea0e1c85c94a29bcb08d46f258158e261cd2c09c83d0ac56046a4591fb0ac5603ea0c8202b01b011c0d1580b8bfa1cd2c04d23b0241601e2dd86feb00b0f041de844ab0071ce43aa4e5f8c22080a6d7cdaf0172397abc4c3532f11600619283a4afff486ca8354f389d60c9ca7957fd8e721dbaa0ad41508a95e961ee846490fb0cac43e569388365a4abc7d7a52f1e2ffabd2c47b2f495fce03397f2aff70e1c33792410ede225cbfcd21b2332475c2868864afef18fc3aa57f58cd65ee28aec06d22b95fce1958124afe317042214f7d870e3df2bf7c01500360efc0568464a68f207c87a815d02b612ec9a357ed89d6541aaa8c1a50631514e1bd9452a4ab01e4aa8460589d249522fcc6050bf15546281955102755ece27497b28bf317e42d257eb86520ddc1d254b1893a52c2bf4c2251fb952bea5782f8afcf2f3cb948accafcb12042b257e3866a0e82352c5e90d495f8622584470836125abefcf651f5608a46f655c78226571abeec53f23095f6e32d849108855f6624f86fcace305f4b3857d780e64342bead0c10ea95f4e29e84a4afa3128424f82caae9f106cba7846aaf9f18fc83557cd866a1caabe5c41b090e1122be4c61308194ab62ab92acaf8f11dcbe2c81f21ea146428a9412879f0f3c25757bda9162e4a9afc4e92f064d7c420540daf7a5032be1c811109d503623b940caf830a1c7ee53ad8836120cbdc84490cd64eb2bdfc671281d5ef625d8458af7718fc14d86aaaf73106c2419444af6f522c4e357b580d2031abd9c33b25ed5ec6b4b883caf5f1df43bf866b06e655dc0ad850d0a2e157ca0a8456af5b14342af57ab8e3a0e243c1508d82ae5034286881f107a4232abbc7c921ea208c41e9576a93f106c243949eaf53121c9bb54598a825162935d26b0abd5e3e23d978eaf4f17a4b1d54578a82515c9cd5289a5124a5abd2c47517f55e8e267811124ad4b8614692e0af430f7426d50cda19a4252bcfc1811f255e768619646af3713e4a2353198bd64c62963c707065a4b1abccc66d14e15e5e3a091e0a65f1d04997877caf2b02740a557938016007407c5637ac6e1dfabc8c53d01c659f2bc7c46f18155e361118efea3ab4754bbb83a0af17469484f49cd86520d044e656098092582287cc46d21f15e2614c83a2af0f08ec789578188f65e02bc2d20d07455e0e23d8564a4ab21b492a8876af0320f472852a78bd24a9aa2ad45510115dfe1bf8a6caefb0ddc525577b9ade3ba40e08ef6aef313a4400880924ab479490d9254aeef200c3dc92deaeeb47ec932566d86fe59b2bb9c8e90d515dc60cb8260aedf1a043c2576d86f6481ab9ec1052e795dae0a38ddaaed3205ca26576789d249aca835765870e056abb1c32d0bd61c1c98c886d0fe24b1e0868381258d1fce08683810fe6499abb0c04101f55d7e41387cd02ad5d7690b92f6aeb716443345747ae8e) (ReplayFast.packedGroup 6 0x35b60f692589a9f088c78347fb842a4c1ca8f85c32a3a521c0dd8023009600f46a798011ada63ec0f287fb1e0a3a6c79d99751e823c9c77a817301120eec2e5804f00de1e5c3ec87872ad2032c17d93511e391fee1148e8f1e023c0c77e8eeb07da614c08e804f0f371fec3cd806e9a9f06ec10a8db72eda37646ea8d4f31f607942d68dd71b9637441f6804f023a1e6603799770f313736cb98dd31b9a089c6ec597d9dba3b9c1138ee4af1b65f411c978cb2fb3c1410f8f2c9adb35b41148d649ae300f46b8597bb2f63b7411b8efeb2f708941108ee4b2f3166437f597790220f12cbacf4107da3ceacb9d9731e0a08947965973847a08a477f5971b2e2373410b8dc8b2e308b410d8edcb2df0bcca8e5801b00208d41148ef8b0033c1410d8f12aedb373c6ec821d1b990a7614e9800a74f1e843d194130f724e9a8c6d743231a5db2cb6c069068211fc2f483a5100a206c91c83f787ee49c2bc2c14306aa1504bc2561b86fe586a9e4c7cd11321f24411866d279165aebb29969a146496ac13c8910f8a609acb3c5010e2a51c2a34d46902dd65961b2953c8f4b11fc9cf87a10f4a43d440d83f702b9658e89d931ab2c31c7418c595fb02e1e849cf595d8e221d04a1086d70e6a1d9c3149418b2b70f542398458a70b19cc9c2445b8a2a116acacd23f25b5655e147832919ef5de41d24ce399f233dc17f8ce29a831a5434f8d40b2ab050c86f83a3097a200440191e50f724b7c3b6593b850a64eaca9c0e1094d65462a380df2cf94de6416851926f14b7696e811eb29f151c3a9594d8a320542ca5c54b090a1112ca4c54501c20532ca3c61532654e8623993a0ac7b050cb1e5945a1ea4c8a987c295261d650e03b813ab28315f42b1593f878618e2c9ec0a32e3b5d0c87b971caacf028cab3593b81460322c9cc143326f0dcc0ad57118a021c4439a86eb0db617f4b885935821e47f2c99c501082964c62308688adbf170cb6f592f89b6100409e592d82fa05e418858518b526142c95c143215964a63828770b24f153c1e48442b24b632c3605923a0da3fccc90c2791f99647e98d85b5305564761c3925b21464c8a867c079219d646e1458466b233043c07691fcb22f548c1308b0ea6634cc42b050a1a20a18bc85051298bd644a2c8ac1432525644e1bb8b8eb223127c164590f83ee04d2c86c113063204f409c8c6980aa31a2bb7d22b2edd443e88780a4a077156481d590b8222441ac83d9071dbd64261148f5aaeb7161cbad59079df208846e75905ad6a4e72bd1c1130715549608797a2a5730a3c8afc14325712c962f5834316493e6630d86190e2a457a7afcf5f2a4e54947eb4f5f9ed63e6410e8f5ea06713940829032967b028c59e5903a2fe20eac80d04b1f3a06fc7e658ff8d6a632ac7ec553211563e617b98f8b1f707cc92550af87121c748c490af0efd63e61dc813505560aa467458f78cee51120afc3d508e6057ac7ac5b5207146461a6831d232120ee2a2883ab1e711e4abb58f18a0a51c28a6c0292ad24534844559584a25652c77c5af047615eac76c705311163ae38a8314b1d3044c18a47f3865a1fca4fdc54b13f55fde2a3835d2fed639e8fb934f007603fabffd7ff111163961ea815eb1c700f403d58e18b9a1a142c48618b1bf03fc09d58dd86ca5a1ac6dcd332dae3f3ac6cd04f0752404a8e8c73923a1635e382985aa74713a49d15455a8aa0e8ac6ac53f09d6468a22dc4b908b5634e0a1835521bd634619484b6b19f0a44a8c55f1868257c28eac70d06f24752c66c0610369632e8d08747283d4f1e9a791f702261c443a0941f26361b5c37191510b9a169418b81ef22e142e640090b9241a479425993c6b19319bcb0d58c7822201cc86758c5a0d63e74bf8c2231fe54f56249865b0a9a1d9c9ea85332fe1630e1bf961b26691f2e18e87cb2125630690d9264b17f133c260813ab17b195c2d25169814e02a40104585877616122bbc7110f05062e2bb857f22d2062ac5dc5d3223162e62db83d0b16f0fac1e247e9842a082a2bcc7e10fa21fa42bc58b5847220e2c59c1130a064d2ac58c627040d62be884818ab15b101c30e58ab801e001c03f58a9849633eaadec00f000e01ea7f4cfe92b7a08f41138ddcb14f1a54ae558a58d26572a76ac033006e3b52075c0cb01d506262d5818885770bfc15d58a39e623ce41d48f16aa170c9ca85461d8b6e1872938c4ef24e145062819141004201cc20758a180d25b8a946c1612519514609c945102694b361bf9817051e4b32c4fc223228940d6c4f82df05b240d2c4fcec905a23b02074c0cb01d1627674e989b85b23c7a16ad89b05aa3a9416b8f8485ab0b8416a8ec0b1373e7476882d9207962666cb83ed20c5625e00880170161421e34c869f210d5b0e00396c2ac27584c4195895819e05129c6c143271a158ab61c0952d85624e0a19498b12305dc0bc81f8a737050c9c4939ab11f1ee441f8562ab5b050c27485412b5943162748541218a591ac46c4e9271d58060a196008afb520406242bb8fb21f9cab4857d0575622e38287071681622627485e90aba464c3935887834e3f3a810d0211f9e07240e381bd20ee36747d19885807a620e2dc81a0b103128424d80feb0ff61fc8138697204961fe34d869920fd4aae37792aaadbf0bdcb6f587d812a084ac3dd2d901ce))) (q (ReplayFast.packedGroup 6 0x2cac19093f9164d239685988e50daa2c42472d57b135121d64d28b030daa42cc57c480790ea117c58e8b0f02c62c1c086837715fa0a8c4d6880702864644c8a90df06962c6c27f854d0dce56c447388e515f66574cd78b04935b13fc2a6856b08da26b45198a2b2b6228b2515c2a306ee4d1c40086e7074a0c7451249ad88da0a8c1bb89ad2fd628ac4008489268e28b257ec4ff0a9a15ac2368b0f06ee0a3c58c848d15fa4d1c40083a3069602cc7318e7b0d7a5a441c94afd961e28b48c8991515f61b9c5954875963a21d427f9328935b1c1c19482a324be4384bf54875963a117c43a9329098e15342b8919d29860f948d494fb16662c344d68b8d134e2c2c2f4806915fa62847a28d6f06c607dc1dc49ad963a46a4a6193c50f5a54bc97887cd1132530c58e932909ba4f1441487ad233a46a459694d313592cb603493a525622cb2a97c9772a5e28ca599d00f260521d658788752dc92c3659a8b0d13621b5459956e5871e59b479c4875a32e131cb96445f963a153422f8b1f0e825c3443a8571201f4a3c71e4875963a117c58f8875201e5b9494e8162adcb15343a0855524b21c7494e84ff0ad65b943b399a106d1403e58c929d0e825c3458787230a9a0a4480783e50bd25e2c1589026af171d04bc5500fa986058c27f856b05624a3c731487590ea2cd480792b9aaf666fa807c875166a1b9c5828a3502862c3c56ec34d15b921d658d87412e1a1c7494e854d2352590437383690ece5b9431484850d0e058c8d2931a8c4344548a1807a88a70f54238866d08a64eea1fbc0690bd211fc92f887510ee18848b683f68e5706fc807445f963a1cac22f92b93386671627f9252b3871cac4d452b9a57226a2ce0d0a32ec94ae6514957b161e1c140a197650f9a2264c2d8b1888bf2c7439599c1163655ec08984ff0aaa590438a86e709262c3c158837d0ed20a3c68684db08be40ac3378a3116020d3495c59c1935e66fe37294dab37b058c8d4472b963a046c39599bb8de6536ab32c3431b1d5396070924c8e572c7408d94db0dca0e1ccdd87052cca21b4a7284f10e5566ee0828a331606037cc0b87ad249a2c9e8598b2695fb046c57e936aa85b1c54a16445f88be1a22c67c37d319d66e6c988f4ab36f001c0d1561b87121c747e1877ea7d318f49f450c3a186052a8edd61b23b564561949914b36b13a493659b389fa50b2cd7c479335d66c61cb8162b1a70ddc08698d2b35f0dfccd6c66d2792615acd5c4850ae14a2e945876ea9874b14588540581c220aa9b5c0fd1d393bae2a284ef26d6654a57ecafd1dd5144e1ea866d2986055a25fd405097e144c0ab524d89de49329fcc47307aa04149fc9270b353152c94659a7aada5472cd2d85f000e6252cd1c4ef27eb01a49fa59a1a60649ccb9686750cf25e8cb2a9722b33f05e40bb81fab33b151495e5865a23e6192ccdc143110566661b9939cb32f050cb23917f02b1665620e844ab3270c5ccc8c1ef2b9d53b62a994ecb31f121c2234fbb9ea20b647dd572f8eae19acb97598d8226662e8a88316ab7f1b3cadf56f582265bd22fbc7130bee1cd2cc4c7130e1e1b24a3f86c6b30f485c090487d820e21f2cc2cd672ba23bba93bcf1924ee3c82cc1c5930e3e66061648314a7cb00ec9f2526b8a82050c935597f87125a9433c946eb2ef005400f81191af1639623798e4b2eb0e2418c597389ee1cd297fc06907aa11cc06392ff08b13f0e38885010bfa1cd27d8cfc303aa3ec2c65c157107a610e25a855ea9231c442bb94910efd60f638898cb20715fce1c0939cad631564aed96d70a5e507a99cd2392672582aab4c14309ca610a775ceeb144952c62759445820e5fca3fac10710fa1fd4a51539d8a8e0d6cc3052b78366576c2ed8782a4b3006c00f81452961488e245944495fb037c57e4f27a4460e721cfc39f02b53c0e24993609e031514c1e4afd81c22bf277ec143020a4ada042c14301093bee0b1919c8c9315443a086489df31484a0f4eeb81c6037c5174edda476542a6b2c6290d624e726a7c3df01651a0e29c87410d051fee10a996e8577085415d40279a9e009c77445f5a86a40e2013c63d0ff60bcc01340eb8086513a013c027044e3cc2013cefd1a9e3b7431e8027042a1fec2e182f3033e010c6e64027804e3c0407583e51a9e3b7431e8215037617d477f82331df207c40f28d651dd600ac027997f0ff517d66a78edd0c7a65ca1e8c5cb0be90aee021996e804f353c76e82150b8a012c0138d651ae24962013cefd1a9e3b7402582150b8a068c166910b037603ac1f2951f32de0bb47478eff1df6009c08e823301963be40f28eeb009e65da075cd4f1dba08547938d652ad25ac40dd81e51dd63bf47818f010b8a012c0d182cd009617141e884a32c120bb47478efb004e047406580eb05761eaa781d5691a9e3b74b5881f31e0607947758f271aca013c77e81bb042a00ac1f6997532ff0b34a8f82ed1d1e3bec08e80cb32ef01bc15d8796b2eb18f46a787fb1db965ce17987fa8beb17d4427881190223ceab58cd4f1dba0854ab4863d2d623734c28c2f3260d05c602785cb039e05c2ab4c2151a9e3b7431e98012eda010c92ccef9046665bc77f4f3b80566142793cd4f1dba3c9c77c82331dfe085401e996e9e4f353c76e8f1d842a375e2e18d709bab01f46e5c00f0155) (q (ReplayFast.packedGroup 6 0x1caa788cd8f03823e4a742c55306dd389e2c499789c0f06740cd85892a0523be2d78fe28d3323bc70386950d323d02703cf130d223c426f4ce071bd208bc7134e4b9c9609cc7424da9846a36a41398db2946f0b6416f95472001284650881a7146d486674892191e113bd679b8f0504ee3bd2b00c5412c0147461be91d0af930a5cb0ec351074557fe26a993281cb151405080e5029956b61c395fea7f7150498c50e9831a43a29e4c10532393b6e23993fa9cfb152c29c4e3b8a9a247e2b893d10d0713fc0b146178e0a5d948519406892b028c06240b7892a1a0c49580b70e46006c00a80af2c3a058c27f9253216624c448e86170bd23a0a341c4950ab605a4b0e4495816e247c24a892b117611dccf495ad0cd6043448697ab1cf912563418495016e1c8c2cf801b0b1a00540578e3b2c7255ec37b4e3b923a003400a93c9114d1a0e05b8723123e006c00a89310d06036cc42891d0c2e13b423885e92f9202bc9fd8edb1c755f2605b8931310a24742f4891f08e21c8c30b97c8b10b22ec85980b7125613a4931883d103e43d448f893108ea5efa341c931016e247c341892b09d211d445d814324c620f487a881f33d250440ab866b12920434bd5890caf93125c83f561d803600540578e3c8d0722ec1de960b016e1c8c2cf858d0d061bda76dc161114d1a0e00d801f028a0ef4b0589270aaa24c448f83c1093a16542a6957b33ca1a0c4538edb12912086410889308a555ae17b84aea80f19cc1be8770a7d319cc9de5211aaf6677a24ac4fb077a00341df8015280e5f2424a840f02c201ea3aad639337d02de05b89390eaa13f448f8919117666a445399bf124e1394070854b0ad611b49fd90b3123925c645d88a7337e536449340b78eaa24e448f80b712e2252490885552092229c38a8479054660c43d080c700ce01a446e996712394f2603e99ca92e324e43aa8555016e41241cb93c927d253a4cde8970a7d31d5449c80b7123e1ce41bf9885020657fa9e4d9af123d02de05b890c9ccf11e4cd64e498286056a05bc0150b2a06e400d80b706ee0e5c2cf801f05960e2c7338e4905fe39aa96fc47927914846a7489308eab1d544954e7d9cfa2522846c50108250dd61478375242139f633983870962615a3aac939123e1d544988e7d114e19c48464e7d923e1d544988e7d123a11dcab5883d103e43d496f93e9282225229f4c55b12d61c443a0940ca5bf22ec2ad896b08ee55ac41f91c50f7220f48f2894125be249cbe38c97209224349f485212c3a2524388940cac3b19b4386876aa7d311dcab5883d2f8e587446e82a110921ea441f936f27d2051c06253e99282050c9f452df877a67b407a80db25bd55ae84d89270dca60cc4a04e7d8ab6247c23b83e5092e39f2a70c0c70d32116273ec931123e006c00a80b12ad639f23aac91f26fa24743aa88baa6fb1244a7052dfa6fa23fa3aac541248e20fc8e287b908ee0ef41e099bb114e67bc06d936f124e1b94376854f128223fc1ad92df0eaa052acf7c541248e210440d883d21ea139c23b99ef2602178498d961f121a4bc44a459ef8a0a0194035813b11ba1364a1759bb88ee046ccdd892701c24dbaad4c83f01c256a2cddc3bd001a007ccdd99ed8a9e460a76dc0e11db567ae1aa9802a49f493c41f508d820a11dc258908cb3d315040a18477319712c4abb98cab3cf20f4c3a52bd8a824af2cbec55932f93b6e3368edab3cb15342aa997ca7d3151c1de83c10f7247140a88755a7d21d52cf1c4f50aa20ef4006801f33ba12bacf0c5032075677e1de800d003e582cceec6f301f1676e7d58e2d04423ffacecc21b1bb5675e7f9901d043a41aa6c2c54f1b09675624e83bf09f240eace9c4910cbe649ace8d51f2c15673e2ad8166af930ef41df84fb092a5f22ce3c3bd001a0f0400d854b24a642cc24984f31756110c32f80aab05b01a4c168501129960b61de83bf00ca01a4c16894cb31b1404a385615801a007ccdd87110ab20ef427b84af0a421dfc1c499769fd358547f4561d80f21854b0e5423a8464c8ab7ac5050e2a47dcb7a998c92d7671c46585470a8a25aace3c53f338d67360ee81cb1f71672e0348d5ab3931c44b9559c78a8214f4ce1531589fa4c524b5c96f0dca25aace1c00d003e006c00a88c70dca2352cdfc3bd001a007cb0599bb8dda03e2c42c715310935e627b87151af1668ec2d90a32e85668627c84aea37313a48dc597d8e824962a7ec36129f965761c39032b10b155427e8d78afd707d4c42578daf1a65f26afc06d1abd5e7e06d91f6ab930e1cae4575d89d249aab96c52f0a52136a320c6250b5e19048848fe2adcb15f42af56d58ce23042a97c4f106763bf2a6fd75d02955336ab69882a8870944c2853a5820a668a326c6590c994c661ad924501be510a09fc6cf2a8e4404b54801f027d4ae612382e52cb14a6611f8d70a4bf03d48be50e189c22cce2f48726965b03d494c4b2786e64e8a586d50709664dfa585c6110d852bf618f979e95f307447dc4a33adaa4c62515c1f929be080a513c1b921d926b62a992ac934b041ca66487588be2c5a403c2912515117e22f8b1d100e55eccdd8875134e289c57a81050286037c95c8b0b11cf13c419d92f711cb4e2c3d6487590ea2c64abd8f0329b521d6abd94db33764ae4279957b10ea56c4abd88e5135e) (ReplayFast.packedGroup 6 0xae40268cf30f162a9c125878d0fc2328c69f81471a821fb23f0c2b90196160c1798789009a33cc3c58aa704961e343f087ed1073051c6538ca50b92169cc5393bf22591fb614087ec8fc30a0434f965c8f1b34ac6968d291a8218942e485a7278217c23c5c21504621f7c2df819f007a1e2a3c4c2f30b060ae40268cf3099613343c687e1042a1e243ef47ed8d8628723f0c0cb0f1a2a9c0cc8723093e126c37b851d0a5e0bcc0268cf301961e34553824b0ecd1e36179878d0fbe06343f08b1d0fc7147429787668fc30654391849f09361d3437b47df84621f7611a8d2a8f1b063417985830572013467984cb099a133c26085b30bbe079c09d849b29b608c469747898b7e16cc0cf88470bbd160e04e852d0a3a160c3c4844a8f1702e46354583809a33cc2d985d33152092c26684cf0b0608c417698bf19e231c46908ca91a2a0c5c08e82ff134d160e1798d2e8b030bfc5c640cb8196071415c82731a3d032e67881bb0572013467980cb0b061e2cc5d85d30b0267ec3c681d11a3a324c16685af10721a543128f768f1b06ecc5d8c868b0305ec24f849d0b011e2e2c1878b19ae077c668478b83a2075468c4583809a33cc2c181bb0f1605ecc37878d2232317a3c6c49d094200f4a50478b837607740f08d193176322a3c4c52d093614748898403089116ce0bd849f093a18bc2df85a48b07174c2c181dd03c234622c1c5d30b0631b40ef8c668b070134679803d093a12840bd8055004202542e98c9103be322a065c04d19e605ec24e84a10b66032c2e98ca303c2318401e80550042025464040cb8b6606ec0658c6103c2160a2d9c1bb193607542c1cca3317632022c0c62f0b6515fe00382128af30854ad142bd8f1e1f7215cc04d19e6555464a426f801e1a2a103c49f093a52320c5c1fb0e562a9a026c04d04da09bc699818b19e100b6017802d193501360268d148317127c25096aa809b01341039a05009a02741a58205040e327c1cd967104360a0464c82b90bb2062a15cc49b02e60ae41338b1529b621ec0b08b168573127c24e8b0f322e0664a3e8266840f0d2c10d8205050202740a38a2904c206341458a14831709b464e4173893e1274a3f40cb83ce574a026c2b919ce0ae410d8089059a013464f8cd1005a032c0c58579040d013615c8c9f02fe0ae410d8089005a032c02682710b02347a026c0cb005a086c0448173059a0af40ba85830afe081c3f08789009a06340c9996f1a2d013617d804d03610ae610d808902e60b3466e82b90f9e681c3ef802d0196160415e81750b0615fc17d82ff040e1f843c4804d26d2331a2c0c1730fda1e2c3f198b1040e188c2c0826d0f1a0134678849f093a05e42ec81b50b4a06542dd8cda8fbf0b3410d808919ba0ae43e79a0719420bcc64d42b98fbe1f9c103857f04da0ae415e82fb01963204a148c9c99bb09c410d8089059a329c69680cb05e63374d0387cf0fbe1f9c103857f0579681e01781d10305331e67582f3198d339e1368ce6b40b09c46534575902a217442985750be5680ebe185f2b4031a3c15959ff8b56070c2e585f2b3fb1ac4cfcc6290d0d59ae0209880a0331d84cfc408b80721274250808b2cd53fae24d84a12ec13f56650811d18d5130e26084c29c3b086470e42f1842a08cc10e8df705e236f2701cfd51fd637c41138e029fd708f41148fd69fab38247ed8225203137d67ea8df504363faa808cfd5202137ae6f5822d046a086c7b14deb9bba37ac10b8dfa9bbb08741178ddcb3f708b411a8cdab2d7050c39c996ab3f316ecc2e59f78b0e16243425229811648a2cfac015003602b2b37d66f107967cec0d90948ef713543bd846287270e4c39a59f1875a02cc0b1816933df13fcad859ed874a462c3b759eb87165c341c859e59c7605a2cefc011002e02b2ce5cead1b0204747f650a9a1520e2a1c9c7150e220e4ac26c309309965c61f48f8eb20f65c4c8359618d02508224ac29b0929346e04584611a3542e61bf90b8ad87022cb61538d8a824e32b3ac4f12ce94cbe080932e9f1f00dc7c7536d89be4db2ca9c54733d563de04a96ea9db713bc76d58f582266582c5bc4e532a562d60809200b13f16b4c5b58698e2263d2c2ac5af313d5efe1169868878f16c41e3512f849644ba95cd7bf2571603e27292b0afdf0b84c5a4421884263dabdfc2e530a95e0e1e097828f671d343d94d7d9afa02da8d5c2532355568612f95a08203040405b56d1a23216448a75683b01e5b429ffc4ed27fd445e1529682877764b488b40038776000aba7c4792f7d504623c9410a513138c94449f78aae5d3a4f9c9f313ed0ff607a83fcafb7154cbed5783afde02dab99c4e72f0554f62a6953ca4eb0dfcb9943c7806e0f1a3b5c76b24ea656a474c6a911d2426acddd50d0372017c88f59ad8e26174c81c59798b0e164c38985ff310b65cc37f54238a82508a9fac10527e958863d087a721ea210cbd652938286559a826c2a325260e9428690319012486ca7b4fe38072513a7dbc23b04423f6a7d8c03922d53e3e2d8954902dd3e362d790889ee30ba406b91009eaf45cc8694f51845e08d46e443cf8a9e0f3a7a6d621092d378e7c782351bc53d06818830520991a4e3498b8c8e573d043958f8d038a07347b84f419e823ec40e881d91f6d3d067a88f4d03be3d5a395c1bd0386))))) (q (q (q (ReplayFast.packedGroup 6 0x297ca0c91a1142a299c23d915c993f22ec45c87ad1472586ca478a5f14c611f49b847ad9472327c53287750f5a29a4531833b236521e627291c08f5b29a419d84f10a421d043a38c8101b64bdc3d690f5296614843a087471902036c19d8ca709e24bdc3ca88790f5e47143d690f5020a1dd49b0873706e6055c286849314ce5cdc9ac8753145228541a59592994f04fc52e4a7381c629ca64fc13f14ba28e43ba8a690676327c29f87470e821cdc2909755250e59f4a3d88410696036c525881722ae0e2427a8a5f26764aec50a94ad14cd327e51c8a692f22298a64ec3371abd31262648c8e8eeb1d043ba8a6a91cb1d1c2bb961f30d258123bac7410eea04fc4728bbf0e8214849468bea8eeb23943ba8c9d0e8e1d042908cd1194e15dc64f871d02260c54b6d8c611892498c41f90cb17ea4b645f14c9f994e1d045c883810e8215dc64f4ca9907a4992653c7470e921d04297855906e60e2464f961f0a0a61a46538913122a331cc1e85a517422e342e784e708f6040ca114ca78e82250449e8fc3307a2f345f884e708f649aa64fc14317ea2e44274909321ea20f493148e5827e1d045df88e519521dd464e8c9f09d6037c3a08373071202141908b90993f1d042bb8c9f01be041491e48e58e8233445f58c9d1952037c3ba87412f562e440a181050642329c1b9857717ea2394b3a4ca98e82278a3bac74119521dd44f14cd78a6e148427b87350b9a43ba3baccd10e8e1d0429b85210ab21dd4b0f98690b9a1bfc66b8cdb127a43ba66ed8391225336e1de962d0252460a66bd61f0b9a61a43bc8741076e0ed435a836f054a186c66b89410bf9335e3a0893c998f1d0448989150bf91dd664e8cc70ee93286c7a90af23120edc0688c67ab8a04d23bac74117d61d043ba8c6701ce2f8a633c74117c61d0433599e926de2f6433e8ca0989313a426f8c488eeb1dd43bc87470e8214846308c670cd61d04cf48bd90cfa2fd4650975d1721334609f8741177d331e09f8741177e32a43a08521251a278a654c74119462fac49e89410ef23274473960317e9239e082814301be239a653c08509de211a091c33b0245328e08284eb271d32862408bf0993f0cec5fa4c9d8e822d4264dc00900fd321e03587a48c171504923413f8e8204fc3058b5098bf40c4909460b827e5d34b9f8a388733059c798413f8e820e5c1b5860b06f6321c1cc813f02c520e641c8c5e99271c4427e8c8f8b6a1cd262fd03d20962eb61698ed090731c443a387490a5e14842ac80fd2f2613dc5d686e90b4a1cd4b0385ce827f1c441a787470a5e1564282813f0ef2322c1628839025240e4b1685cf0b6a48ac0bb920a90731d1c3bc8c8b058a1c443a487410a4240e42da986d077a0b540bb8c5e827f20e476587470e9214bc2ac8505208a0b7c1698f95206e05dc2e182c5027e412408991770b4920e628287110e8e1d243a0852f0ab25b6c097812918ce40dc822962d2e5a0c741688f9502ee5b7ca8f85c32832611c37f85a520ae2e3441c917720b60804348825520b10e663a083991523128c37d43998c160d3c3a0839706d6412c1cc8c8f066627821cccc8f0c160d3c3a0839706d61d1c290904b063a0cc46498a571522287c38e811318c25b6c18b83992416079480e4c938e821cdc2a3875311121efc37d85470e8e1d042908c6101b650f2647c60b069e1d041cb836b066a412a645c559307241243f04c878c161d041cb836b24053206279915698db318437d4c6782265b6c18a4c6189f2455a62fd4190c592eb600f800d077a03e48c149a7a8523f323f6c5470e6e53423c6c62d0b8661b23bbc0473105182e30587790eed182e3a0837b072e0dac8bd904b07320ccc19a831d0fda1d1c3a490150f1a1dd4795860b175a282cb54918903ca5b6c7ca82df1d95182e3ba87470e921d043ef861103da182c2ff96a90d0e244c48a86808fbf1cd481c84fd02cd1e3680a905b0fbe3f240f28f9505be0b4476596db206d1dde3a0839706d645ec82583990fda1d1c3a487770f1a61f462f99f11e5e3bfc13c8ef103ca61344d34c5fa0363f5c13c8fb3309a400c16982d11d663daca8f9679032207a4c42478d8e820dac3c68e5a934f3b941688f1a8f1b1d041b58e7707161d041b587470e92269c72382791ca66094106823f26a61e324d3c1e506121e3671f82d11cc90e663a48399134e41b4138878d1fe5269e3bc905c8fdb1fb43a0917b02861d04565837b05120cc47934847a1662f3241cc5370a4215642eb90ee8fdb1d0453547e18e8e1d2429785590226141498d8fc3307a50642e799628fbf09e4737987d1fdd1e3610980951cf11e2e25099108f13121420d93d3267d160e07e946485730b7443d41838b5e62bc32140cb81961a543508d3a8197351434d8d38809b13342678314805b0b340658583005a1e243c581830fae1e4415c878d009a33cc8738c948f1b35246a385af314d1e2e2c18cde8f1308b42c1804d19e667ec10a9845190d160e0268cf305e61e2c0c6858304621fb43ef45838f1606343c482f30b06032c15c804d19e61f843c687edb08a323a3f0c78b031a160c15c804d19e6126c26584cd0fc216cc2ef81e7317e536a3f0c58305720a043f08d412cb91f863c5818d0f12160c06582b90fc220e414086c314611f862c18d428f171e2417985830196) (q (ReplayFast.packedGroup 6 0x50c3df958517b91efe290928d0e8e1d0463080db01de42bcac88b8a8eaf14844f0928d17d11be63ba87ad08a20d6c37c87570f7e31b43a387410a4227840a18c6101b603bcb2390af0f6e49a45c747bf8eae11443d687750f7e11443ba87ad32a21d5c08d855b0e8220e45c7838902ca339a41cc451134a1eb23dfc4eb32a22b2419b8efc8eaf1be43ba87ad08a20d6c3a3871109ee1efc08d80df2c2a1d5c08d84f72f261cd400580130236184430788db0102327448d47bf8a421c4427b86e90e8e1d2429987bf2c3e50bc63294cd0fbe46840be983911b6242c0d3831f021a0e043f6cfbb332d1f7e1df80b733ea19f423547bf8e2213dc3a388a5114e1d5e8d087348df31eb4228877527f61be23aac9712c8d1be639b92af06b6151c29985210df2039c26f929726de20cc416846d0f8222140a58757013a18f422446f98e8e2f8449389231a32276a228c15f0eea1eb42a385330e6e14845a68451169e1d544da928d1696050c932883d107e210487a91c51036357c37c8b4927224a1c3a783c3069618f485894ad08862d1c554849125ae2d1237cc521251a2d2c0a18b4f24ca20f487a8d5f1082205c41f84e90e8e1d042998c610fda036c077834b28ae42bca56809d166e2aa437c942716891d563d6815f169a11443aa8b491e062d2c5a79245108248e441e90f502361d040a181051abe34ea3aac4510e822a42228c15f169a23fc47e87ad0e8e1c448d09039136a1144a6c8b4888a31c4447e874711fe4684cb9415f8f7e04fc3ef8b430eea1eb42a3883909fa1d5459b83810a424a344da856b02861cdc43287c90f4e208c3e2810508da123cad88b45168e13bc034815f08a253849fa48398f5a050c3ef88ff11fa04fc5a187bf0eea151c5a58839291e2cdc69992f9212626d487a961f107a17f42ae8b449a6723fc47e948f190f0e0459b48398f5a1f7c5a581430f7e04fc5a188ff11fa2d2484a883d21ea357c47289b501fa03843f0c1651d391f7e3df87ad0eea04fc1ad88390fbe2edc3f0962f17711f8668a89d50a0a050c1ad87110a4215ac236961110762ecc3db848930622ed23efc13f0eea1eb43df88391a2a27543a0836b06b630d429090db027e24643a38749122e1c4428286e90b4a327c3a0836b0a5e15643ef8cd725fa65e4a6687e102522af45c1831f1d4130d60b48f3092e31edc435d0f5272920e63d681430eea0d6c3df852110724a343aa886b273a271c84987ed0f8921ae3ba87ad0f7e148441c928d0eaa21ac4b8890d86e6580a435c8a52fe6242a41cc7ad0eea0d6c2a3883912521fb441f94f690731efc3d681430eea0d6c41c892b2c5e249cb0a99d50fda24343e2926690731efc3ba87ad06b61c4434787470e9214bc2ac886b107230d4b0f850530d2239464f85fd2832186c79483731e3e4bf41698103332d30d641c87ad0eea0d6cb1787bf02861c443a387490a5e156461a84f70dd21fb42d287c530764bf261ac0fd2a6920e63d6877506b658bc3df8143186a20e42bb87110a8e15647e18cd7178a276c927855c90731dd43d6835b0e8e0e241d582c5107130d63a387490e821484b0f850530d2239464f86ff283253341d5920a90d71efc3a3874910d6587c47285e10bfa50641b98bc7190e2b12435c7ad0f7e1dd40a189dd10e21edc3dd90f5105a21ac5ee948f24ce2e2a418c2771ded1efe3ba87ad0a8e04fc3a387410e6e148461a8bbd16860d6c3a988890f7e20c496c8bb716860d6c5de85472a5e050c69c89d4986b1dd43d685470a661cdc2908c35169e34cc5a584e91a82498c41f8849219647143d48d491692544c25287530e9e051c1e1863d088611b4a9c4d4982862d3c2749263107a43d46af87470e82148463096db1a91357e1b9838921262cda37cc3c90df216ec2254d4989d2498c0a1883d21ea46246a2d267166d350661a87ad1a662d2c4da9245108248e441e90f50e82050c4da886506e604145a78d3b936a059497a8ce7155134ce3a387410a424a344da86fb09e632049b080db091e56c45a28edb168d30d63ba87ad0a8e1d1c3a087370a420d6c61a8d33251a2fa40a1875311121efc41892d917ba34e69798c609a6730d41ad85470e6e347c3a988890f7e20c496c8d1f06b6151c3a387410a4254bc0a189dd13b64bcc6404d1f93c234560a18cc7820a4e244384c358a8e30d4636931913c131b639b92ae986b1d1c3a087370a4230d46364ca7ac5e2f82636c35b0a8e1cdc3a94c3586b622243df92af2c5e591c5f080db18c11eb63ba87ad194e331c51c897d14ca34545338d1f18da30d45254c6d9472329c3d6897d1a3e1d1c3a0852107124624b6d8c6c986b29a429f87070646120461a4d1f917622e43a387492c3e61a4a0c9491142a31941c48a4b034e0c7c7e34d15917622e43a38d1514d234668d0961e9a2b33c452597ab0cd619f4baf8a6099e313a49c0944c99433284bd54cc7994e1eb4290928d12f9327e38887470e821564162991f19ae1f823d6cca714721eb464f8cc699cf0ed41db82a506dd1d561c4992d0e8e1d04b018c930eaa1bfa663ca65117222ec6638a4b19a30e24b014cc78a4213f42b5846d020a1c44190948b0f8e1f2491c87a724e2124c52f8a67331a4e7c0338a14993f1dd429f87ad1472327c52594c114c613dc45d88b90e221d1c3a48fc30e6a) (ReplayFast.packedGroup 6 0xd8c30e836520122bda30ec3af06ca1874a464ebf875e0d949bd91ff19be33849fa461d8c3a0d9475f81d1037a074c0c08a291352037c7e38d8f1d920154adb4ebf86ca0a549db89a88c3b0d941a5957b291e187475f81d1037a074c0c08a29162e0a84b178e171f8e363c58c8b1500aa00e49e7807e8c3b523cabd83af06ca0d8c1a5809d1d0a3da411681d1037a074c5148b172bbe3f1c6c7962f0ba604bc0998b1522fa12bc372861c9ed30d941a58ebf852a28a458b962f1f262c5419c8eb18dca2c6a757c0a3154d3a7e74f8eaf1d620b648004eaf85be0b447574e9f9ed23afc74f54a5802e0024055548f875e0d94a46d5ab2026454493b547f9fba0884705547b9a1a343c8505465a052513611d8e0aa87b562427984f902c9509ea7a8150a847407c1118fd8a7f7001cac6537b9bda3dd410d8f649a470ebc1b28d211f26404c691821726f63fb49fac7650ebe42829f1c12f007603e29e9d04f1da60b7c7d152d78f164b5a6dccdb927873c8c16f937b1c014f069a9820ea77f06049dbc3371f254ec699d83632a8d4e061d78f74a6f741541178f92a6e34dc47cf82171fe94dc610e954ea6b3170ca43533b86c628e41b28a2926330ebc1b282852b554c3ead58fed042e087410d8f9320aa543c70b524b83d2492a97bc03d03354bce16282c30b32551296bcf710a714aee02298b8a4ef3ae4ad582df10be3dd2934c0a330f548f619d80df09e2537a901c281017e36ba8ffc2811e4608bc1168e2ca383161c9d851b3a6c215242799143091e01f2069c01101a6519a8c1cf49075e40a2898cfc906c20ed27ebc38931e92b7e033832b330920d641a91311c7a152ccd580b2906b20d41b08fd705520a942ad83b507120dcc3ab8adf0902580450a4adf971a2874575814329321bcc56f515d820a13aca115131854a2b12878c139021e593a7ebc2a9054a44c48788acd158a19bc2408fd71c7943c61528acd22620aa43378f4b1c7a67dc82b993121e144c615482a5158d44b62a58570a1e346742b893730a9a1bda871c481294a42422bec4810afa4242857d7b12ea9400e18885d920051aae24086aaa0b745dcae94f1b8e1a3b2e39c810d214920d641a83a9054a2aa474bc2d71d2e45441704e979d960b5e16b8e971e36416c16d96df1dc13a5e16882cf05a63b94b6f8e9685af3c8478c927705ae5b7c74a505b9e323c6c16e8e92a0af164c8985037b0364992170c2e11e423b9416f8e9685c340dc77182e11d2940de16d82dd1d1540c6032939ea00706cc0da871d307d3b2e88080091a7122968228f95114a0b7c8a88eca914b41147ca82d1206d20d61528281076a09441b2900320622aa441a95cd20ad20d64528834a0af63647d188e505be4544769503195961bec8ce8756a0070a948018f38a0371d5c56550039f924f7c38a95cd114a1dfa7edc13f2d593f5ecdc8f3e9f931c4409f877e9f8712049354ac182225f5a396c7070e59237609f91a48eaf1d5c5598ac51592285446dc1432ecd1d5e5598a15158a1d5c376955915851d5e0a19249159a1c4446d88dd155204fc3ab941f0efe2b0c335837321264e744c998690db247fc3408ac7158211d42584fbb827e67227dbc54f28b53ece8f5860f2bfd3dbe051930e9ed705a409a4f2f8f421e9c87a88433086055a793c4fd2b6138266f58f731fb608847044b0da3ca486c5864effb0ca0c5a778ce111f0a08847f34ecf969e0d345344ecd87520842759c3ab042139de0a195849cdf6004bb64e6586f60e045c14de99bd637a47db8f6e9abf2654878833d064a273a6a4c4cd21a648da6a0c2ab33121cd269dc54726f5339e028846119cd34e6176969a9a671a44ae54d1f8b5a00c41e24d198d224f0a673c09501612656673899521e2267a673cce7156a0cbc56b4ce7864e43c455b4cd78b7e09546b8843504aa444c88581f30829327e2d581db211132762a9844898db3d342198427098531960138dd91e0a08847734a918a9a592a4d2c4f709b525c62a7933e925f16e40f9861a921b07a484b48ff8a82623c0a548e5b1b2229e7d182d1208122963a3871d2d525eac2ec81b50022045ccc048398e8e1d248ff95608fdb1edc25a99448f5b00149f1478d9f260b4c7c24775adbe1e323abc4df21c51be60d683188bfb039c06f89e888a3001c9db415f8226619418d413f8eea1eb409f873702be11445dd8b430bfa2ef49578bb9338a114409f87ad168617f45de87752a5e27522fec13f08a224643a3891702be2eec8d087110eea1eb45a1835b0e820dac7e190390e6a2ecc4ea84f709fa1bfc06f8bb701fa2ee42e08ecf1d9a0fa49b8445182be1eb43ba84510df21d5c5f3892f12620d6c3a387490e821cdc29785210ab24abc5f7883913be587c2829869193e23942fe941918ca186c2e786ff06e60e245638103299a2e340d3831f0fd920e639b92af17de1c440a1892f12621564275939d21c60dcc5ef8cd70aed1d5e0af86f9125e24c422887ad0eea148494689df2a5e4e744868bee8df31d5ca7487570e221be422887ad0eea1d1c494892b234240e44ee88392fe62e2a41cc71112561d1c49491a1207227741ad948f33362f723abc6f90eea1eb42288757023654bc68f47bf8cfa1e0c26a949e8eaf0d6c29087570f7e277493c814313ae584478189da8f7f0d6c2a38521251a))) (q (ReplayFast.packedGroup 6 0x3f741178ffe9e273d9475f8f749e0b002c00e80fe826314142fb919a825704c4c40812a9d8b082c106800f002e16442cc81b505920c42759c011000a03fa6e7c541332e054406d809d026a373c4309907007a5a7a758c08f2bd93a9e07385452c264b626e7cdcf1cdd397627c8ca69c5f5ba418c80d1286937c69b88eb09bd74fecc4a4ddf804e37ac6ef8f129bd7009c7824ddf842e3b9a6e7d0111b8b32cc6c4cd891ea23b9c1168dd89b133b7cbc38dce9af737ac6ef4b3d81d60eda180c363147203ac1a5814301460c045a4919d169615040a887b9107e1b94abc8b4e8603050c2a281510f6e1eec87a923906022cdc59e8b4b0a9a55ec6d289b5168a0414a724b3d8a8a05443dc883f2af256643058b4f09022d14a738b4c8603050c97890932cfe2d4a075c36506c60d2c75980eb05f64ec46f8830115ee2d4c5a485450c3b4bc40a18b3c860336246bd957b01d60bec9d8836506c6187487d83ab06963974827904106020b4cccb8b169b1335ecabd8df101d60bec9d8836506c63acc6c48dc51c5e2f945f680e7014604349cd4e2f870a03aa6e2c385163d36261c28b529af703ac81a83851c5e37141b18df101fa03ac17d93b1075635ec76280e1169135ee71783631be203f407582fb06ca187487d83ab218e3a9c08e8ebd1af60bfc6c44ebd807a5472753cebd05fe3a9a863ce2f06c60eac6f880fd218e047476950c786c60d9430e90c707563672717cdc506c626d26e2c0eb05f64ec46f8836306ca536c07e912713b6039c0518dc51c5d449e19080df1d9140d61b18df101d60bec9d88eb316a627945f28321262137c607582fb27620d941b1861d26ba3accce88ca709f213d46f88b5313ca2fb45e78321020e15049a14df186c60d9430e8ca709ea13e426e935d33a21b9407582fb27620d2c6f8903513ba037ca3987af0f7205540a550358a8240d44f08bcb0642041c9a150358a821c3419191949be3329c27a84f926ba674437289b5168a2d2c5a781070a8237c49a14ca78aa2669a075c3650c3a547c1b2903514520d9481a8b0706ca1d3481a845f01d60d8c30e935d07560d2c6539127162a2c6c073987b10f60552893c551095e217cb5f50c7807a079c0cd4fd3846a3f4a81ac0eb1cbb18741b2885f2631371630e83af06ca0d8c72e821d0ec24d646e24eb7a06a086c1148eb6a06b36fc10e8dc4a02308341058589336d37d66fa90109cbb4d646df4e2f8c3a0d946e380432996513c0478e2e81d70d941b18af70c3a0ebc75983ab06ca0d8c51c8b53050a028c1c38e0501d63972653cca72496217c1884ca78e2a1cd442f84c931d518761b28363194e187457b4df1865e26d4abd94e31695187630e83651be21d8475f8cb31ffe08bc7b24ebf842e08747d54df18c3a0d948ff8ebf10c236e610b822d1bf9187630e836307560ebc6f8959e8c3b18741d790c704060ebc6dc8df11a1a0d9468790351ed1431e1d78db91be23acc7048fdd04f640aa81ad12725c93da6a3f8f749c1318a435691529be336e43af8765075e0d94a3d4db9875e40a41d78db9289a4e026efce091bbe08ecc844ddf9bbe088c6f84db99b723da2800c383166d3da61d78f751fba088c8c14eb1a8463db26dcc3651965348e07089b48f1b40d43c68ea4999701e430a8202994f0d946538a2926760ebc1b18d2319960b7c7ba8f691d7d332e653836514524cec1d791512001329e30e83af1d660d2c7588db91996329c90b87b9107e431c3058bcf00f2080c30a861317ee13a49db52178146052a863d6470f6e402687a8f4782865d92653cccb1b7215046538eb306961b947a39009218e0e1cc305009869636e466585412f3a55e27a3c9e517ee591c90b97b29d471ee490f4ccb994e036c6dc855b1d6215441d7836506c6059427c875d0ec2332c69191ff24ed332e06d94a52b124b8c88080ab1d3e3d1c047821d045e332a6dcceb1194e15441d7836506c6402406d80df2786277427c8155095e1d743b08db9294a5624880917d086e155c5e38ea308e62f4a9e1ceb1194e15441d783650aaa1d743b080a3287a4f0a804ceb11d660d941a59009285655ec4f2814301464f4aa15cbed028605549e9c14b0f6e4e2687a9764a18f1b944f050099d62329c1a586e52012050c08286d32712052a804c33b1a463ac27b4d4a522013ac61b28ca706961d3422f8b171d662c7c2a08eb12c8e036c1d5838727a53ac63a6845f162e1ee441f95791d61329e1b2834b0e9a329c22f8b172c5e2c52653c61d1d660d2c8048ca701ce2f944ed957b17ba15040a180a302a21edc3dc90f5107e4bc4abc860b17122f84cb38bc4994f0d8c1a58f6901fa55ec8638ca717c22f7427493cf8146515a653d269194e2fa2863c3af0c3a0d8c7b480fd025e080cabd8615279e2f745e28143014611f427390c6a79f0d2c43d8bc709c250aa9dbcbf30286028c24090c6a0130ebc1b1811b01be40227b4c3af200118761d7836506c60d2c30e8a15154e2aa47b4899301be348c19d8ac90dca402607e90019d723a943b0822f1db13da6abd8ac50a82050c05181510f7220fcabc8ac90dca58bc561461d86ca0d8c1a5861d15ee28e47b4957b169615040a180a302a21ee441f9579169e1b9484a8b489ed318747b48363136a28e41b28af7075e348c1a18b4f0dca03f4ac18b489ed3) (q (ReplayFast.packedGroup 6 0x276cb899612ac2b124c71d4bdf97be515e5f0959f2c26515c0a197430f9a2f9444c98d6a8af4d8c2a687412e7e0d2c1a894570ecd4d8eb9f835517c54ba60a186a7870e4d8a22bc67108f21a9c22b80c50c7a4ba2a3bd7b907ae51dc340561395862edab07c87f30054fce25c93f2ac0f05841da56018e320c52970c5eb25c143fe01d90ff00fd57fe03c8a2aabbf044409e4ca186ca5b02633c1130e3a0e24cba91892d4a32841db8c670769572e87a83872a6157261548fdb06c25a12a5ace2d1c3e089c6fe5463a88a52d443e535b8c260aac9ad53258e1e1bfa8fdd44f175538761ea847328c519ee24394ed0b8219ea5e2c0df24992e2670e86c52576106c8fd4ac3ab3e152c9468a632b3e276cae4849329f653a49028be1216613745e28069264a2e245618be301d64f52992c32f32552b0eacf95c929f6276ca748be114c6050c8598bc500d2124c90284dd2b2242b45f28343264a0e24a568ac2ab932f7cacf8a6313b643dc8598bc4ab3f01bc5ee559382865646bb290a32e094d8ece09362ab1b028c6ed55839966387a992c3af075642cc2a5849324a6671c263877f0f0614cc3a3813f0cf24aeca7a800b264a2eaa95dc6c908864aec2244839907258da443c4fd2c061c4464980130b2e05e400581770e6a186c03e81f88eb35fdc4438758aa9f3deca2380db00ca052c97680c8aa8b40741d6905c8ed719b43b55535ab46618ca0f55278a8e5fdc9509566aa2717a43c9c3d505261e4aa88c47f2d91537e825910117595276089934f0e2a47dc81c9151332551ee2409810a8d302f42b153c38a8253da997c0a3052e593277fd91f1dfd48361b39796a3f710743464c6785ce319a8fcc5053072583ca4e51e7a636184428285f72de9463e05c8f0aa1530aa4b114bd18aa60d943339690962b1bc43a08101265e42a4b1b492786c65e5a037c06f14c524968f398329247156c1bd81692c425c64032934e9097522c8fd97e48f2f156cb23870b82d25e7a384c13f283d01be037946881430a441be866f26c647449e1876f0d521a9c384870b0e7e169c425406f8a82050c0378bb706f602845ef943d052248345f183a3069a2d243738922814301bc5db814301421e5c491cbe124ca2486a15883c8f2f2edc1bd89230f2e62d4c238be329be2b0a3cbc71502262edc1bd8143124e248c2a08be5072258f48fc831517c61cdc2a986e70262478469a841d25ad02860378bb7124e248c5c4838b0cc643d441e926517c202845f290bb1f91028633190f5107a49945f0814324924644a3d8be280df050c4928921124e248c2a0811b17a22f7c6e78b8927622f9494e8be3293a2f842749755107e210442487b9102e1ea4ab382930902623458a9941018e12f4084810b0142027c03287870f2e01bc5a487270bc217ac7cd8ac280df463c19c988900dd52761c4850529263f226e7c541110243d441e94f697a3050c2a08dcf293a2f84a888be328462f941c496a50cd619f4cf48bd0aa234a745f29503b03655e2a4ec9271246141438a94e70bee323c5e2946f17ca4edea4e97649b9f050c5c4810d070222043e287c721ea1ee491f883d276e2f84a719755258e2f945f18ac32f2e0aac1a580eb06c60d946e78b14a76f2e2444087c50f720e040868143124e248c2a085050bee4edc5f1924917ca587cc348711307a183c91594390cd62f14c728bd0a76f1c8c49193b7316a2d241ca939b31ba2c52a7ac64b3179464e8c99708a9cb088c81454e1892201e4ca354df85125e12a68c1b52ba60014c6f54cda07e523e1278f62a91b02a4bb85469a8d2298aa3fc83d21ea5cf2a3dc6e716913dbe23e8f6ea8d70d84b4354699946276a931c83f24c5515e3338b14a87b0dec1489784a85743d4ba154238a8257229fed5670a325fda9e9c43704d54f0e14c961ca76f1b9c5f053b18902606c2b1539b81460d5c0a85243870e63226a0d2430e6914463088d408a1f144428753818146387a9b8c66f0522630a56ec14315b94cde25a91992945477e8ef8327266d3ece2488fb2a1ef11fcb1890f727294d0e65988f6861f0d84aa0430d861a0c3cc324721b0ca45dc390450f8a1e4ff299dc66f0ce2311a998c16b1e2d4c96005801906c202aa1e3d469078d4c6645c893d06aa245a988d60b086e4d8293bd21f1685492e0219882a2f70d3c8bd521fae9a2d42539c9c306aa25e22fec5fd14e625fa8cacd971f3a076c83451539c3e41ac1148ff29f033dcc3954f6789d64cc26f0cde11ece08d47c04ec19ee62a9a5d6cec1059e2eb2760d03d05ba3b02700d5471e3d36fe26284c70bbd35466df8d51023a38026fdcdfb203a5fa47054dfb9bf63fcc1188dfc9ee7454c7b98ce515f2404c0de8fc695f306fc57c51539f263dd40ee81c51aee33947ac51279ee63e4c7ba81dd1aed3dce7b98d8f03a2361a7b9c1d728d53d8eb4a8f632e1640727b1d51104323dd27afc3bf0782118c05b4f5b9ebe449c7ad821904663d8a7adcf73044e3d6a893cf5f2a4e08e4b3050fb811e093c3688766a18f540c0cf504186c60c045124e059c3238141158de6a06b0414c078829076643d49924ff190c2618c3b34e1d8d8a17343644e038016007407d96709bf7086c10c8e1e8cf714cc33d93329bef380c6fb8dfb043638726fdcdf71fe208c46fd4df7846608d410e8df69ea3) (ReplayFast.packedGroup 6 0x46a240cd1db072620bc40c8bf3212a1b9cb55961aae8b4254b0dc84910160df490951db97ce20661c99745103219bc8ed975c90330a44b0d8b77069a050c1bd881910755d76b85953301ce2d2aba6c71531d15d1e9bc8316ae8b1b9c417573d96f6050c1a6883b0f6e43d495284b502ad5b26b8a966d0746200487a96c8ae2711e4b895715869a2d4ab89c4950cda61cc3d0570b869a2d2ab64c6631725525e1bf9954905f20bc998d6a52e7d20be1c9974b105e0e5c5fc866f26621c54089839102865d9418c87c9034a4afcc11533197f22e44958c70d292d20be1c989e317f224ec49f80a181424cc444840a181c219bc1be84e530b61dbc25e8519256220bc41992d110161e543e080a12797048405d99488797111c22483cb279559f6c8197648f13152c3c4532f9dfe4cbc22f44a989520be2b30c48526ed4de626d91773199220e2a28882a42f3bfc90b845e9107220c9bc980eac5b27949b68beca27744ec39a553385220df4a1e9777074549f693e9296a9a306b40fd51d581ce0d3418e91d4a8cf1c54089991f0629201e337837d0e72201aa1ec66f06fa201aa15c4df1d830a44a2a43939d820e4c925d24b2e7d0e4e1c993c78cca5cfa760d61b1d814b4e28c875288d319f4234524b8e820d2caa18efea4030d9caa150bf8a3e0a9c0598e62a08b12142478c430e0230e2332c35517e9194e33286529dff0d441aa845e9df30274b8e4ec187262fa2303c5870c0e59ca078c0f132851c0623887009d47152c501c485267d11be0a580e113c10e4e1c98a0308dd37c621584390a7129ce131924b04cd280e539813f283e19d433e87110ab2128c50191eb207202dc2828113307204c41038efe94071c448f58397027e507c33c86750cfa3f24c2385050ab25e8c501801300163c1403f813a940740e435a86ad0c0647ac05b85050262081c501836b09b62d9c13783e299170044087946696cf098ca2e826694070dc40ce8a031d8245e447b4a73872e1b9c31990bb2632244c31990bb121604345394aaf82d25142539c3970e22611c81c89132e5618cc85d817b02ee151464581430ef21ab435a837b1be24c8c76087c51d460992501c2631eb63b02489c5593072412485d446f872653a423746b98d721ab477c939888df0e4c23794d912265cfa4fac16d1e51244e373961c91bb197c361446f894603f47e48373072e059ca9988dd027e507c33e871123d627d43f689bd137626e423797ae91bb04fca0f867d016e0d3453988a124011f7eb2589b48c670f043ef46098026002c03e90be87271c442ac839714060e4c3048633027e1df45578b8d022660e4824931b19262374489867f0d02466c367836b2d4a0c5cc0f828f2039244e5578b8d0c664c6c46e8c931f920dcc388813f0efa128c2828687122618a42a6969106961fb45a64aaf8c66050c388813f0efa19ac7e483730a0a198c7c887c9257e646c55798f116ce3874ad88b6c8c671414ad887110a0a1cd41cb8c8b0b9a1b9cb528c93016e1a1c2ce86290c665244bd181430a964f1c2a284a3029e054406d809d306e505a304c4a314060e4c28287110ab20e5c304813f1f921df496996410a9a1b8c92c838b2f4660e498d88dd0dae466ccb086350c5218ccb48836925ae0c5cc0f9045094253440f781e9027659ac13252d385461c441cb86091f92128cb3f836b07165e8c98d991f062e607c80e5045881261923f6c1430fd9244e38887350dfe2374b1647ed90761fb495246098dce1b6c1cb8c8b0e22141439a85e119261564ba58609209260e40a1866b05460e5ca48868106e602cc0ad8e630f920acc0f987a7257e4b44b7a8bd88c130e5c645866b0c12244a645c7110f06507c645838a922b2e8c70e90b31741244e0a182a30cd65cfc1aa891512261a04ba18ba30f9211e496946098cc61f2496882a30a0a1aa423692048727280c2ac83970c120e4c0b4942b269a41141c5542b872e5b24b528143171a1e5c9e3d42b0f6d248e915941e8727182426f8a030a0a0e5c2a2856110864b440b48923054612049e3934d284219ac35485e107254f1e2a284a3287a47dcc7380d123120dccb3f8c5ea08b60e482493c692470e5c37382a30902248cb304b758d0202ca304ca030a0a1c442ac8397094659f414781690c12044cc1c904931ce4d3c8fb93c7094203445ba831722ee0dacc208f0c8c130e5c3048b752e7d40b68168fbf060a4112b3eca03072e15143738169051e5c2c8fb96e901b659f2b85c28f0dce5c2cc698beaa2134424c2a570bae962e9ab7ac47904fe031c35481a500ca5c52b74c35517d55b261bd9892ad570d345a656a586aa2fc2b30c4df0a8a1584424880b06f60e8c1aa9660ad2b0e5c1b58f312cff0e5c1a69276a87b137c2a285611092202c41e90f50522198c1bd943d07460d3459f567d8286053c3dc9744aceb4a843a85661b1262e42b2ec75715c9592e073887a9407592c501564d89fa5092b25c3972c6f058ca015331a196603a501d3311406586e26f85452c7e1582501c39702da5cfc1aa961b14054cc69b6963717ce0a3c1cb93310566659c87b8bc6ac6f0e5c0b6838b06f63ce2b18d74717ce5d1c5e3974708e22f4ab16c5990d0d586e25186e72c35588614898d2ac3b0d544f14b75869a0d545ba561b81fa3a7407389b494e70d3453949db97c2)))) (q (q (ReplayFast.packedGroup 6 0x5214709833516d11cbe0508b8118760cd439741279c26049a397c72f01410ff6cd8974b07fa3eec15180f50142050cc8a917d01ea582c1e18ba10bd211fca1f87c72e853eee05082a3322a2b7459f43fdae960284cd884f3093640ec66e80f52c1650741fe8065179a17a41bd87a499bb59fcb9f4cdba6ba6742332c0f7079d03e69719311294a03e2050c3930cca02845f0466599ba0e4cba5814319b6315c33297430f92208c82293609eaf0274be54cdd8cca0e4c0508cdd1d9f2f7cce289da9af30f8c007814499bb0e4c3798ecf2e7d336e7818665872619945f449158ce6656a332c393014219945f049078cb620262488937324d19961c988090cca241c6bc8b8e920f0e5c0b48809120e223cb4a48098de6336c1c989070de63b3c1cb8169101224d449c891517ee0dfcba8893299b70e4c5c79191169d2dde2ab871f2f4124de20f917d079212440779140922b1c749909302911b4894b22480987262fbc1c988091d9e050c4468541126d20261c9839701422f7c483880902d2223a404c393322602845ef89150de63b3c40449158726644c3328809851e0e8c404921b27862232483c88d120e51fc922490787262782446c39317d112e6cc195d287ff1ba437686d907fd0e4e25c94e907250ffe388813f2e1d0e7e999953c872712e41c9839f1f760ffc37686e510e6223456e8b78911b1b94376888c87ff1b9437683ff06a25cfa446c1432cfe22323e5d9a521dd198e08b81ab062d0ffe37486d90e2a044c86e8555209260e43768549093613f409f877d26c24c6c97e86810d0e0ffcc328f57062d0e7e25c83931f760e7c33186e517e1198e1cf8b8d0cc61f3444c86ed2c8a2ddc8c88b7a873f0e7cba587cb120e66bc27e86e52b622e8a483c6e517611f2e0a185490dda1c44372813f21b6336c3be86e919ba1b643408914873f58841cf86e50dda3f121cfd6210cc61f2441181430a921bb438886e5027e436c66d877d0dd21b64147839f069a241c3408b6f21661c045b4439f86ee1f2c33586d90e22241c340839f16de656cc788b6896ef1bb45bb4fc58cc61f3444c919129a62e027ddc4b907260e5c2a49314872702847dd86e707265cfa7ddc0a126c514561698f1e8973145405084b88a2b028428a839702d25a527c8c6ed00dd3df630783c9235d3d061bb904c9af315040a186630f8a1ee40a890f5107a51a4c244ab1816e155c6bc439f967e2ac4192839e96ef0e5c7dd4b4981e60f3a49bc37b239524ceb2399970f7212d4931481986f2477a310c49b0c411fb61ee90d88a2b1bb4acf44b98dca567a25bc67d283d11be19394d3231612da22dcbf30ce22f6a1c9c34d16910d567a08fc486a30d341aa8b8082ff18ac33440a18fda0d440bf80a106fe3b3c25c8f0105462784ce28bee81431fb41a8817f072e028427f8143278e5d0c3e487cd1046226422d8bd707262fbc994848d33c90e4e3f6828f06fe050cba187cd11321f2495f8393072e0e4405094d30cde616c237827f0e06044caa8445b8ce63df422d940689731fb41bf915e88ab47949bf40a182fe278422a874d0fda0d440bf80e106fa12e41b385151592063440180a117dd200e32e953d054e5a3a050c17f0fda24cc49b80a08a2b0cf403392dd259d12e622f921726125f22237c17f171d11560bf89e102fe199425c845502fe1fb41be873906a20a3c1d1928b100619cc237848d17ad11560bf866508a912e60bf8bf488df05fc2a287b92196471423798b7300602741e1863d088d11560bf8bef01c254cc3f6435190321fb484a817f06a23b3cb0d43518fda2ddc40c817f0cca0d4458d837d212a21243d48f910cba1154335867317ae0a3c2a984872f724cfc5e5809d08fa031222ac17f0cca0df484a883f219620f48f2881f0ee21dbc25c851508aa2f5cc9f94ec9f23425441e91e517de19bc3b787372401115623b845496ef1fb4ba2881982fe2fa23f6c39302fe2fda3efc37b0fbd1c2e281957282ff2064a74817f0e161fb4b3790948fdb0dfcb8587ed169505fe40c94e902fe2ddc1cb839323b52dde1c9966d0dce2ddc5c886e7028652645f54b778e1658f43cbd27f17151c2e0bf881907261e5ca748f910e2a5c541cb814323d62ddc26f870b2545469e0b491f69f232e4c7c88b528f2f1b9c40c94e9072605fc8d38bed2426425441f87b9072e1e5a8edc1130e2a571c17791daa4270d545fc51a7acda2fb40a1949917252dde5bb8c3301ce0d348d351f1a46e47c28edc16923f946f6389870f0c9920be26a94e08fdf08ec6e947df850651521cecba9034e2b9a0bfc81929d220641c9882f02fe0e7437387de873b27740bfc0e1237a05fa171c33d259d05fe5f686e72e160384c07883310161fbc3ca8b4b06fa0ccc171811f073a4c2c0bf80650502397c56251d581c23b42417c3932c5a20bc8ea961d13c6425441f91c50a8a46128ead36d105f0e4c40c962d2dd22fac4ee837d105e200c909482f81c21ee4bca87390a8a432c8e298b732a60f0c31e8447090e0a3c5e98673251520661c98397105e20642aa84fd2d92476c1c886e72e7a2d348ea96ab1719476e41791db10315b2641788192c820e4c1cb96c90cde0df41c8907b326239eab64d1db0dce0a4427e8555072e0e44b6496ab8e2a044c98d831506321b5c3c596db26f207bc09d51dbb362) (q (ReplayFast.packedGroup 6 0x3c34bb282930f9a2f9c44c8a0332c947d69858ac492432fa45f6892102862fac2a791f492432d2c490836517d2412c98cc323171524865f496cf17da24845f544838906103a786d5451e194c2e19c904a9737294c599cb9b0e9a117c599836526164c5673c8f2701654c2e1b2957b26164c542c189b4a62b4d8427983652af6494c24784852a861cdc4f089d713be1dac4ec530b86ca55ec4e28a0d0b064d847818a092af6123c242930993f2487c4ff5235870a48d2599c0a1166659043728b43028602842478bb72c222eca599cb3f1666269a96fc0a117652cce0508bbd261613fc98487050286028496f866d02ae63cc25a886d21662ccc5d9530d81422ed2985c0a12c2a2eea984c0a12b622ed2967c0a11dff42cc5d94b9b97364b3c77f816128064b8eb1c86faa5bb49fc59b4effa56a278a41dc83b1dfd4b3e5cd99a913c94b0e87a971a87e317a41f84b9b967e2e6c71d94e90a8e0284b12982717752e6e5cd8b3f25424b0c05084ff24a6309461484ff2b6242cc607921f18054b0e96186faa59b605c3db52c38a9202845de814323e94ad666e981710fd47d62a3892106e63374630888901b647d2950c0a113de477c4f64b9b967e4a8427e94e917354a8659f8e3b014249d44908bbc973702849508b9b184a0e1473395b1181d4a8e191904ea543050c050924913922e3427f927d2b622e5241dc83b25274a8466e527da5be19b40ab9411097a208c44a93dca44f65ac5c651df870e24828eac6e50b053db608d8f6ca36f0cec825518d8cde19cc605514d9f9a09b41398e791fe64506aaa906ca17f0ebc7944fbb88ce2fa27b6cac301fa4752410c66f0ce62db23d7c0a1176d119e06f8d3b10de1ebc9ed428d851a119a3b5c7050ed5143e382866d10420f5428748218e0a17a441083d5289131860898c610e321b3c18a4effab0a282a77cc0a1122d38ee0508bbe99bb151c8c24be381422d0a5d0c0a117792cfe0508bc095bb44647314a5381422ee24fac0a11775269e05089d48b07160c56149218a8e46da37cc3232569181e38f86f8824f064430340f1a0da269c73c40a181e20e5c093811b01420d044fa472f82d21eca1efc16929dd049e0a183df024d114e0b4929a824f049c1bf876901e20e5c0b48a52824f03c456e973f2dd22fb405080f1024e1bcc5ee84e302860e5c0b4837b051e5d0c87a8801167e24845f3872f158a53bc2298bc6967f24ac494839707162e2c8a098d117cd2b76078970b2e7d114e23f845294071cdc9d5492181e20e5c4948b1490e7153cac4473fadae3ee230bc007244d049e093963f23bd0f7e49091de824f2774078c12701421c140a199a3024e0284382814301e25cfc77f873f0c2e2f541bf854d0cce121420d8a03014e5d0c1ef87cd0cd654ea39fd73f1dfe0d2c093837f0142050c078953d0e6e0e4ece093aa824f1cfc1c9812728ae03c41cb8e3b08da114a39fc73f01e20e5c71d849310e603c43a083971c7611b40a180f10e9a4804c9e845e90e72b745a6473f81e2049cb9f834b27aa2fca397c33f2619114e2a280a109c6050cba1973f2e3a1f140a393f6830711c42f4845281e3028459f833f0e5e1514078837f10e6050c9978acb051e2b7405080f110e633740c68215072e1da41c8837f02861c14cd19743302e2fc43e687b7054e22640728f6d27561cfc32f8183203d2cfe96680f08e5f049c078887317c51aa6271927c81e30a3cba586a90e5e050c2a280a109c6049c1cb8b3f19ba2e847dd973f06963bfc98c96a5128206341bd9743231a1f143e4834121961e9c95f92d12c3a152c254929309fe044c1608bd901e2121420d9477179a2eac23f8ef89f770e5c28f80b3217e0db477f8e789743050c0508ba12e7e5a94565833f23192e86050851f016639b419f8aca967f3eec0a185450142138c56e812707262cfc1bd973f2e864cbc3e287c921ea1ee486587a7257e4b4440083a525860d0455c89d1031a42fc5c6854b17420534253809d07864a4c8a68ba2a52719c4b7a4ba18696050c06d81472a9a540423f8ba0a49718fcb3a8b80a44f107c5d5521f88f2544a8a6c485244d3b3ea7a84428d530e4c767812781421aa4382814333462b7409386f322991aa60938add0de6492c5a944538cda1aa4431881f23ca114a8a6cf03169907060e0914ca2f745ec90f4d338b4e34ca6afc3971abd377611a8ddc991f1c54647528b8e3a65d2931c389231141061b29040993f00a464f4c4989b23122912c2ed2d45485e015989ea42716acbdf4b4989f22d22210c48b0841477e93280a087271c8c1c951db8cf219d433e80b70b49472e2e198f8a35f6244b41451388f2144a8c8c503325d34d669a98daa3170f94c50515f88fe4ffa51bc2cd146d45063a0932ca09b3d7cc92504589a65492810c1bb20413f16151996c9f7764540504d198b9234625d8c47327492e062a39292824f049c8ce472fa4265cfa1fec81729090d4617a917c869b1ee4ab341279e064cc42a480a107fa4d84236974b024e0a8cc8a8bb1335e2e8cb9098cf1741049eba580a107fa4d8423699b109e6044c151834d01ea582c09d83c300ca1014ad88127335e2f62093c12718750d369b0848f07fa0284ba5936108da1cbc1a68351319e2da2397c14305460284397837f292e0e8c86f80db100a12d4b0588170786) (ReplayFast.packedGroup 6 0x161c0da52cd8d2254fa8c0d1810c854ad61368e791f9a079c84b52a1a03a387c05e9066a47b62a491e8ff2a4df0f942d68d1f046a205405e910f10ba419c0448e7924de3fca949c5bf04aa35c2887c031221e0f12937c40b19ce41a4699906ca47b09b47e692178ba607a488c8e78a42b455473c51f587d20f128efcf9d02de074482551d583ce570a8dbc5cd03ea49ba8c0c6271fe545ce0e5904aa28702ec833512b92423fca85fc2931525400613d8ff29edb10148314f2d92ea01a450c4ef585660eb4c8088349dcb339c73c4ea7a0c6485c8334e9b860606a273bc46121a93756cf88f309a2b00e4b5b426f84de4da266ec2731f99331ebcc8a7a98c72974536837914950ad610a82b4987b5df452e4c2db13241a2615c54d2d21305e3378b78980f19bc3388c3c974709c47f94b9bb3e239e25bcca9f0ce22a325b7c38714d92da61108e1e96bb57147e640f184da09c40784b33a2e614e2598d77f14b92bfeabd8a649387026489549c1a0963e74c8081d72b8a365a490c27120d922160138ef4907718dc3a541538a8a5d4c419882d0f82221496981528fdf009c74d45c1828649f22b6cf2d0fde3b9207cc2150561030e49080f9018614247b685c10236085441d80a31c3e27042b6917c9383046c5b280691b2e229601c8dd49077085441d80a32622387a07cc9210a12030c2e080a116b6046c10a80a1114a028c7688e1f01c22d642a580f892431704061811b0a12037c76888a5842a20ee22893cd270114262e082150a1220ec18083688a13030c08d80df0a1220ec075936b0a1220ec075919d0dca030c85f8f2890f31ce443c483b966217022b6c4512799142659985c086e30854180836e82ab4bdc0cd80470269039e63193788187030c5a5883b06e222942b680c30b8208543728ac301ce2484a4e80eb02aa1422452c0c3169620ec1b880c31382270c56185511149270e0a18ea717d122962e0856d042a1e8c2b684f90b82030c1b8883b1382270c4528b5d15fd2296b4c88a496bb08541d68e1f19663d8a4e1c0eb15fd270605185c09243030c49085c117362e2a4ddd5451e6126e6191904a9077030c5f585c10b0624823d1c4f9334d160e9668b808adb030c4ee450f870e4ea4bb245099c3e1e8c768437194a6030e49085c106e2030c28483012af615340a18215216626e40518e1f01f22b0c9ea8545137e054423f87b720ce43d440f8485282226ea284d57b0a122b0c07e858301ce03ac74e4509aaf6153410a919d01d64e0407cc4f301f1030e41d81612806030c0b084ff0a96494c96289fb0ada11b42848b3f16f114265a18b6916de143c5be40c381862d0c0b084ff0a9615b423689fb01462e6c14d85092a9e2e8a061c16109fe152c2b6846d24a6028c5cd8b8d1ef6511c06d806502964bb4061483b907627044e194e9168626fa4e0c83b29d242cc79389f313822d0c28489fc938353a45ae483b9076270c8ef89c09077050c603883b1585301e279925316ba4d84ad8846d0a122cfc4fe4b5d967e281a1b8c9210b820dc460b964108da0284a74848f090a1b946038b5d2e262d5a603cc2b028602842848c072c222fea615c14301422ffcb088c14982f0dc460b81432c2a2f7c2a280a3259a054260bc3712c2a028460b8b5d16be0a6c05084f3216656c45aa818316ad305e1b880a31666085466d84f30aaa387ca5288730e860b249054b9b82864f1491a87b70a164e6a5a1c7392fee490c43f437186e238eca74814301421ce4a938bba86e31bec95084ff240a08541b88cdb16923e740518e1f087602ac835808f2fe12cfe9498b80966708541b4492192422fb2598c21506dd2bfe2a88215198a3cc46ed875d2b1120265a4880892432cfc4f28161280655ec97147a3a94a55f2284c143092a1e843d194130f7214249cd45c1924217045988b3315fe050c22f810519ba4e2c43f4b33962e2ccc22f4b3182862cc45828cc708bd170660b892116862e6c5a58c2b0b824c541b28b508b8330ac5a883651a2a30ac5a8855501b60384561854909e6582c9e88365023630b42e08d97023a412a2e0c5c1077a126c8a1840500fa550c00991150e3e5592616d001072a4172615ccdd2b9621fa60bcc2d12422d0c5cd8c17023639dc6158bea9cef24845a18b9b182e037cb4c8e77217f0cec5f44f01a3024e52616c92116662e6a60bcb33182e046c61580df185a53a45f84c17982e037c68ac11b1e01305e1b28bf501be305a5cdcb5312422d0c68a8b9b33362b0c3728bf8a037666c5614b9b81be046c5cd83651e033b4422887ad015a39e25cdcc5d1e020cec5cd90bf20253c068db8c5c98570d948ea4b9b828613c491e80b921592d0e49080a117362d0c5ad8c2b18265c048194c2b92422e6c5a180a116b62ccc60f86e501be028460e8c1786760e1c73b4b4381422d0c6158b59070e3c025a1cb4318562ccc08d99bd0142657460b4e77820a050c90a80850a164c72616c105070e64742859214968702845a1811b185665744ed4c2b82363bea5cdc921023602846108b6311ce30ac5cd99bd18592e6e0508d1516c52cce1c3939c924324845cd8b3317da39dc3728ac3028659f45a54e77a56a2faa501cf73203524865998b17173624845618b3317d239dc5a5492197362ccc4ee8b4b17d224845f681430aa20d948fa82a52d32))) (q (ReplayFast.packedGroup 6 0x418cc4c86970b52680c79d42718062189413892931b2e09540f295a11c3e02ec83386bd055d09c6312906d00623e74138857520d233747e68e791f163fcc1108e1f087610fc699906720c6205434b83e910a667fa699c5ab087610fc8339063006e47d266ed06d0aea41a42e48f9d0b5609c431280311a663fcc1108e1f087610fc83390630d2e00dc1f483c5102a214c2f98e7919ba4652699c62510ce00c242ecf8b1cf109c67ce86250aea41a42d58d331fe621747e681c304e2387c7b6952b0af509c621d843f04e2419a42ec6251baa365c42e803103d64b8c5534dd5993e1f543cf88151eda3cec6ea4d339f3a15d442e8d330c493756831843f1c3d34ce7ce90690b56093c3f58e1f010e00bc052879d0fa24b8c844485d8c4a00c410a8259048a387c7f98f6d0f3a1f44c918e7922aa4daa312c03120d6189442e8d331fe608a41118e1f2dda3e72699c2151a6635c42c4914f1cf134ce8358f9d0476375242ec625042a41b483580311b2e34cc97b8ff30452387c8d590690b4e43f498e885ca1fb442c0f299209a6741ac3128f9d04463fcc11d82152b0521766cb92cd20c5189683580310aea41a4312885d1b2e34cc7e699231f6307c411f932d154d34ce01e81f11a5e34c402a8e7922325adc03f95d10226140c8bb485d8c4a41b4699885d0f3e216c88680311e76418c7d899231cf208fc9f74fb180620794888910b1fe6094c70f8089004a0292312d06d1a6621743cf885b0fa200c47ce8c9f1b2e18947f98e791eda387c66e99209edb00bc89f4cdd83d60144aaf97b92ca51896699885b0fa23e7464f8d970d2218940188cdd1f9a070cc778dd59c3e39e41218fe299bb3e7464f8d97006207ac8b888591c3e4b8c7bf4cd39b2e1a6ec7b8e788aeb41b42ba81bd1f9915d6018827d1cf2375482e41bda42a00c2019c24325ed00c680e8031037a00cc2ba869b04964ebc73c469ba56a3fca018c033299a3e7480e8cd320d20754018906719ba00ca0dec0330aea407483681bd042a533401e85bf26c506f680e906d174600c483681bd1eda1b1c0199067203a1a6c1258a309edb00cc2ba923d203906f60189067006640747ce81bd20d2075466ec0bd1c3e10fc138d97120c506f673c901d20da33740de8574806300c42ba901d04e245e2362d28f1cf109c601980310b7e15d401e901d04e23fcc1259362806300cc21d903f1c3e10d483180310aea40748ef87d50f3e029473c8089267d06f60f798ba806740747b6906721fa407401985751f624074019857520da06f410a99d719ba079cb688e78837b41ac83681bd203a41a42ba80331cf23374028906d007a079c03f83e50d893db680e80330aea3db48bcd06d23aa485c7e64f6da0d615d401981bd1e9e387c7b6901d19ba00f402a81e700fd3db62ba901d24de3db27a7cf4f203a3ec68ea8fcd04da3fcc12491789e9f41a480e906d19ba00f4835901d00aa079c03f83e50d8a08547d899d68d8b34640ef904a837b00cc0bb85750b7233ec0fa81bd04ce1b142e6914d0c6a111c1de803f1e9e62b2362c1bd006615d4bf581f524261b14223803f080e1bb430f52138aea00cc0fa803d081639e48dbc05100fd453620591b6837b4074019857519f609247f981f52b9e4c2a019d01d037a419c01990fd817a387a019cf9d203a334c0de86c920d6419c350822f006643f41318a30a1fb18d4aa091788067407483481d520ce08bc2d7906d314a346442d83e507d21f448318f8d006658247684cd3a03a4dfc8a641bda0d640747ce822f19a6387c135802f037a3f349bf90690d3e07549098f7f0faa1894313879f20da3fcc052808721f906f6017901d045e16bc0de8574a6ff66442ba4cd3a0d640747ce822f0b5e15d421b9063006e334c834869f03aa3e343eb87911a66190c83686271dca3fca669cf9d006e41ac80e822f0b5e334c7e681bd837a3e343eb8791314e41b490bcee525d9334e02a81ef19a515d62ba8d97203a243421d93308aeb365c80e85752661188eaaa8e788aeb41ac311901d0aea0854ceb8d97242e243297bd3ef1cf1485e21b92f720c616b46cb921720d20784966d8991e765f0c9665217abce07a466e4575a03a365c2ba890d817e419a2bad06b0c46365c80e843720c616b4486921720d21a7c0f098990aea3cea90bd01d20d6485c83695e703d23f348bc92ed84da3fca486c43720c616b43118d97203a09247f98627121a41a434f88131e75243631182491fe640746cb921720da4074311890d1cf1485e21b90630b5a629c42d910d04e63cec7e6921720d1188e6cb901d0c464cc480e8f9d03a610ec21f906720c60fac9768f8e8c47365c80e9331203a41ac7ce85af045e365c01481d31f1a1f5c3c8937f20ce1a8432186230c4e23d47f9537fa03a41ac7ce85af045e365c01481d31f1a1f5c3c898a720da4dfc73c901d275e346c9c0d30b1fe54dfe80e906b1f3a16bc117802903a63e343eb8791314e41b43ea8815086e418c79d90690b9a4dfc1318e771cf14dfe34786b30c861894836536ba0d216ac971857aa6c7067c0f38cdca67f63dc7f953318172387a997cfcd265b0734825531d83c6412a8dbc6b3236d4c5673c909712412436486930a9243248480e530b84da3f3297bd17920d94bb610a8f63308a39e2971c1d92095334e01c8cd2a5a7) (q (ReplayFast.packedGroup 6 0x2a9c131857b84e6450473c4407a03a07242e584070af62a9c139906d0c4607243c7457ba03a41ac10a99d7046a387ca4195e4880f365c835901d0d3e169c48641c580663f3480e906b0b8e071455385b71b2e101c2bd869b04cd15ee55382492de215ea203c5b71b2e41ac80e85c7038a2a9c7ce826b0b8e18641f284071f1e418a2dbc5b7203a41ac32393310b8e07143c7c5f1154d1afe86192448c8f41ac80e85c7038a2a9c80e826304e641b405f8e790b9a39dc83346238c46099a30cd6531cf117ce02991068b6f407483585b720d21b2436181c90be618647a78e1f046a2a9c77282668c3340740e4906b1f3a08bc5538ee504c517ce34785b720d21b242e5901d0392169c6cb93310086407473c85f1289d169e6cb906b0b4e40747ce822f193e2a9c3eb826b0ffe17cc21b98988b6f40742db86191b2e39e4835901d0b8e2a9cc7b96f104cd1866139906d0d6624322f8c24925d9171e10a8235045e387caf38f9c8b6f40740e2c1c5209515ee42b8e5a869300f4b4d423faade02ca0e0c7310e664bec12c41a9842a02aa019c23f1bae00cc70f8fcd004a070411f81a90e46375c01280a10066387c7e6906b1f3a08ecc778aa70fa61e3c1598ef5106a417482583030692046c0b2423f8d1e06a43918dd70066387c7e6906b047e3e743c88f8720d2172c2d385f1109e20dc2d3802501463ec48c0423f8d1e1c8c01280a1047615ec553906905521afc3078ad320ce11f456741a99bae00cc32381a91c3e3f3401281c185023abc11f8ff305663e5c41a41a99bae00cc70f906b1f3a08ec553826931de1f3c3ec87d5102a191c6698aa71f3a16bc7e6804f1dea4174825827d060641b40e081a90b8e41a473c86191cee16dc7534647a0d600cc70f8dd70c8e3e743c8803d004a02847e6904b0b8634e46b8903d05520bfc7988ab51cf267c418847919c3e365c01280a301762a9c833823f0d6e648a323c68f004a028411d98ef0b5e2a9c3eb82a90f222b4c56b8f7f0c8e1cf49434dd79f9a3e34c8091731b2e0a046eb823f1fe63cc41598f9784ee55127c6d9011f9a45cc6cb8f87265a41a27c3c6b50b724a64c914f77807a4534205849700fe46dcb494f6d9da21d9a6acd1050d1245d49d78d589ea714848904ed18a424fb2312c5fd136d00ce019862504860aba56acad501422872312c0331f9a3fcc15782531dea1892019c03332461ad48358001800241a202fc05f1f313aeeb4984969ceb102c0414e718e6a14040414e53ab8a5eacae84e478b72447271fcfd51a2d365631886849ab3175c23241c39ab2070c82381bf1f2d36461d68dcc8b5716ac83083ef1b210226044910e8b570fa41f58d94838735640e681c31f0d15ee2e585ab0be2556c2bd4dd59cea36b411d8e3e9b17618c3be49a5893626926accfcb1ea607647df4b678c6a50022bfd69b0afe2d9a699c98f00d22a1a68fc133025a136a014c293005102060078007010125c64b8911299bb611c0b24b5da63605922eac5cd0baa1cd24dcc19b0dd6067a433c55903f228ac763911e841b0854106485d8baa1a3242bce5304da391a017c02f1ab1214601e95f28f3f440c18b479dacc21314ad846978eae28820b7c0430096112a02ec0af02de0172321c4cd0a5e1df22efc749245655840d6838a8b93131426385df291109c6029807a84b301fc0418505321505be02c80ae810f021c6ca81dd208d021e0f081df1b1500c62d78f7711dd00be05f8e7080530a3c53b4025806209c4012802904aa1ac42e48fcd2c863fcc140827713760ac2014c271006227047ce802504e200c40148d97010e3fcc12c8e1f005e08847b6879d0fa242240b785ab20c641a40fb8407226d096673c82591fc500a601880291f9a021c7f980a58d2e39e2043c02510ba00c2014cf9d005209c401280310bb267f420d80871f7a06d40f690692096219c7f98dd50442387c69988150faa062416f82d11da2454481e4087804a09c475d8e78804b09c4018802520d2021c0528856810f021c018827120d6009483480010b4e02946cb95c503e200f47e685cb0d8a419c223869d0b8a442c94c82151fe6189c3218e7910b60144428807f07ca17ca052c03104e241ac01290690002387c8a18e79251e09c2043c02520d209c40188f9d010e46540e18b5c810f00c4138906b004a41a40008e1f005e08ecc7787d50f3e3db40528ff3010e1a2a42bcd972b8a4cba000c0011f3a094c429c043289e39e22e4c1e5030b425c73c40018b923fcc3138223037a365cae28fcd038657147e685cb0b923fcc11186270b4e39e4028955f08c2419c34e864310ae216c3ec87d110a23e340c285f1000226e40d441bd8b4e327c3ea87d7102a1e4479d864320c61a7421b9066804b09c401886b50b9a06f47e68853004a337449791731a3d33760128031138209c2012c03104e206f47e688531c3e173435a906b19ba3e742dc81f3125e43f47f980251a3f365c8a68407088d00960128d1f0f3a435287ec23f0c6a431a86ac0890452029268fc3e5221a347c05d90630806419a66ec03104e206f47e688531c3e173435a906b047663bc3ea879f1eda3fcc86a8e7908c225c48338447017600fc6cb48539cf217247f986979e6267c4312c27720b9172631a885884e300c431282711cf23e2cc9145758b92365c21d843f20ce) (ReplayFast.packedGroup 6 0xfde1fb80a113aa0fdc5d083f7014238244bf89f5159e2ed24bfd2cf07ef382485983f712fd3826b0a8d829baf0f5403484731dd5374e9ec92709b07152c6c18dd321660d2c6eb8163233a276c4ea897f01c2220c6078edb180525fe537897f14f229c45678a769baf374c859849326c22ef44ed8bbf1bae0d2c4ea9251252a20a428b8bb3176a207c9d04dd794de25fc538806908e6367c6f28e7e9ba7152c6c180a107ef29a46b280a121660d2c1fb89891302487c4c143f7868213c46e980690b5611fc90e83f70bd24fcc4024dd38142372e8598a5e9b23028452f4cc7998e29da6c1c48502c615c26b2c16329f535369f593b49a370284535405780ae436268cd65529421e7a673c4e501c2661c0a54cd389ca03840904c9f89ca66740709986986b11e40634be1814229825d1c5e90f492e66242841b294d2cae0a18b4324fa2caa029c0830aaa126c27986f50cca01f402996f905e6502242ac11b10aa0cac5cc4b9b828639240ab8373295116862c785a10ded2b3e2f48bb0956b1edc3e097c530ed2a0e5c0973b2f7527065238aa106462962490cb3f13f124368c696d480b3016408c48579ace463c6e84853a4ea2f02428c3851495213e0fc81ad213d20de0a187392a4e26a240ad5672aa61eda409c48f23dd201e38393268fff028453447d785ce0c523eac63f05325e2486f850d24651f4e0508a6c8f9f0d2c4034791979645f45f0474b8b22164c3a5468588f24d1a2f8c0a1147116ae0508a668aeb1ce438296692f9909ee0508a4a84df02844be4221817a35320f0c0bb1b55054e42a899481e303840a940a5950601b44c5405b986a000600080a501e2078435882ab0d760aa4836906904de2a9c73c8f8b00b63fcc7ce82210ae909be078800103c21aec834931d1b2d07860788281014a00040f096431fe639e484b915500b641b48ca8791055d07860788281014a000473c8f8b1fe60784836827b1e6107861528001285217c494e8d6481e309bc078901d1b2e0004357890c81e300040528e790b5641b480e8d9701e241a40f080b90aeb15d470f45ab8b560eca078c0a501e209be8368e79203a00048738ba281e3407400083b31c120e2413780f11fe50af615e8344814b39e434280011f1602947f946859cf23f3480e800104da439c7f9405b83ca44642ee85910b7e09540cf8007212e016c34286690d7a4ddc058468583ca095432d82ae8b5718a42ec8685071250a21eec5ab07b91e3e0508a808be318a48b145dbaba6176c02a8aed0be239c23bdc5bb246e47aa200c401283908fe11f88c88d8b308c0508a9a8d6727ac1978b968d4352940a24623ace248222dbc5590ef216da2e3c0d505850f768328d9307da417a11fc0a112a9074e00794dc8393663403e407f8c22183c03f41bd88c61dec1ee9488830b3e547f782211c3100cecbd8dd2800300cc00098291cf100c611d8e1e804b08541564001a0d634c4697803300621a3c0008025203a1a7c83481e90f1d0096000803120d600cc0f28025030a41b2012c1e50d1e34c469786910f1e41a2000c0310d1e3fcc01280a120d600cc7ce82230002407413186a10d3e1a54587906720d241b41d98e7922660e24c984001806241ac019800103da41a4348869d20da1b14833400185023fcc8358f9d044600cc0e481bd154e20d41349545200241b42e380008393680401841bd837a270483641bda0d600c40198691242a41a2018c033037a00c40f281e7203a365c73c9229266100c60de906b1fe6189c0198f9d044600c41318b19006641ac7f98627037a3e741118031203a24840e4823f1cf107260f786b3121a365a018c1bb03d600c46cb41bd837a3fcc98a8032837b00cc0c2803320d63fcc0de81d3039241b430c87cf1a6234bc825878f20d2078c6cb95d10c46574a3c7c5b900be578230cd06b1fe6085411488531c3d072631382a9221651b430c81c920c641a46cb8e1f30a616b4114881283a741ac7f980331f3a088c3c7901d04c62a9c0e981d51b2e6644834478f9fe63e740de878f20da27040de8ff320d63e74111878f20da00ccae28d970c4e00c23c7d06b044600cc3c787cf85022a9c3c8c83504f709ecaa2478fa096075c0ec8790837b3fcc01280a100661e3c0de81e503ce4074ceb8d97161e099c73c89211a3624320dec78f20d63fcc3138025014200cc7ce8223161e09a413181ed03d641a40de8d968f1f00cc0c2878f225640723c8d0692b9e365a3c7c033030a3fcc8368f3104f62e6c82e469b8d9659e2323c5d30499021e04390172016078c6c1405f8ba62bb4030805e8c4700f402a8851316601fa30cc1e51ae2161cae941c98392579400792d28be34c6ccd681b88b8f07b48aa85d302f21ad4aed8aed002a171c2da946e8b8f67dc34490b7223915ee0028dca80673f34019901d0af6171a2e5c215041d171e0199381203902967e6828104ee26ea019cc3500660a947e680a525ee3fca0e2c6b3038909260478249299516de29c80970d15169e3be982f2501101e6c88e208393094ca6541c58b9a39da019c03320d63f3480e81c520d2072420385a7007a16dc55385c704ce4a8473c8ce7236e41b41f28d188b8f407483481c9154e17c42d345b780663f340e29069080e407483585a7007a0854ceb8235033e520c70f45a7a03a07248358f9d045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24549f09764818b014ccd48a5d00a613fcad88a6107aa168402984ff2b6202dc2a5856b08da66a48598459054629a438898310ade1e8403280c5013a17243a086e7269a0da43339425234a0e2cc1c91ed23365824cca45c98a96014c27f856b08da0f5422c82a3069666a42d08a690e2215bc032983110020dac17a91ed2efa0e8a22cc05309fe494c53343d58a96014c27f856b08da56c492999a9216617245378a7114f6331c1ea8459104e1f341c398568b93014ccd484ff24a656c41a58b310b562f841518685266916862e485a10142014c27f95b1335242cc5da921f25bd19b60a180a3274e12522efcc0524fa300a2e4c05309fe66a492989f50b4112fe1ea84ed021a1c1c25f93488b43014c27f95b124a642cc5338a61243e297a2b7d8310f4230d2289caa1014230a222dca8b0142303a20cc66f08b50bce2ef85c8852b13f439a4157acda214a029c54b2166014c27e94e90ad656c42b78157075e03ac1d58295016e221c236855b069610644ef80c306c2278c4f2814305e649f44d54419931e260c4c484191319119e3768ac2852b014c0ab854b09fa15bc1d594e9216656c405b83af110e0a542ad834b01860d2c190c6ed20350a562a5805309fa15bc0ab83ab29d242ccad880b7075e221c075856b08da0d2c23382950a26168451f8a8d14a20c841c2904e8b43292c51c832127f1144e1a584670e2a1cd42f08bb114c10a561a590b309fa53a4ad8854b0ad611b42b780eb08ce0d8453094e914ce29b4514866d0529119e5428a7d150e2a0420cc66d2aee49f443f850d23090fde14982e58ce24bfa14ac29b25fd06de0508b8282af58dc029c05307ee152c242857126c2055c07586fa82af56c426290d90a9612149b0841b21660d84b3391fa80a7014c4f0805305ca0fdc2a590b302ae4d848ce8493075e03ac1d58295083204fcb56877f0f021c6c38b909f19021eb49f296792d9606dc42689928833467407583af26c2124c1b089e313be0bcc4d442958ab60d2c284919d01d60d844f1919d075e4d844ef82f3106e26c20abc2e507ee2b0c0ab82950e9a1bea14ac34b0f7a1bea0abc3f702ae0b9402980b706960d8c1b089e3052a536c92589de852b53ec1d783ab0b41055e172855b0696142417283f71586014c1a5836306c2278c0ab89ff167e26aa0abc34b216615144f1815713e6536c55a8b8082af42cc1a594fb09260ebca6d892108e62e043db87c12aee5f14445972e80a7014c1fb851305ca152c859834b123e4d848ce846d01d60eac14a854702ae04fc3bf8781020a1c5c3358c8101b6050c0a787b70f7655dc91c924d185d055e8ce80eb052a0d840a1810502ae151c3e287b92ace2c6a14ad361092642cc62b90f71871014e1fb8759233a0eac07583af26c2124c28982e50a9642cc0298295083204fc3bf87812d5a1c6c38b909f19021eb49f296792d9606dc426952f155510668ce83af26c2124c859836117aa0bcc87b8b20852b014c1fb8759233a0eac07583af26c2124c28982e50a9642cc1a58295027e1dfc3c096ad0e361c5c84f8c810f5a4f94b3c96cb036e21342338aa8852b46741d79361092642cc1b0829505e61c9458842f381460a6c31f8e0b0876460a14ac7251791014e1fb8759233a03ac9b0849305ca42cc0298c3121ee3102029c3f70eb246741d580eb26c211b424d84f10a260b942a5855500a604fc3bf87812d5a1c5c33596e11902036c22898950a7210643da4053a33a03ac1d79361092642cc1a5836100a61aa422f80db01464c446a882f32d960a5414d8aea8eb30fdc28982e515860d2c3ac874d0f7b0d9422f926906011d6605b875915860d2c4418bd88eb32b0c070834b0eb253ec44186a906c21bea354c45f0146052c3de87a70d511d6656183af0756168437d80e106960d84a6d80a302961eec3de882d0f4e4944354cbf108f212522d0c54b2166494c24984c70b41144e17283f70a96144c3a6836306ca03ac22f8571233a0c0407e80df014636dc21d8cb30fdd144e35482e507ee156c1a58513188a310c39c875926c2124c61f81430186549c1b08b1a8eb30b943548513216630bc03483f706962b0c0a18105193d144e35482e507ee42cc48f93610926156c289897f06c2050c5418b350eb22e02541cb2b17dd25fe1a585088a2730e462b8c5d02860414289491f85ca0fdc561834b33351d663db90f52d4d1aa617283f70ab60d2c35483630a111aa6172875907ee156c1a586a90a124d84249846d21660d845ec8bc317aa2c4c2f48a828d532b0c1a58bd901c215143548bda8eb30fdc392891f2166156c1a5897f179214249b0846d06c22f345e7866d0e721d64588497f923e42cc5618bcf179a50145e4491fa166156c1a59253092613cc56180e1123e375c1e1897f0f76052c04e80a3088e197ca6d497f905a603a48fcac306961424070834b06c2536c051814b0f7620b49288bcc85cb25f41728a688bdb17b46b1472587aa11cc278810527f22ec49a48725097d0b961728dcb14c22b3c53342e5816e0fdc2a590b329f6494c24983af01d60eac26384c909e6297c17285a18efe1e0c29987470cf24aec2d094f485cb298403480eb08e6247c19786fb07560ebca3594db14960c6418a82e51b3e020c0e992e503de082c8728de8923f11cc82843f78a96360c1fb8485123d) (q (ReplayFast.packedGroup 6 0x2f045c186ed23d22eda2efc53f01920d2c2ef83610ea21ce43a987bf0c122e323dfc0c90ea2538c3a9ca6924fe2e3a3a8c3610dab29b436a8bf28e5f29b436ac91f163d182636a8b068bbf03245e0873906964a1c5de40f18c7e5ffcc0140c98192028407888da85e742ec38886090c225cac375942510721de417940f181e21c44064839700a6177c282872f308e1efa397c0c9014203c453586ed0a7e02841a58a6714c60deca1545df819203c43a8839700a6059c050872f1e5218244be80a10bbd182630886088e5f0d2c39747518192028453580a1069614fc2d5897d09d60dec760472f814225f4a798a4a81e30324050872f14d1032602980c90ea60d8407891f90dda2b0c3a88b8b14ca2fac58b81430a8a20523a8c75301e203243768ac323f21c4426f875123d618cc85d88b912162aac48d47518ea603c406486ed158614f426f91f906c20d2c479875114ce26aea3d8a4a8ea31d445c88fc317e11d460a18751102a2e323a9c7530192014c5438505308e1c443dfd1eb05ea2abc005800d21751d4e54380c90ea6014c17a91a68ea318fc3a891bf00dd1eee37594908ea71efc5c18a5d1b9e2eea064c0c913561d4c1c482e90f752aae23e926a950b14f431f97d5212923a623a867111d129be195959c8193014c3a9871d135603241c4992d0efe1d1c3a48a85283229bc4954a8587121c7439a82e92d7d29be3a9871d13560e24064877f0e921d1cc9686ed28322b0c537894093572a1c4d5805313d61bb4609834b333629d2304c71d23d61824a1286db0dd618cc8ed8a84950f1cbc5de4a8585e6507a53dc3ab0752377a3a9c75314f603243768a839586014c1a58a653336277253dc05317721d4e1a589ab01921bb45618a7b0dda2b0c3a9897d2ab2271a3a9c53d0e22475c41f91c50ea61cdca05924094f729ac9b689e294df1cdc29e84df0696468a4d8cb07110228a24d5c36d06c229743978361177a2754376936d176d25fe05088db80a62992397c8db00a61cbc0508a6491b71c8c078872f0f7f014c5dc472f8f7e1cbc68d47bf8e4603c45df872f8f7e1c8c07880530e5d1efe39180f114ba1c8c07888db2eaa20f487a8b830e3a0ba45cd4791b39e1eca173d0951ca21e42078c36101920b9c51483611636050c1b087bf01e2499441e90f524ce2c1a479cb1928f62c1a173c2e717ea0b9c53588f3069625a60a185410146509a479c97f05cf23cc53488f30192014c5f481430a8e559c3db87b921ea20fc3058bcb05ce22045c742e78a061564931871d1fae044cb5682e70a5e5c9c9bc491f8a8e25a2479c0c911e6014c53287bf11ff42bc525434d8a8e0d32479c0c90286151c02987bf069a050c5c5958f17011efe1749262869b49941a6883e819303243df88f186c228a23dfc0c912fa0324535805302ca0414064834b14ca29a4baa884124724bd450a87bf14ce23ae15582851e2d1efebaa883f238a5d62078c36101e11b5631f97d52ea91afe0138f4881e3014c58b40c986c203c44d4836101e22c74064834b11062b0c35f86d506e64be236ac3610f7e02dc47586d48d7f0d441b0805311e223cc59180690d7e1b548c58d6f075253fc6f28e3c8d7f0d8402988f311e20eac36a40f181e2278447f89e32eaa20fc3dc8b8081e303c44d586bf123d26ae2a080a306961afc4d5860b107e1ee40a18150935724545e646bf81460d2c1a8806f01c21afa48fcbcb08fa182c03488490f5264ea48ac541123d03c6064805317d224540298beb0146014c1a580f1158624ac49486f532fe20e45c583a9065e0a14785491580a62fa40298beb00a60eac051834b01e22b0c49589290dab1bd441c40c986c226c40648b1d16320d844d4836116360d8436a909110820d2c44189ab15851b561b0805306962cbc4418ac306a22c8c2f486d516120e240348f45231635bc0fb83b68193032448a8bf0819326c406489e30a8e23fc4b4d3c3107e1ee48e293fc91ff014c4ee40c98536028c1a589690a8213ac240855f10921ea447f9383019125a64bf80a30c7e25a42408f491bb610ec79f49698c7e028c0298be906c2014c1a588831e92376c561975b1eba10ec79483511e7e0cbc23f8b9f12d227ce37a946e9363014c0b249ab9036205c1a8915f162125fe0298bea9243603c561491597de151c1a58915123f5d5441f87b92ace1464943491580a62f9a443c2931d3d214e1c4992d29251be638386f8906f037c4ea4827a2fe39223f7d9eb26c91ef638e8e1c8f77400cbd5472595422a2c5428725131917264c794c127e2172452d47b5a2fe2e023d0c46d0eb34d8456146a982863c02342c32b2dfd19b64418e3a8c4b4f14b0745df867a28522e4c98f1a66019ccb38a228b431b942fe456f8236019c79643d58e7229aa062c4a301420384312408589e2037c19d808480a703140508053335213fcad88bb507aa031402984ff0a9615ac23699a9069615bc3888143306221fc2d08e1d0e6e1d04050994f177d168602980c5014266a477f456f818a02842d0805333522ef21eac0c50142014c27f95b133522ed41a590b300a666a42a584ff24a656c42b5846d0b4203141ea80a10ab62ef43368b0f0ade0d9c284456f828602841b5856f10a6056c3e488230e02177a2b7c715022657f21eac0a1184e2ffc605814307a91166089831687ab) (ReplayFast.packedGroup 6 0xaac59e4c2786022bda607c611055659cc2e181a31d7a00140dc9618980b019c15090e298070f241eb848297cb278467889c697c313a493297691081182e4f287390a82471c27b98330c1611dc4eb8f7d13b121c6922883f0f7221c45f84bdd941e0d6c4e24bc381422af25dcc0a106ba2efa5d8c2c12c012d0e14185890332196632c95409663576caf086c2965f0d0c1978ab896570d0c40ac28b2025052e051835d02950bd6baa883d23ca15044f289a9277a4fa440a866b05ea2762486c68f121927360f58e528d67273435946a1811a1a824dcc043137122261e088889647014c83448838202220a33dc67b23c1034e29580d285e308d41784b218506593a403c32f100d215619e885486e30a0c1b845098506142258ac0532c0d2c361418e0296130a0ca464aeb85065a1256fc0532d812b3e3798e5c956b0a0c7424aaf80a64f52543c0532a790be614182f886df0a0c1b7436985060da21b5c28306d52a16141901893eb0a0cb3549698506565249bc2832ce1247e55382ab161d115e149845692370bec56f4915842a4c3a1e5d8050795241e16694de91e70b3470048f1924e2c5246dd19f21e1223614190e881e303c41dc4889969224da1cfc053073d220e5a4890689530a0c254480380a6200a33dc1010cf51fbe2508c8a825700ec09542e985d24b5a069c4a101a51f5e2688d4885e30bc46ee47b58e264bf2064c0c9295d1e4e08d918a8cdb0a0cb83461d819258ca233c05320b90e8e23f879286f30b3474b43678a9232021b1c9e3123e26a219fc2830cce5a3c90040c180060302146d2c105190a0e029828314ca014c14180c906c6294a14cd43108950a0e23380a1019222e414c828306c62c52141c0c908ce02841b38a290506119c0508379074629a214cc0c90c3a1bcc23380a106ce0d2c1bc8a2914ce29a4531829909d214f484a94551092210c1b9880b25a20e9c19f8329142a292c089866d0e821c74c2c87d70cd65c9c9538a5e8cdb119c1d1c34b0745187623383790ffe13a4050897d14ce0d04082945287470284bbf83a32ef229b2233c0c906c62974064836306ce2c3c1a585410286028c0a887b9107e1bcc84a8bb686f31b9c06443218e821fba17ac41b2445032617a805317d60c8417a80c917f10d861bf8378864319b417a8bbf05ea0d8458e832114d60d2c2a08bf50e0a55e41c380a30f690c8617a8361163a0c84078834b08ce1bb4561853d14d618745c847b5907a20fc8f287b9329a1db2336c0a105ea29aa190c2f514d64e5c4f142f586420bd4064805317d9115627883432dfd0c8619082f500a62fa4ac98a6486430c8417a84548b57232c050895686db2e5c0508a548643014c17a80f10642119c5c58a6506c22c5c3da92f086430c8417a88da86430bd4029834b13ba1bb44418bdc85eb03241b687d301920db42d58bc101920db458f8a6d02860bd41a68bf685eb03241b68a6d028625144a4832101e20d2c3768be505ea0ebc051959908ee11b423e8bdb179e10843bd91e288cf19b48f3432186da03244f2832117ee119c3c8c3970f21119e1b6846686430db406483210fa62f02190c0c906960c84536436d8696473c478821506da1ce41a5888928462232444c73906961bb444448f191e2508c52e48f1a84623c2233c0f101920d2c2d58bc1163e29b4233891517ed119e53680a30a7e23cc5c9810708ce028c673806500d23ecc5e748f3a9ce1bb45e78be52b52491a446d28714d120564eb88152902491a444cac309be4a1240ac9931ede275a400d4c725f11f3e8278d35037e3e8a3a8c1b31f010bd610a875105ea18443078cfb31564b943e786bb041631923e7c215320e1fac6c447bf9e4647fca26918285eb40e417a94348ea30bd409a472f842a189443086c5a3fe519479146259ed236e49bd460990fe2c3444445df9bfa08ec7b240f180a603c45f580f10192014c5f680f108aa03c40298be706c203c40298a6516862c5a22ac05314a6236a1bcc801217243d48f2850d0a1646b2143c0a1154903c614380f11c7603c45354287850e03c41b08b1d069629ac4b48bf4850f03c40648bf9050e189407886ed1586137c5358351a96e2e42143c0f117e203241bc80f117f22fd44f18a6b24ca210c968883f0f7220f48f28361163a0d2c337828727764a9c28c8bcd257a0d44561437981e20d2c53589e30a821d42078c0f10bbe0de4304872f08aa1b149d1837d17751cbe30480f10bbe1ce41bc834b0c4a4a1c5f746258cda189236ac9f514cd182607885df0e720d2cc6a89de88ab0d2c17491cd06e65d32078c5df0e720de41a5860901e20ba4bee8455250919b61d582e92e9903c630485df0e720d2c078866d287a2972336c6090bbe03c41a580a10dda27543368bb681e314fc1a583610daa25f451484eb01e11b5639c853f0ea226a4542846688ab5d3443f84b306e61152312c2f523ed18262ef87cf0bbe1ce41a5860906c24a1c534891f163518265de85df0e720d2c94345df8bbe03245f945df81921f4c064872f0b570d845e043798bbe18242d580a114960de439c834b1119182606487d30bbf03242ef860906c21b543128b8d24fe299a312c3610a7e0d2c3df8a4b145218fc31247bf8e720d841a586ed1586137ca5b8a85160d182606486090bbd1d460a191d7107e1ee4cce8f908c13))) (q (ReplayFast.packedGroup 6 0x4ea482c3891f9123e67eb84f9093640ec2ee8d8513e5125624a8bce868f0d1c5a941198e221bb4319813f0e1250e4b5681191692587cc23969b0d6a280a08cc7090cf21c442ac83ff00260074bc9811922fa0f8c4d24871988a3ca478f8b3705a60b3c499455d82161bb47e48373027e5ab42a0814325f221944da89c713c60d6c849893321ea036c41e917d0aba275a3fec7fd168921964ef887116991ff64eb8bcd0ea7493c9224495a8462f321a3d42316a1042e1a38ac302161d4c561886500050d1e24a81431586137c2a08561107a43d400183470ff921ae196904e892b21ac2a08ac309be158441f90cb1b06000c94e8495050620f440f90f523c2196c2a9867b0a6618e41e18ed1088602742368bdb281e4d1c13a994090d7150456184df0ac2402441e449580062b0c24a886584220dcc26f85410ac220f43c3d0f51c911256561849502161d4e26f85410ac220fc865883d21ea1d4c96c8f4716a51d4e26f85410ac220f4c0b8bf68bcf06341528ac12bfd1256561887b02862b0c26f85410ac220f487a8003068e179c14184811586137c2a0856110921ea42ad939f2a7201940a38000867f063419f4347b26e0842085cac32c96000c08586e7092a1e1c1a38f050ea604c43a291e0868f000c08584950dce176c001810b0dce2b0c26f85410ac220f487a8143068e63741b98395316a424c47c43479586137c2a08561028620f487a8003021612543c385050bee1b9c60793070ffa1c44a1095352c3e47ac1a386b5226e3d6a3fec541128d176e28294e70e2a044ca16813b0bb60c5c88087e18022326a3c3c6e706ca309a24ac0030dce2b0c69184948ea70034645410b9586592c08545e7aeca2fca085c0031586050c085934d06e648b42f3875330d21b9c36b815b21ea20f484d846d09025e0c482996116d9179e0a184df020a179c432475380061b9c94e8ac309be26fc7e189b282172b0c085887a892b156c24a87e08bcf375c8ae44958dce000a085c0031586137c06d84950a0a1b9c2a08561107a21243d48b410216044c24090310275125656180e109be050c2a08561107a43d4bb289e486bf5dcc2b040039586592c0014347a4ce2bd2085d81716f5042638390e081cb0a84a55409f97f24edc5e6400380062b0c26f85410ac220f487a809f29162cda04fc0031586137c2a08561107a605c7ed8b528007000c4a081430a822b0c26f8561107e432c4358d83050620f487a98172916056c5fc8b9106e63f5c38e809f15d665fca5682a90efe5eac2c381b50a4214cc35b86b10af6112204fc0031586137c2a08561271e0424085893f127620fc3dc814301ca0a0c42487a90ab602845f88481273e1254a9c8065013e1e1c3fe835f00b503063a98bf680072b0c00184df0a82158441f87b91702050c8658d83107a43d406089b1128e056c154863306e62d0c41c40c190d62b0c26f85410ac220f487a883f2196360c0a187b91702000c060811317360d1c1548b4302b60dcc5d886f6868f2c7cbd5866b0cfa67a458940c18506141406080dd8c662112060c15b06e65a1ca634003868e2b0c26f85410ac221243d48841102e20f487a80c129164e3c5c68b8f121212f4085810909024e4487087272a72179400140c1868e21ac56184df0a82158442487a91082205c0898b9b1b9637742f38281054a37a45f7892d158e46e49c880dd271e12f408593d901821c9a6f4cac30226377415284df0a82158442487a90ab612049cf953900ca60747eb82832f56016c84b81471c61179e56181131bba0e245d8926305063792060c5e70bde078c0604de5ad6a1bdc87996769bbb137c2a08561107e1ee45c088490f52210440b8b1b163246e4240939f01b601949c790d1097a43845884dcb9586137c2a08561107e1ee45c081431082205c41e90f502b60dcca6396492b9a2fdc6e58bf29737137c498c541303615821a3c86b068e050c2a08ac309be158441f90cb1b060a0c42192d1107a43d44a3961f0bc2056c1b9857707661eec33582812f065b1c49849478ac220f487a98172f790d1e56191f91bba0d1c152894392860eb4c25494382261c54ba6831922a2044c2ed9416868f3774089871505f61c8c26f85410ac220fc3dc814301ca0a0c42487a9107a43d408d80a1302e4e3c5cd8943128e2fcc085810909020a4c9cf953900ca027404f94170f0e0bac3fc9529068e39626eec4df0a82158441f87b9170220f458c9243163d205619688149baf03843e287c70f7248e49e5486b9586425443589b51586425443589e315864254435883d21ea5edc1418ac3212a21ac2ad816528465a044f24dcb8bd61c9c25e938e90d721ac41e4db7871244c25a0d0f5028636dc9338b409b7347ac30799889b6f52dc9218b8c9b0705f40bb84a89a8b43d46a247e181fa1f826b1c37325f22794a1189e29aa35b7c1a481349a932c6c92889a89a6742dc30f4d1b85063cc2673c54f095d20be41798f091130f0c92a428d851a534a1e6d25f079921ce2739284879b140c44184910a9e0f244448445079a674c4394cc78922153c1e488890db23b3a64fc36b00b5322e00f86e501fd3206ad38f1e98cb0cb47944c5d972633c45fc4c459e523c7c17f8ef698870a4c5634c41aed63a7261fcd531c2e078c7154c35898e1c5c8ab4c319ec643ec81f4c2fa95a) (q (ReplayFast.packedGroup 6 0x69c4a44b87870a27923cbc79717d92e1604f89a495c754bc5714b71813e2faa4c3c98714352db690d987493e7251c4f98bea958b027c56245ef837617ba5a4cbf7171e2fbc5f484810a82604a5a3c4e90bd64c7cbf24b4594da29a453294e31495199627986649683564c4f0465f82ee05ec32f8262964b4b1c4f04b1392fa292ca608a3895eb069c52d4ab781665a72555ca6912fa292c53387071649287e534897d14da299c501c705164927ce4ee8fbb169527664c784eb2a1252c24dfc97d14d6292c27594b12476541a40eca6914d62074536435f89020d7a4a4c28b12923ee24d9c929125620e24d8c38314d9261e54c8a9714aa1fdc4c349a5928e030a4a4d5d91cc5251e5f5894586b62d2a4a0cc41018521de2749485318221da49fc66f152524f65788a1f25622ada49dc98f17ba030a496c975133e268cac989a0921313c485648f9931626344c79705070e225c99b9282911742cc249865f0a962e2243ec43527a521ceb6180ac90e32dc45bf8b7b243e2daa432c4e5252d2036776828b2bb238ca3fec3491ee91fde43e83830fee506a2eeca1b0bba2a523e0ca59154a518c4c6475786b6030a2eeca970bba2a6491f88932e091d4e27485612eaa14342858a59246a2a92305d11531c517769638a548abb0a4c2408e33251e3c3a1f9cecb13190fc6a6b8a0c87c767d46be43cd8226156438e93791fad0d4614580c6869b069c1c08fce868f310479842f58c52099a0adc4eb020a448c8eb415189d60414c0491d6823303d427c91ed0226126c2ac99d50e3a0e247eb9115176245dc0da880d0dea0f8a060d15122021f8409d409f813e04645fa815b018204fc932883d21ea5ab41f941198216153c060855902b604fc04f814302325ab40a8835b0ea62f9417a9265255e33c441e883f1a765f1c5c380db186a50e217ac935171e0f340868bcb08fa4e320a8c143169e351465441198182027c0a1815b021604641ad875302a22f9427c82f524ca33c441f88411a762e3440b881b01b612048be83f117090bd604f85dc82a3056c060813f013e042c2a7871d07121e140a88c6122a2498a0a8c66b028621944f084812786431442180db25a20a4c8be92a70ff9046609f810b0a9e15045a68b4f2786212442187a925a20464a3d8b368233120438e8389281a61645a3866b052654e4953809d275a2d12060c09f01822fd481b8bf88183027c085854f01820bd4a11835b028615045fb9265255e0d3441e883f2f8e2c7c3dc8bdb0cbe3d5c0a840c1813e0bd408c80c12566317208cc143013e0bd43a9835b0216508c5fb8bf313ca499424084f9107e210469d88171036036c1f8971f2fcd027e0ad810b0a9e1ba404f8559027e507c92c866b33d2046449e8bd90db21a0208cc15b013e04fca0f866b33d23f241b996ad0216153c2ac92590e221ba427b849b0ab604642ae961f2a8e1b648d299bb10e20eac1a3835b1266412c06d8bac868f23f43408b46813f182c5fc83470286150404f8b9106a2604c95884e708ee19ac5e697b917b1027ea73809e8c170d1c08584f70286056c2a087c110020d6c3a9860b0bee1d5c4a4894510e6331c5e7487389ce251a400d2dd16a51f061a3810b09ee050c0ad854f0ab6539ca1686d90eea0bd41ad87530eae27945668b4912120004b3d99008eaf050c39c97dd250a21fc25a938a868f15041a38bf127622fe224ac10517890d1e17a835b02160d1c24a917d01b6591c69d87c1107e222c9e197dd17e512561ad8495179e2e4c370c4e724d9125639c927f10e62e121a3c3470226042c17a835b09ee050c2a0942317e612049e18293107e3cbc06387b900ca512cb23434782860bd43a9835b02b6150443289e527861ce48e342f582b60d1a173cee105a63b8a0adc10b0dda150417a815b02862fd4932883d21ea0b9c1f9d48b17210b9e07a893722fa23e404f415b85ea042c07a893702b61bb46c286f50a820b9c932883d21ea0fcc496993910710fce0ad82f502161bb46c282e724ca210440d84e909f2153c07a84af078647b4032849508fa0fcc25d988c892b0bd408580f50dea056c3768d85126e65fc8be849485cf042c37680f505ce20f487a86e129162e3a370c10b01ea24dc37a997f12810bd608586ed05ea278c5fa810531190bd62ad810b02b61bb414182f50dc2499441e884121ea48e4bdb92f9020a0dcc97a94ad0ead1b865c794c513c10bd60a1855b02ca0a0cb408d6307620aa41558941069a200417a436385065a020adc15b0216153c1b184f90dda03d4257917d07862fc45fa893f1799056e085849b06c613e45a486ed0dea03d46c286e122fa056c1f185dd09d224ec5e48aab171924ee93288410216126c27c86f501ea153c370917d07c612bc1e185410902384ca3d8b848bbb15045f7947b171d0f8e2ac893707121c7481d8fd723da44542ee976f07c5056e2a0893b0286042c07a84f90a82044c8f6894109d249941a6883d108243d440b89a502b60dccb2495cd2cf60c6438187270bdf17bcb9849a5963e2c44c768b189283508c5fb493fa4ca12042f4943f10810d8e08586ed0ab605940788ca30ab605944ef89e109024f0c1b1883d1092210c41a90f5103e1ea496891292e9e19ac07289d92f72275a49dc0c1125b13a44a3490982261c54a1691e707565d34b5491512cf6) (ReplayFast.packedGroup 6 0xe2438e95c9325a0664b5681612f5614843358509099215ac1388c490e6a334488e8489016d09c6534827114cd1426b5687490a6614bcbd5871d0ab24a2c84b95b90bb24de403086870ad21192138c4c9020615ac138846d225109c6434916d25ea25f20ccc03b02ca07048fc8fd724c600ec1c4992d2b920a2c53482711fb65eacb5689cd0582425cadc85d90a5e1d2400a80610d0e1694cf08d33033235cc1c1cfa920a6075c6d04271a3f2498c13882eb82320b046f242719fae498c1c4813f0f1661641e69097098a04cc72c8d5719120ce403599e11479070601d82eb03820aa428f8ab6838305842ac828b155613f438899770e6a5ac41c183ad202634347b999cd1b0e00f413881c087073f243dd86ed16190bae01d816514d600ec2ac82eb05520e0c282812dac3e5ac4145812c870714241c1881514a914264a48a5687075d5441e87f1258e292a175c03b0ab20394b0f95e1051604b41d682ea825b404c7b98d0d339a361c096803d03810baec34961f0e2214148c385771f9214bc3a485cd223a1a1c98981291176188a072ca6514d2299c29f8fdf149500ee1c1803b01ca0bac02982830a12027c620899b15ca2ab46db8ae28a1300ec50a42eb870600ec41a83b10712285464d809f15ce2b94cb596c115c100ee2848adf05d600ec0728943018e278a4a1c943018e2696cb589de92872794063c10500ce0a2c9ca87c70f9248e43d38cd319e2031a284c2eb0076142404f89428a130bac04f8beb05d6027c072803b2d322694500850900ce1ce40a181052a622e243e3923919a62b0c9e486ed1895280604f8bec8a1365ac50042eb80760e0c07282eb15be25f40338a1f26e613f438a87351cea35ba175c2eb055214241c180e500ce27745348343184d2776a7396e285d7142401d8a6500ce0baa284c0e512f900ee0728383071220346db8509013e277401d828313e500ee04f8be900ce0d0c01d8e3493bb027c1c489dd101b014c1da4509870657246db80e50a1225f23f2c343066e2912284c06705161f942848a9a8fcb019c1a18d672b7a5bac71a4509a1c62a521c1c80d00a60e0c5ee440b865e2b221c1c80d01ca0e0c284806708163ca41a18b8e8a131f941c1c0e5138e14244068adf01ca293c1c189de949f155486d84fd149d0e0e1c18a33865a27821c1c9e507062782449c893141500ee7908d672d6e345401d8dd1028e3a52205c55526e613f47948cc31ade5b5c0418ef7081607347a24a0f80ce2ebc0a1890986862422449ca0f065a0e0a3a9c75324fe28223a9c75332d628321c1c1a729a60e0c51999591125246e52d8b8d0e720414cb494a28a132034072919d1586142448d80e100ce3a746b7958125cd246e4e3805306f23ca419689b513c213f4b588c4505da2e6a284ca4b0a1225f2406c69701ca203448d8b8a92873104b60480d928603944064a1198820ec24dfc3832ddd0a361c1866f0519250e072891b813e26fa406cf29065627723f2c1a7123514261958f28873b2ea4ac98ba684b30d0c03384f13255039607288351936331c072c0e528062032072c39d101a03946db809f134a0a2c12c439d901a03949a780651b6e479c53282eb94da299c240995e84b3325c4a18cb123ee4d3c01d8715022614149bc974704b24644175872a81cb03945b88a1084ff0e0c3f292f081cb2844072809f069614240728283101a44c4b0f8d5107523dca072cb15171620345088b15178a2fe4b60814324920a2c1ce8c4f2dde522c3e487a7257e09fc3358c072f7230cc23f80e497f3646428296b10db60b2c6228b8a978b269428296b1128e3544c804b15813e28465358a11162a0aa41ca83b6962b288c50d4a11901a141489896b114220a0c1d48d511f01284640685052d620de477b8b9b1c7a28440bb81972dbe02cccfa971128a1288e1c3873914462a668ec8b8c944719bc8dd8895112e4afc90d91993236295424097ac9437296c54c888f98ba2a7a406c88f1592223c41a880d162a0dcc1c48a1b15be2f145658ac732d62b3250dcd63143628849d18a22962b0ec40298cc6911f20346328adf111e2c541c48a6917eb2fd45fb996b17dd223e4068c6515be32a45618c67162a0e241b98f7b01b6014c4478bf917e254449628bcc911f46d44474c67962a0e246334ca9a33a3192447c1430a8e2fcc2f5837916a6223c561975325124b0c4144c679ef6036c5368a6b14ce20ac5618387195131966338c6514d1207640e8a649ac7027c6a2cbed2b262faa691ca6d14ca4e8c535435f89d214fc1af4c67901a348c04f8beb0286319cac88bec9a4729945359755107a4794633970514d9207651c8339103933c687c8ac2998f2b1450a480d901a20d464d8697acba027c34b4a4f8a3a293a406d9a9101932a687c92e09937014c1dc4c4186961422406cc41101a0aa46308c65813e2fa2630ca5715422a5454d8c5d8a7e51ea406cc5d013e20345d24c5d901a295a620cc41013e1d4c5c54c4198ca292a613c28b1e15303e19c96f297cb2a8c52b8f1b15411d4e0a187f28bbb17743a9883d0fe247945f28a592e0a296a5f2d537021a0cb4a718af5060d2f7641a83b8978b28745119511258a28623f9c7070fe52e6e77b8ee9037e3ca25bcc68914462de457a8e4c9723038c7b346598b12064432c4b89820a4bd485581589293)))) (q (q (ReplayFast.packedGroup 6 0x65e47188e10552147c05981971cda2cbc577427180c22acc15082a900c200ec1388161142a014c32f834d132653a4196434d8552147c3198197069a2aca0cbc0530e2213f40cb8734869b02cc4c9840b1cd90a8603082a115950cb69ef8107264649fc3e394bd15e10a86196803b054201841a68ab32fe6536456186ed15510d36559834d075a310c2059012869b2b2419bc32f28f10cb619682a100c2284c50e948b0f921e9cbda90b314310cb6150811b02ca00ea175c06114290a86030803b04e205844ce8991291642cc3e48997104611fc38089991e4e12144cf861f297e41fa138c0610d2d065e8d086b9108a166403f40e585060eac7e4407f8afe5502030c03b00c2014c1d5828300fe3f241a58197075e059428280e50bee06643a8825d16622dbc81041998a0a044cba694e70181039653285051f9209c4089974d28ce1b3cb6d917d018101fe0308283069601fc0cb828300a60d2c072407f807601841a5805305060ebc1d5807f027e1e0433e8ab680ff01fc0728197813e030a072c81d14d101fe7ed813f0efe1c0c03f809f01ca0a845f340e5a026303c5f4407f9fb603945328a69153a27045a340618076065c030819900fe0bac19694d915850cb627e8c8f0e2a1cd40b085550936152437686d90c421dd489382a9075a017cb5442eb832e01840cc807f05d60414033832d2d0e0dcca9887c70f9248e43d38cd315864d842368350865b050c033890917e90baeae4814300ce0cdc4848bee80ff066401d806102c2065c17589e309fa1c5439a807f02c20cb44d289e4865b13f464796ad1fb65eac4298533223a02dccfa90b485d700ec030816113c600ec0308161032e2d0401d806102c227940cc803b00c205840cb95c92d5a5eac28485210cd61324081856b08da277c4f0814322524e2c431428d828609fe38286a6833300ec0308161032e066415483ad065a0a3427e827e851b0cb40cc83ad02c20bac14695d100ce363c6ce83432a2d0cb60cc83ad256e0bae0cc83ad02c20bac1ce816103320eb453782eb869a271a0ccc16105d605840cc89c7051628cc809427f84fe0cb4154839d971a0cde0338105272a1f1c3e492390f4e334c3d0939e865b15541958d212dae567213fc32d04fe2742196c1a7170e34d2175c4fd051615548098d0d2dae67343e08d8683330a2c033816103310a361468a0711262742146c75304ff489c4e9412d8e261404c05406180c200ec0b28197065a04b48fc8beb0a0a06cc03fc2a900fd06ce5f3996b17d904b61968061007605942828197038204b41d68d35034e2e2a096c5050366156409641b3836631545d3827f0cde01fc62641b383660a2c1468d0d034e15da146cb8d32d62ea2043c0db251101861968197010e0aa40308d45066d0186146803b010e0aa419681651fae5eacb5690972b721764297874900c21a1ccf08d3317d217bc7414087865a065c0438d4517d1021e196828d007605940cb92632b920bac93189470f160f3409985030c3e021a196c09f032d0a361968197072a027c14682a9073a2d22146c28b05190e761ce89bf10d515de687873e866f314c625996b18a10cb60cb803b013e0704145828d17160eb495b9886851b027c5f4809f17160cb480941c187022e2a0cbc03b051a065c154816112fa019c14581999b0e1eec731419780760a340b08555038206641f1828b066e15dc38a84fd0dda1cd46478b0d0fca0eb4686901300be673457c8d871eea56f40cb82ed0f3d1f9619b81c100760664146857709fa1c5439a8161076625f40338a6d0fca599c8aa96b7062235fc6c782ed037f06fc6bb47e5870e39ea2bbc16112fa1fd45518a9b070e04140ae91991542225c8dd433780760a340e081990aee0cda3ddd6672d6d15de14581610aaa0eb468690130aee1c5427e8735191e017cce68af90ffa361a2bbc7e50f750cde01d8199051a15540e083370e2a13f439a8c8f30ba017c18886cf2d510cde0b0855b0aee1eec03383372cce5adc3f28d8e866f05843dd87f5148a0e1c19b8e6a8feb019c0b083431b1e1f0685980828f7725e44c5833911f115de49d8a9f15460414a3a43f3b066541c24084eb13110a3601d816503320a341f982a90aee141403fc5f705162b7403f45dd8a7e297cc0b949a8aef29a42b4c3871a450fce01d819903820a3408983f3075a15a4282871531d64c6c64783191ada2bb48a88ac08ad315dc2b48a9d154219bc921848110c644a22bbca93127e2a541c385eb20f6638483b4569870e605c9d1883d15361006240983287e70a2c1f987150a0a044c6878d0d2636323c3da974709b64544200861a87e70ecc1b98d2314d10a360cc8a6c838306640e0803b02c20a3452d88b3116a2964145897b0e720414ad6891b00ce5b6452882a92a6e12346c38a571b72020a146c28d0e1a1fd41f9428d931e2bd4195838129161f1c91c923f25b651120e0ca4b033207044c3828d05522522146c577051a2e34602897a851b15a41464577931a13ac3e045698fee14fcc108988851b2a9429f89d884e309c41ea828d0a1a14fc91a8a58851b292cc108a6684e32a944478a5a83830664138850503820aa40d9c5f7036601fe14590131f72398cce681cd2cce361c813805100fd07060e08a2314b20a3454e427197ca2dbc2ee41c194362a920ccc03b0382) (q (ReplayFast.packedGroup 6 0x9c20e4c1c11471021e02a803b03f206340e4808726c20ec478186ed01ef03dc01d84f30936155485986f506a10ec60c68053054a0d7e43e960a86a3063415291172df240bcb6540d58936063417c8b2122fa0354b7c9116810f13cc0298161010d072601d81f9031a015402982a52c460ecc0b08351039256041ca82a50e2228accc693b883930a94b11816100a60ecc0c68b21072a002400882a50e220724515435180aa07e4191c03b031a4704152962302c259cc4469581145642cc9dc42f594960cbc53442a182c2326a0fcc05500a600ec15283b303f20a841ca803b054a014c1dc8161337e1524cbc84fd0aaa04fc388941f3366663439a8f7905ea582cbc987ca85eb4d84029843705ea0c8a150c0552a8e00ec15280530772058407e82a10382200451c42a1807607e4cbc805509fa04fc3888c93283e66cc37f8599054107e602a803b054a014c1d9839500aa04fc37d84f30a9207e461a83670efa164c2cc9253064713cc150d5b10d0d07e6279805300760a941dc81610f5a548492993610936155476181b9236607e451382010d361022138d0351369097624d80530aaa45f422896bb2d72625410991652a8107be2ff981483832eb482581b3ad9a3b22093d3250e6903961df83bd081901d603a96a081b301c4aef409381de0362030c05300760a940b083b880ab039402a809f00c2024c01d81651b6e2e1414196170365039602a809f00c2024c38a803b23f250bc0d9409380aa027c3cb803b0126015404f8061054a1c44b1186eb331a0594b0f85ff0e2224a44958bc7241248ac49181431c3a19fc5e9409380aa027c030803b054a024c30899792ce603940b2961703de09c4388839481cb18440e08945054a611ca1781270e060974361866b1716050c84987cd17da226439c87728127015404f806100760a94049816503de0e5409f87110772507ccc680e504ba096c13897eb1aaa02cc2308971088d09c639a84f7150503960b28f291e2e3ba413882d111e5024e02a809f128a018401d82a5024e03940f782a1072a54340bb818f04b665e409f961f283e5fac09a90a70222043c07f84ab24b2008487780931aa9039604f894501ca030a150c03b00c20a946658055013e14140e081ef072a551c09f87112c3e61a4c2e85e110ce01941508b8d0f4a2e7a150c9450a8e050c84987c50f72053c06d8be7110e1e945b241ef854a0a8450841278186587c1dc904b0002551c0f7812f03ea40f47e6878d05fe2cea030c055013e01846b18be880c300ec09382a515d600ec09382a500c20594b11406180aa027c5f48127050600ec19182a50cbe015404f80611686063464b82f91642187436797d10022043ccef84f923b6558c7448e4f04e6398a191c055013e2fa402a809f024e00ec191806181ea2e2c3838060864707040c682a50bce5b2c0328be717462f1a182d4bd0f8d049e02a8b851fb601545c2805500760a9404f8305024e2514495835116960c8c4d983ab20950d465a58929064638d4a7f80b286470f345c5430580aa027c4f98055013e00ec1d8830507560a9478b83511e510c161d88055013e04fc01d83050efe1c5c49582a506be5aec34d91af025e61c2182c35f1696128c5c582a5037608545f48323209e551c78c83051dde0f1c771825b03ce215a1e3c3c731363c948b38e948763015404f894500760a941d8837320963c341a8c27106a20f361918be88763015404f813f00760a941d883cd16962fa44a28b8b0646551c34d902d0f0a50a473443cd96962fa41e693192a8e5b2c0978ea0879b01e410185e117160c8c394955310d90d7e5618b4b23862fa21a8c293171909c61498b7280ab00ec152827106a20a0c0c6835f0c22585c7cd81fb00aa0f345ae9368879b0a9430888dc873b05945348b2707610d46532803b04e20d7c3088351054a0e74a16931b09ee05945619617076e0d2c1b991cd1492263c08285c8873b00ec138835106be0e741b983cd0696292cb0b816514da498441784e714bd0f368e68a6c873b09c41a89687069629b4bee88510c110d7e1a8832d865a29a21a8c271007657241af90a919ba0d421afc2712b9200ec152863306a2611c308999f07fe2c4c561435194ca23fc534427184e22994533848130660d3641e833bb02e29b2196c56914d90bae240939e84e300ec138838905420a94175816501e229a44be813f30b20cb45498a4105260cec785432d8aba299a175ca6504e20e248c4803b05420cb41758a66865b0e248c4811305420a94141811917623792175c78b071204fcc2c866b052629a4baf835f14c217a452f83d733c10a86b248fc884e309c450d8a650e720a842408a988543606cc19427180760a9413881651e2e065c87a883d07e642fa138c27100761c44cc6961f30d217842ff81970f9243d4968883d0542232c4648a9314fe248c149847f241d0a86728983309022a02138cc6111fe2992030cac30a8601820cbd48b1495021e07a88da80c306341528ac3238259cc2f08087111900ee0308acb054209c4a74803b04e205840cb82a12b92018449696b300a65a1c1b982eb2a621f3444c8acd27562b22150c061007609c4175816113262b1c87b90b3157d09c617580611589065e030803b054209c45108ab9013e2b940b089a10286065c579870d256219ac287879d15b5) (ReplayFast.packedGroup 6 0xec06a929d02b255ec1268b2b142a09fe563814304fe2b32126c97d049a0a2e7818aae849b09344ce828d134509361459013049a409c2f589de849b34342aa824d0c8e187c38f8af9339a13ec7ba860b1b0d0bae9998650854313e4ab6969a82b302940b2815905422fa40a1803b01aa4a740858bf70a824e2449a8939107a4edc9e18bcb17de199c40442a182b200ec1b282a105d60c34154865f02860d94382850f0cf62f4a186c70525d22f9a175c03b01aa4a740ac8bed0543035401d9265107a0a84c6e83730f0d0a8601d929d206e00ec2a0810b24ca20f487a884325a2207c2a884e9311a2fcc25e848105265d3cb728bdb013a4eb4c448bce82b300ec06a929d14d2299401d84e905420aa432e98dd06e629b438286050e4e178436186c90cd611b40ac8770854313a4533834d2fc90976379892082b32db444b40d582b2035401d8365061e0e54c6e8b8d07660a9412e8b8f14960a845018ab28543283c55d425d939e25eca8292e913a5072638282a082b3035401d836502b20c3c1ca951731ba0ecc82782a503920cac5748af10cde24f20e4ca0507e2262a0acc0d500760d94187839507660a9419b89e524f62c944c940d581aa00ecabd8b8b061e035401d957b137e05640e482ea82b30c3c06a803b2af626fc0ac86f3072a4a8c5a541598e0e09740a1830f01aa00ecabd89bf021a05643e3923f15861be41ca8b4b31ba59249638be70d4e2b9a175c3c71895097606a8aff0075035601d957b061e03540e4c39531b9035606a8b8d079a66d45f740d581aa4f0c41e854128f6605c5c940d581aa0ec452b40d586a20972063c3730769029601d830f014a0d941da83b90dca0a945ee91a9018e0c341ca984b1c7a0354b3396b71ade1b9c03389bc818f0d9437291a9018e1b9c06a8b4a818f2b0c1da837307720a0408589bb1e520ae43738a48814b00ec1b2830f1942072417580a506460cec625957b018e281219dc3871cce2f5c5f4848526e90c8e1b28c532af6031c50640a585d6072401d8365061e328454a8a9b15464dd4abd854d1b4a11b45ee80a532bd0bae0e4803b061e3284534814317ee4e2441e93c317dd072601d830f19420bac0e48a6702860c8c3828ca106ca143c5ea8be7152255ec5e489df2dce1e4a191cca106ca313cabd8a09018f031c5ee41c985d60c8c0a1827f007607241878bec839332841b2854d1b4a2f74b7381c886470bac01d830f14da0e1c532836526ea11b49708bdc85d700ec650832309d20bac1b3893114cd0bae01d830f19422fcc18784e92fca20f442487a90676042c1758ca300ca5e6c4f243cd953e2a4ca718a9a878f043412e932321ea1f3441e88992786534c629425d821a2a8c54a870d04ba60821d8ca5514b60d9e921848133cd0d7ea6a948a86a31204bd8987486470c3c01d83652ded0c3e5e8803a85f35f4ccfa8b7485435b6428c86a684134c2450441f9871220320e4c5eb25d5048e2408739124a496a07bd0cb10c903561dc82a506f101867318d5b017236d202acfc71afe075c7ac403b80760a9402a812305060be403081c905421bb4561903513c50186091803b054a072406a964907120184781888a80c300ec06a812300c20724152820903f103560e4812301aa3c0c19140d5824607241918061039200ec0918c9709e603dc33286f501a9064629e947a824701545a882f900aa072401d82a50246326c0b0819100a6278ccb383b306e654c43e39239092a2f320c8c03b054a072402983b306e6326c0b082f900aa050c79e81590f8e48e41878495108d048e02a8b5100760a940e4812300c20be4029830f07663f6c1b9903303222b0a187c06100aa278a091c06105f2072402a803b054a2d440298f3d07660dcc99187c72472278c06f8495024642cc61c406180c20722186d9f315850be602a8a6a84bb142c85241c980aa2dc45354099813e29aa043c5930dfd015601d82a500aa021c04c84f3039258e492982098dda0634279849b0aaa199485986f528125b2c10496f9022e4ee2104c49b22fa5b2ca04807d022e5be20e4c03b054a015404380990a9213cc24d80530aaa0eccb1c81c932f266fc36c9967191e0824bc9845122a212b42d298950c561c542aa8f27083a0c3422580410f3d08260e48055013213cc0438c8f0076659c36c9639337e65e49b082a500a60eccb0584372da6169402996d32c161c542a484f30936155479383cf0ca6109c1868267041218dc599879e8393015404c963900760a9402983b3010e3f6c0c8c4f324a613ccb7e955d26c2126c0e48191031e0be422891030aaa42ccad8825c85f313cc24d83670b261c6491286632366155485995b1061a43b20e4c05303920d7a138c9c3042509769f296f9061a08020e4c25d27ca213c1014099810e015401d82a501325724445409980760a9402a8087039206340299623076605841c48b0d07c607e427e81ef0db609c417c95bb312a194c0b0803b031a014c2aa82a529fa098c7f5883b013239f2138c03b054a0154029808703920634b118161076607e436d8b0d07120f8c27e81ef32ce155418482bf2cb6074c0a296eb0ca6098c41d80990a96325429c41f980760a94b118161031a5ad4187866d2b0242cc9dc96ca83932b0c043805500a600ec15283b902c203f437d84fd191e1bfc36781c90382))) (q (ReplayFast.packedGroup 6 0x1b942a0803b2a062c6a04cc24d142a0aa404c80030076046453486e50dce4c1c5618a39030221ec0cc8f928233093450a82a9064628e40c081188647000c94e86f315860d3484a42a98076093451442a5846e08947b2424d849a000c08585510dca026494e803b0ab605941dc8f291e620abc7f882a9154e0a941a189a885533c1c35f8225043e19546ed95e51dd1093608580030de600ec2a887a30dca026494e824d04fe042c2a8803b06f20eb46188aa716362c7c19c8876849b042c00186f30dca4a74126827f96a640dc5a7424d81320ecc140810b09f2000c379803b0aa21e8c089849b253a156c12695cd04fe0d5ca63409980060264154430f94ce29b4bfd897c85530a0c01d9307007628a482080eb014b3ba40c08a148133000c07582830076042c372930701320aa479480a5154d0266001810b01d60a0c1a5929b09f2036c077944701320dcc499409982260262186c37307521cbc659830b9dd2628c10b8f06860b0604ae642a981d60a0c01d83711e8611449e6958c813312e40e0400380060262152c9af272e2cd214cc23d205109364dd904f05b63e8a122c29b0af9066615c9440823300ec19c93071f25030665381e50899016627c824c800701643a68003007628a42ad80c1033205941b1811883330304141805915861d34001811923f206647eb871d071200ecb4294ad0efe1e0c35886b72b7215ec7a9419994d2425442192d1107e4714865853f10f618e401a8a67116e18fc14d874f0d565e9c39d873d0bc617942c24119823201643a680030331046602c81190e9a000ca7385dd14d9046602c8ac3212a20fc8e2874d000614fc533863f272629b2060c0591586425441f91c51fb61d34001828d0549016606080590532091414182a905562bac08c855b073a29b2154c119018209142ad816514d22854b57897c854b5f7453642998e9a027c7ed80c103310a361ac8a388477362411d8dde84ff0004698905b320109d647b916b1eb5075e9a18f5a81e3442cab540a5b0ce5b1458140598e9a00ec0eb81190ab60594060853f0e9a0294078809f05020fcc41e884321ea207c9688a670c7e29a44be848100b25d3c44f825dafea2982019d97b223600ca052cfdb02321d34052423b811e4f320ebc09f145104660eb81191fb5075e12280c10e9a06662ad832c82473ba47a4823b1bb5030612281230dda00ec27b942d260e156c06094e702ca3ca477489dd03ae3cb2060c6ed0e2a13dca16803b260e044ca738199142a03042ed91e7075a449c12ccc69062d048e3a686ed120a027c091424d81e644f2122c74d013d048e376803b024628c45218a9f06b20e1c8e641238dda00ec122803b024628d2122c245049a5cda122c53f048a09368608400848b290c5248a250c7e4e4a104c4ef0d0907060898e2f062105661368fc6822f2dfc5bd8b6b3116622208ac541299e5414504988913f1029604f80a48223050c8b7953081ab490cbc040a5814a14fc53540a592fa13ac2b0883d14da490c533406182860c149334059820a297c2f480592c7609d40ae405988f61a92026c38713c900ee01d80d5014a0d94088855509fa016438a86e7191e1cd436b806105520eb4026406181aa044427e803b00b2323c2a6939906ca018432f85f7091a02dc1cf4061807603541b283b30222016436b86e52af61b9c07e84fd0e2a1cd45618c8f253a15342aa83e302b2070413f82eb025a07bc2e98083062e045c08a887322d201820acc17d06161e2c3da82ea80b300ec06a86e701aa04440528159055200ec1d6821107c60a942a684fd2af60d9437280fd2a8e2b0c36b86e304ba09fc1758713025a1cd412c911d0ba2082402c8767048a0a341c3824d1a690a364e294d914910166299972d08d6677c02c4209851a0e1c104428d81662de4a6c89c484ff2284a6c88ae84bb06cc3c680092c1909662da8d6c82230354088871500761b9418780a502ca1414373811304b2539ca1785db0bee0304759962a84b3035401d8505191e4c6cc1c811306ca0f8caa1852f0a52173c9994111807603543738110836706cc483424da0f609e47fb4111814a056415282a9061e00ec06a83652a8e0442104c82120f506ce5d681b28223199c372954302ca0f8c126811102ee0822088c5050dc61b943a285330a5214bc3338553266648dc09687b50e6a125c26b8111021e173423591692cce0a62126c3e30dc61b942998553088611243169433025a4ccc104cf050f1a23f20acc03b06ca0c3c1ca83b280bf043c161404d87665aa4152805f0f16013206ac03b02b20354104828b14d22fbc87b90b317950826abd89e081ab00ec06a929d02b255ec10482a9054a093412c825d02860e1c5c4827e84bb287c50a42598076035494e81592af6082415482a5049a29b412c827e849b25f418689e4841300ec1b280d5253a0564abd83b306e609341468209064654c43e6889904ba4eac39b954284bb00ec0ac836501aa4a74abd824d051a0824191833706ca0ecc1b995310f8a432c473833b04ba2dea19dd0f7067e2daa19bd0b302b10c8e53381c914d908264be8209061b1c140a186a713bd08265048293216608244fc848508fe4092146ca87100619643a1818d1e061bf2126c03b01aa0564abd929d049a0a349958f0301062b0c18694d914290c360339664851b) (q (ReplayFast.packedGroup 6 0x1584424880b0546317c15c83a484b3042c372809e83f328a40508b0f03f2042c12c8b1683f328a412c81f90dca0aa212cc1f91452156c22f82591e4e53a415086ed0eae2c1458085c115f50a8622f8a2901422c3c0fc82590dda58e409f918715ee66644d4425994520284150940303f30ac40fc8259055a1bea12cc259162d0ac612c874d10e9096651480a1161e000c5838a29336a2c6a0e0c1c1013d07e651480a1161e07e41588b1d0de60962158ca2903f21d34154c0a1161e027c58b425982162c5a0fcca29163607e412c8a29014266a45874259960e096422f82a9299221ba154d099135107e61548a29014207e415082ad8946096458d41f994520aa422f80a1161e07e4a618b1b04b22c7c38282ad1ef613fc06d882b24a62c62156c49909da151c4d48d49020a03848d8882907ce4a22154ca2901422c3c0018b16854361e4587427fa146615a139c47709d661cc9ab425984b209cc58784f30a92014c13f82a1251a0e242b597ab07664a3c35b95a3055e39ec72b8277145226a458c8e4f21ee27340f6881316210a8658f82a10286564422f42a184e62c3c22f8a350e721c14b1c96d912ed09fe1398b0f0a924a3451489a900c22c1a139c0a1145109665618b0f014228ba126d9d7043208cc7ff41afb18a06bc7d582271ec906be10f82391ffd057e94e815f1df222e20cccbc31429057ecea80590aa2126c27c903b0e3a156498192ab21a619fc0af87ef1af1057e3a085510e3a4c0ccea849b00b24a7437792ab0ab2434c0a0867f035e0d2c3bf83730dca06640af824d2e9229d453c8a7109d211d4bd7424d8e82154438e930333aa126c27c903b00b24a7437792ab0ab2434c0a081af0cfe0d2c3bf83730dca06640af824d0de6028412c8b5b183a2b4cb8f946110d909662a884f91266036c257963507f6679409a424d8e3a675402c929d03320f7a0d7c5510ece1b74a3e41998e82154402987670dba1bbca3e930282bf675402c815f0332028494e8bba8333675402c871d02265954533815fa53a0c8433a92aa826f1ffc5de40d792b20284466409388f211cc5ff405980b2035c38f859302261bcc049803b026e057cb6d8317035a0aba0afc03b2e520aba09bc0590b2e220a049c49b09f2044c02c934b0ab21c7c2c986f301265b6cae34093893613e4089934b2b2e4a6a02cc0d70b261bcc126825900b20b243f0813702d20a2c159405984b2093406b84f90936044c5bb871f0b2e165402c827302be0c6c293852b035e02cc04982ad0042066412b82410135066612680d704b2044c38f8273055a0acc32e849b09f22ddc0cc815e84e7096438f811309f2126c18b94eb22ed096612680d70e3e164c02c811309f21bcc13f83ad04e6511c12c945084ff00ec12680d709f2126c089871f063264348bb82af01d609fa139c3ad2db65142126c0d70e3e164c08986f3035a181c18b824d075a5b6c94d424d82261bcc2c9871f035a0c5c12696db08a509362c38113049a199c38f90dd0bae06b418b86070b2e16542c985910de60b2400b839104261d042d3424d8e3e044c0d6831709f2126c5bb85930de60da412698970591093606b82b10bf61c7c08981ad062e181c3799355037613e424d8b77049a196c139827f8a524782139c2b10b2a165c324837309f2126c26d83d30bae154427c84af05622b3c3b386c10e6e11b421b8fe9123e028451693851469093606b82b1035a2b3c2fd81ff025e38f20c5d87f20564214351908081af035c08984f90de6154424d818b22ee17640d685d3054233643b086c315b1062e06b871f02260c642c986f3062e5b6c94d83ab01cf014c22940d78e3e164c2c88059022613e4379849b01ae2b3c0738317049a173c26d818b07c24f042cb859509f2154424d95231eb610fc257875b01de495a126c113093613e40738b770aaa3324afc8aa7031617ec2e686011652125c69e8d0304e633b2073c71f22ee06b407395fa81af199c2a880d70a521d9a06bc6670b22550424d84f902261c7c8bb85930de615441508607062e0934b6d8113093613e438f84db07c200ec2cb85950aa212bc217916901ae14e43a08390849b13e4089849b22ee1c7c18b86670b261644379826726a6084a02cc1130aa201620ccc5290aa21d9a0c0c1811b4e08f47214181847208dc6d8415582aa08e411b8dd882ab372411e8ee68233196c1dc82ab00765e348e5815481830dc404c80c1004e377c7738f3705560c12060c099007632cc6c482ab1d89026601d83a91b8a29ea001c0030302042c372811901324a742ad819902ca03040e08f3106ae09fa0e0c6f30215030601d834b05060dc40e08373076e03047a18451041607ae3b086be838300ecc5181c120224d64cec8f06838300ec7a1830b08a2082a0ccc003013204640c0810b00761bcc56784f903320d2c0759447061a07041db41998302042c27c800302321b9494e8199049a467a0e0c1eb03810936085803b159e1bcc36e96db04fe0d5c905419980060604085803b159e154408c8199075a30c20ccc0030302042c08980990dca4a74c968c2f0c0e0f8c36e86f30aa21bbcab2909d0ecd0606001929d14da046404c8003253a156c0c0816511d60c3a0c0c099070e6064c0b8a61107a42547288ac314be13e403c8c02823300ec514803b00064a7458f80030216) (ReplayFast.packedGroup 6 0x3c1a019c03b03f20554b21803282ab00ec0aa81f8866f08dc716415582aa15b218dc03b20210bc618d833705a60bc475443379fa637ca18dceb7043a08a41698dfe858f37d418d82d3058d0c6e8038e0f04363f92187c0eb06590b1e75b8eaa85433784803822d1c1d098e01d81f906020dba12ccde11d4a0b4c6f1420f8cba07e2105c53f09d215d20a8c01d00160064009889b02a259420cdc4eb066638320a8d83911a1048e05088d0802b0054090c0a11171005600a8916822f098c7ad81f8802b005408b803b03f20c040bd817702fa0484001876102460a041d488e502a23e147f38223208505460bc95a51215048e08b8015007607e4180817702fa1d840bd89152b56562c1688ebf2b0d048600a80531251045e1968014815700ec0fc817b02ee002c00c80ab2a45005647e817b02ee05f408b801505b60b3c7c2411782ee05f49054111870e044208ac5212aad02deabf819b0086099a03dc03b10c1007e01d8cb2802b00ec0fc8f932096087c7f6400d917600540068551077a007c27c84af01b6048a00fc01f001a00543798121016e000c0a884e9296e228ca6788fa803f003400a86f333c602dc2a0812100061544cbe801f02a201ec08a81168247048405b815109d200ec9e781f882030d5c06140b7801a0484105892a803f0404006c01f001a246200dc4f32b61003601d800d003602ac00a80b7077a0f042cd858d0a9e0ce208cc03b03f204641d781228417484400a415180f624e200fc0a11175005600a807b0b3e163437b401580f6082c00a80a1003e25b4085895e803f0054050820b02a2007c2d5903712cd007e0a8820e802b082c0a8800d003e006c00a88d9118e67cc465420b82a2671c1f14121824222ea0a8c8bb024265f4085854d125504860508918823300ec3df81f880f7082c08c85ab29d201ea08cc07b26fa082c0a8894d08fa0484034855b0232003400a807d016e05ac2438d6a82a3054403d937d024213aca8388490f520a3c28d891c82a3054403d80b7077a0efca76949f12e50546090807b04160544080896282a313ac1bf97f92482225c3b7866b1ebe11b4b3785648243082c08c812080f7082c08c807b024322ac050889c823f0fa46cd40e590920ccc1a792a880f7082c03d88bb0142038406f89530dda240203dc20b023202dc1de800d003e16542c6801501ca01ec09088bf119e22b419e8067023e48e44208151337e5c5c07d88c30c3617b20a8c5ab12d613ac240855e82430054006811901ca01ec10580a112b6237c033815081cb082c08c80b70aae003424e83bf002a0964032807d0a021854072846d091216ac4b584eb0abe210491c81210206041c26d8715116a0284488425984160964050895b305a054615085ab12d60542150c20b023202dc1de800d003e66fcb8b80fb0542253212cc20b023202dc1de800d003e233c12c816d337e5c5c07d88c300d20a8623f84851ac1096605b825909fa27ea12cc20b117e233c08c80b7077a0efc2d5896b09d653dc42092392a1622d412c88c30a02120a12cc00d003e01a49268d5d02062ac407d420b8416083e1f1803b001a006c05580b70782166c1df820f2f0667d423586af0d6e0962105c633016e127400f801b04161d040a289ac8417006c01d820b0e220034055859b0b1a19a412c82c70efe0eb415042c7803600ec00680ab0b36163433483bd1da10a8601d81f9002a007c00d800d2bda009c2cd858d0c6619a47a44259807607e4006858d04ce35ec14181a282330c3c08c8505066d04661508259007607e4187859b00360b1c1a5820f0232154ccbe83e2858f0c3c68d82a104b21b94561803b03f20c3c18d80b70aae4124006859f003e0b1c6459435026a40e4672833b02160c8419f876332f90cee006801f0036005462296508643042c061425985420c8446a825912dd0cb601d836e86430a8401d81f911760d74187836f1e610c6609f84b6854302dc2ab9049001a167c00f85a30036163400a82a1065a0b3418c80a12ca2235418e834f064225ac2d592d523a6233c46c91db0e110c6619682a1061e141405b85572092258c4fd88bf0a8e244416680b7028649244b3813f096e0c62196c2a1061e141405b855720920efc1968911117e24044b185470dda254c19b85ab23d2259ca4f8318866f27ec05b432d861e141405b80a1116227ec00f80a1002a003400d86ed118e02dc2ab90492ca216acbd8909485430c3c8d486e5016e155c824896b0b560a84050891112a60cb405b8711268a0c62150c30f235216ac3a680b70aae4124006801f00360054b2888bf33860ddca5c88d90e224d1437388cf054222c2187c31b001a166c00f801b0b1a005419d803b2bda0d0c187836f2c3e18cc91083372bee099a1a1c33b02c224ac372810b11750cfe46589030146370219dc32102d10ce6c028445090e19a219bc59b0036083c134432da972259a190c31b06410c8e282915b2071099e6fb826703f10c8605b83bd0782652a126c24d33ae3f74113902886370c3c05b85572092003400f83bf0036005431980ad015600ec86c896b0632028446588cf28f6594218cc95b12ae51ec488430f816e0f8c2439782861b10ec902426984d23fa40fc430586f6575215ccedd21290ac61b0837f2fc50ab61b0837f07410aa62758e5107fa2102150c4df0a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x40408586e500062e345f08c58870b1b540808003171a036c499838517e5085610a94ba816f085405b4653842a44d219bc215066d0d4610a83508ca308547c441f9842a54b2078c21501e101fe03f81f88c9b0854cd34275842a09d2324c65903f1128e25181f8807700ec0fc4647842a54d231cc215186118de10a88a48c670854bad462d842a4b92311c2151ab1188610a8f5c8c3f08546c5461d842a33a230dc2152bc9183610a86a08c17566c0fc4609842a6032303c2151371181610a93cc8bf3085466d45ef900607e2241c48303f105fe10a817e8bdb085486345eb94e607e22f3d54303f115ee10a857a8bcb2c240fc45e3842a43ea2efc2151fe1177690681f88bb70854ce845d3842a4d622e4c2152995170610a8fe28b630854a5245ab842a48822d3c2151965169610a87ea8b470854703459f842a2ad2204c40903f1166e10a98508b2b08546b8458d842a4d722c2c21531f515fe10a93068afb0854c824577842a521a2bac21530c515b610a951c8ad32a1c0fc4565ae0607e22aec2152d3d155e10a96dc8a9f08544304527842a596228dc21519f5146610a95e68a230854afa450f842a4eba284c2152b5513be10a944e89b70854abf44d7842a4fba264c2152a3d0dbe10a910a86d308548824345842a217a1a1c21526a10bf610a86d084bf097c0fc425584aa07e20c7c18f03f1068e10a81a284a309440fc425b84b607e2129c25303f1095e12b81f8815302a40fc424b849607e2123c24703f1090e12181f8848309040fc40a7814e07e20c6c18d03f1067610a819c833f08540cf42af842a0aba153c2a703f109ae13581f884cb09940fc426184c207e216cc2150cd108a610a836e842f08541b441e38cce07e20e5c5e11111003600681f882232a3c0508c148203299c01d81f917ce04040e58b4d17e22fccabd86e70de6277c4ed80e10a8a00ec0fc80a30221072e01d81f906ba2cfc5f94175843a086c10b90591c32543c7ca40e999e603a410c821719a903a667e821f19990306ad98e05049e56d2011c343018200ec2e1819f00464c1c16695e519d21bcc37390f32a3e02940fc830103c600040ba82251e0e3fb475699cb1fce0eb40a38ff701d20bf4bab87aa82eb00ec0fc83971bb637f46e38e171c220eb4113811d1c4638b417e81750fce1fe41a28c3f039645646f741e3807607e405285c319d257941a183010182547cabd81e31c3e37f46e38e17044e04741578e2d13261aec61f41e3814a00eca8f85c3260e1b9c67495e501820d0cabd81f90602078c7f98229055e196c83541e3807607e40f1823d044a3ffc35d82d883c708947f68ead33963ff40f1814712e90c066cb8d81044a354a060c0a50076170c0cf80072bca07e418080c0897300ec0fc83018fd637ea16cd0b30c3d0306052803b0b865794060423b80760aba08cc2271fb10306afa8266814b0a0c07580c10232029406080eb050600ec0fc82d9047632b465583011b124fd4c83430181d632ac656803b03f21a8455a87610eba352c6ef42d9807607e497982c3294a641a11dc0c101d600ec0fc830109723c2416c8e910ec208ea25cc03b03f20c0406080eb045a6274075803b03f208ec3af87650972641c63a8c73214112e6075823b0ebe00ec0fc86a113ea093c657914a847700ec11d81f883633c2c76f8a3705a24862052c0c101d600ec0fc8301050604647ed8003007607e462080a4823300ec0fc957f1f12381c73740c1a8860464141803b1f1203ac0fc8301294a0304020910105cd030601d82af00760a0c7c48ecd01d607e432d80c10cb600eca52857b1d620ea407581f903622212175c63506c1003600682ea894700348b442f3801a0bca24ec00d1a311266006877a837b00340de4497801a188a24ac00d2ae912260068922890f00348f843ff801a0ffa241c00d237911de006851088d70034a7a4131801a04c2230c00d246d117e00687d6882f003441c440b801a6582204c00d0c99100600687c287fb0034a4843fb801a19221f9c00d32fd0fc6006972287cf0034c7f43e3801a41121f0c00d0bf10f7e006932087a70034b4443cf801a598a1e6c00d22050f1e006960487830034a0c43bf801a52521dec00d2c050eee0068f14876f003430643b1801a1a021d5c00d21750e860069332873f0034904439d801a466a1c1c00d21dd0dfe006928086e300349154367801a0eea1b2c00d082d0d8e006909c86c300342d24021801a0082111d9db2fbe088c2ef43138e721c1418990e086b3150cb1342e185ae56fc17041198ec204620aac37302a90d462c79738869b1304267813c868700ecafa41d987060d0c0ec81db1b1d0d0e9778f92864300ec0fc835d064102de70380b6851b0d7414641d78076075c0fc4101859a040219fd78f17fa30242388c1a85cf0cfcc4d82e6867f3a4c74a82d11d150cee196836a863f0cec50b831f14990cee198831d14250ce66798d0d043631f20c4c8311e7100de2d8803703b20fa4aa48188837f094c0f295e480ab015478881cb037d00ce0198283002a479c19c832d00650ce6c5a8394806700ec0198cb306e600ec19c403380660ee219cc15503f10cde006975b0cd21674314892286170c2c10f8b6886173e741128dec806300c47ce8ded047a3eaa018c30b006241aa185c239066d05561858ee9043e) (q (ReplayFast.packedGroup 6 0xbe92984ff015600bc01d89a6805f02ac92984ff13aa494c27f828b13c6147c92980b3014613fc24993610a9649e4029835d1b5a18dca19802f01be0aac72d40aba4a613fc4be925309fe13742a592790a3e53a4249828b020a08843ac87250a8602ac06f83c3094a20cc3ca8a1508aa297a06fd25309fe152c93c80df098e124ca7d803b26c2014c09286210b625d84114865707e6071a114c03b0886045420f877f0b920eb40eb41c7ab422c82092d3610a96014c30b8447088a14cc3bf83ad097102ae2498759020a494c27f828b29d2147c2a592790e4a150c059803b09ba13040298555055652b40558373071252cc3e287c7219648e425283c3038e02fc03282f50249071e31b857b0c1a28ac0e385c9083e110a110d25309fe3592031c0630041071e32b914b082e0f3c3bc86c6831f422c2e440dfa9d2124c14593610df502fe05f80df1aad04ae2b586830ae1037e06f92031b3d033611480cd0ff6001c14185d304c613243b0834530d60b1a066c12b0c7a033414185d304c613242e1834505e104ae3fd80072572033414185d30992098c0c782350255063e2848262825738441698dc6821f3414683853881bf480c11040cd819a1d8411440cd8ff6001c3f482830ba637d2057c5cd05d5021e02986a480af015c6a6807c80af014402b400580760dac37186e50506021caa3805f04c602bc12896df069206841918005199e0e2c73280cd200a40341698eb4819b033413180df063e36340e38fc081bf014c3d780df09be199a06fc2630696050c95240af8506021caa380ae819b2f0c34b40af80760e2c732904f114e098a043c05f00760dac36b86e50d4e4c6c38a828323ee5b6c7598aed08b1017e14186a700be021c05780cd26360b0cadf9934815f0ab4131828300a60d2c01d812b015e27acccd8c130dca307c9ce83731f923102057c03b021e021c4ef812b00be1a9c238826306963d147a4962f0d2227a47a586d90dca037c057410f821e04ae01d808714ee017c35384711e8a3d2434e86911e7e403c7a540df80a6098c1a5812b13d6307c06f8d3b0f8a4e52095c283002a098c1a58541021e277c4f7962f13d21ba41d889e708ea158c9c6883d096a5f14942410f84c60d2c06f8754815f27c4a1189ee810f00ec04386a70506005413186590dca62d4182839101fa3a6415685a0810f1a9c131812b021e47f406886b902561a9c08791fd01de033c86780170a0a0364153805f08e20a0c2e1818f015e0adca8a80870d9632143f742b7850600543b1942f08be1b0a0c7c4710506005432c81310cee1b0a095c6a70a0a0364153805f0506005401d818f040601dc095418f8d4e141406c8283002a00ec0c7812b80420dac37293fb286d033602f86a708e20a0c06682510b86063c09585f5056e1a6438481c0856f0a0c00a803b06d61b943b18deb08be40e2095c12b04c6145474e412b8506005407e985f0dca12ac09581c132f21a646628382825713dca1240cd8d4e1ae4131405f8d4e098c2ff86150c220334497812b00be1ae2095c6150c22033402985ff125e1a9c12b847104c604ac35582e7095612b4bf0412b819a07b409587310506005401d86cf07823dc4367828306d60b14b5487630eba1adc1c840cd8d4e00ec066805f056e0dac13186e50a49017e14191510e6647f48cf805e819b17f4353828304c61b0432c86e501991b061318283026a5fac3c640cd819a1ae66408f28819b063cbf580ff019a429a2fec283007617f407e86e506d51ade2ac90d3283d17f6353826305ce091c0f485fd0a2b145479445fd9d223a341368e8e8a4b0ab42fe8e9c82571cc435382630506147424d85250a5a14bc174812b01fa1abe65b8cb505a63262095c5250996133c8fe812b214d1aae131828301fa0b9a353c053007605a2352c12f02d907863c68262817f36bc05f81e08d47098c029816905cd1a863b0836a8d2f0ab450b418983123c1a238c1e30675102e1b88538866b055cb924331867e028423842b184ae169c01342ad8d2e028452586a105621414156897f01420a0c00a86a3316a50943728a670bc216d436b8a63052223a42058a6085630ab44bf86a101420e5c131834b14d20dac0af833514c60dec8f942ad92fe1a8434b80a104c60d2c1588a4b14d229b428282ad06622854a16937114cd0ac64bf80a104c60d2c1588a6c8d430dec05086a08d470e5c1b546a192fe25f4131834b09d6041419994f08d3703bc01046978142014c532869701420d2cb9a8a688d2f098c18e8377072e0dac050805306961b9453291f314c51a160c38533096d052e070980f2192052a131c2630d091a1e3b58b548d0b0a0c340cbe3147119a62df82d8823319a408c901f04323fd208cc233023119a682c8fef043a405202dc05b0b2a407232acbb90ca9199e5298a648ccb16fc329465f8b5a451223dc6a320d111c623d8a8908e229fa23dc47b08ea29f21ddc591083a0eea32ec5fb2df5196601d836a8cab29741a98a6a870b0f0c9c841c194ce1b5401d81c106ae2d341ae81010216000c5c686f318b61bb432a41c1870a2d3436a81c102011956a718c56870b0e1436a81010216000c5c6803b0caa196462d8b810f7220fc8be8e51186d19660a185410cb200ea32ac6d50202000c5c681430a8200ec32a8659a78a1edc9cd46558daa) (ReplayFast.packedGroup 6 0x3404010866300ea184c0f480af19c61a4c685414b827a31e463d823318ed04f609e87dd19f904f6118823d1a1100b6648803b0996133426784c102963232013c02d004e174c013802d04be12440bb852d093e132c28e84c10896157426d803d082616141db864f0279009e016825f091e12441f2852d09961474260828303be112c2df828708264a4c30e81dd00f233cc31782eb004d0a1e141828703e60ad423c84bf067333cc1128c7c850f16fc0ee8cf30b6618bc30085ec83bf0a0c016825f0876077c28c81f30492071a125d8bf1a5633f471f8d2d0d2a277a0efc25f0876010c141802d02ee128426584c108265bb40e3808f00420f6caf441dd83ba31e410c8c7683bb089410d8cfc827b44bc19c402d8a5a1474207844b03c6126c24f980703ba14b428e840f0896095412584710076097c24784910bca0634016849b0942133c26080fb027a0a1c6868d2f1a42350c0a5c1df02950776296851d081e112c12a81e30076097c24784450d4a011cc40818d193e343469081dd18e11116296851d081e112c12a849f03c6126cc03802d9a1a00b463e440f82ee128426784a3081e01cc868849b09420bdcabe41dd83ba052a207c03b04be123c044c16d1985009e0b68cbd02ee126c250803d050e03ec65f8c990b52009c044808b1905022665e852d0a3a112c6398471049632e467981470111009e296851d004e112c11c82830ab9097e29684cb0a3a13042218445081e103428d825e89bb2b0c4f480a11309117e2f889b6847331cc65c823d044a08c46608cf319623e2c6414027804e010c2778c82804f085c01384dd08be32e2013c2390492009c66044dd849e33ca25cc4dd1ec208dc25c44dd830a089425c44bf8076000494995c0897306146fc821f1bcd12de66f8ce10a7112d600385a4896703d4cd044ab8c1a452a24bc5070be508e66608cab047232e224ad6f903fd0c0e1f68f3b00561e6a15ec303057a0732249c0cf01f512366e6803a88f3008c8974063899e132c250806288bf087c655445b8aaa126c2a4839488b300c42d381ae854b00ecad782a500751156029854d08b5101e2a684c327a10c2e1138e2c854b0a941858dfc854b0a9401d439586d215d48b087e8872717c451d422b84c6585a0c0cd4f091a02ca0bac0b30302375204fc02f013d046628285f6813f117c340803b04c6027c060c4591ec5027e131809f0182046422f83930d021ac41ca8001139a648a04fc1190cb61a0401d8b4b013e1152060c1190d0200ec13180c1295a136a060c26302ea030482e41758726321a060c45f0d0200ec13181752b6a0aac340845f04c600ec0ba95b502321ac41c980c1046e101a0bac17504563d82060c11908be0e4c340803b04c60a1406086b1080e087c7fb44079ec23e8413c8e412bb23d5208cc45f07261a0401d8263080e11e464381190556194482e8493044e087c7cf44939ec208e47fa447988be1a0401d826308f2116408b44798d02101c22f803b04c60aac1d686512f19101e22f83930d0200ec1318267190e101a22fc6810076153c22f868108f200ec15585a304c600c223cc01f0d01117e340803b08be15b4340803b08be11e4131828500860a6223cc5a5000e613a22fc68104c600ec2a781d68533407414c8e0a88b715d43b34393805e1a040018b4a84e719cc1394387870e0e4a22cc24d2a1e37ea22ac28d148d105e01d85e3043908a62c8822888033d8c2bb8dfa8727605c41e95790a1a142c1c942298b3208a21f9c20f054e2c2a0dec4b70a6619f482685bb03790f7ea1085d50cfe0e721ddc589077505d610c8174879f0a9c32443cb88f24e7a1cdc473097d0e0e47a811686a717fca6841cd839a3a6a078c0f10c9908260838208868b360c00a431f8c0e00ea057c17b015d0bc6586801485d7083401d42e78b9600ea163c937002905f60be86cf06c10b16379801507bd0b0e0dd87ce856f06ec3a8428b86a61f52143c1f51eed06f60de849484ff0a0c24b426b982e0702130cdfb04c108a6200822187421d9a10ec8f704d5054e32e868c81bf054c6af80df1329071e67981c70432089c68441c799fa0874695414b87362af2095c17b0b22166431783ca824b099c2e4811681bf21544f6402f8a96124c017841b2166088401d925326c2131486c966709de2eaa02bc41b0a96015a055c2cd0ead00be05580b301be00bc2a584930516311c93c8e7f08e630ea06fc0df051602ac059854b29d2124c09284bd09661c14a518c2915424a343ac81431cfe375c50541258a96124c14598170f6e0494545845b028600ec9468759014665244fe4125870e19cc13f877081bf0a2c055802f29d20e5c143851308b60dec382867304fe501a055c0df0a96124c2b584ff216602cc01780ab1cfe049423989810b0627e2092c9830b0627fa055c54b092615ac27f90b326c253a44ed812b02960a14059968b010615bc6ad402fa4a653ec27f99b124a613fca74802f13c200bca7480ab007629e401794e9015600ec5d040ab805e494c27f854b24f2147ca7484930516014c0558c01181a30a4034847314f2028c1ae8e1b0c6e364a055c54b24f2147ca74849305161d64534854501c204941ae86a8805f494c27f849326c2152c93c851f29d20a2c05589db005e038406f814b024b2f3476d8bd881bf124c2a5803b0255))) (q (ReplayFast.packedGroup 6 0x84415581c0803b20443ed400b80760064029800b098e1c5c38d871d003a0c3490284350a9e0a942dd854b02ee0d0c26485db06c60324c36401d8016131c38e871b09aa133426c803b0032014c2ac801d0c4215ec30699a9005e152c8599205037218dc84f842b104a0d941d985c303fe0aba00ec0190076002c38b80cb02a2131c38e871b09b2014c133826902ee170c1a184c906e2165409d801d233a152407883ad295a07943c083b105f252d436990b30221032e02984550b4e116c00e40bf8a960e5200ed6b50dee08342e182688017002c2c482eb003a170c04dc03b00a606ba014ce811ce6089c72a401d8b76002e01d80290016007400a82c7335200bc04d83510de603ea04dc05302ee05ec01d862104d100a6017803b00a600a42a6969124e6153c1b9809b05020eb49ba843b1bb600ecc5182251e0d026e014854d0032014cb4890b32f164c0c01d854f253a55ec3a08559013602fc2e48dfa817f07e407484aa813700ec00781d326d2080401180e931fa0982014c03b00a61564065802907660ee41c4816103ae026c2bc877904ce071c092854b2115026e00c80530efa187c2908747027e099c09285b10596034cadd80c8805300ec05f854b003200a43a3809b0aee1bdc069c4f326c210dcab54029817e00ec016854b0052032c02985590efe0eb401d818f0919026e00c90b3017e00ec06580d31d46152ccd4802900a614cc29b877906e23d4c768816f0bae176494791130b1a437404d82ed079a52d436981118222028c4be411180a6044409580a30e4904ae029863f20d641541ae82f482232e341978e69047a0d52069d0b30f061df41d68ed1233a444a05fc0290076032c02980bf04d1032e16c86530e921df205fd0b30a9666a4014803b00a602fc1d68571087606ba05fc03b0efe1e0c3a38371078e1764157863703fd00a601d85790c3d006600c8029017e0ef41d69402817f13f4ad8802f09fa006401482b30196461c38880d3056602fc1c5816323da4c6c089981f3315034e27e857328e23d32065c7110e8e1d241e08734817f07dc39a40298a9600a2057ca1500ce25f202ed7eb0e6900fe05f85671aa900a609e80530052044409e80530052045c10e808f283e1d24109402989fa1c4439a85c30196436c27e856b027a05440958019005e1c44029855907fa0dcc05785ff0c2a12241b8817304ce0274021908b2b6210ac29c814101a601740b180212876036c731803f0052151c413814c82e72d9c22e85b6815f02bc2e1801909fa15ac09e8151005e1c4402987750afe17ac2c9848922762d9c0e290bc815f00642e186db00a613f4095813d21b615ac06582f7015e0d841fe855902e502be2c887490912453405782670086058c1f1813a819704f40a88019005e014c24f86432c9a16d410380af30ba032c0e3818d004e391a0a8c053185504f6793813d09fa152c86d87110b7604ac00c85590e6a0ef40a8837102e7173cbd1816282a313f43888735005e507c8d299f8827b13f400c86430baa05ca095c019005e00ec1df812b0b760cda095c03b003213f4323871100a615640eb8267038e04942e1831f0c1a024439a85ff0a96102a088c0cb0705037e4ef95690221032e31a8629022d006685980150dce00bc27e80530032035c06580df117a252c2a3847f2b6204ac37689508257252c2708711129e60c4414834481bf028446080150dce014c01780190196028400a87230dda0bc4462811b0a8613840a883452d2e20a2065c8d30142258200cc0150b3a05ec0bb80190b2e163c01d833704fe1814134408986b6297203ac3e72849018e31a86c2805b018c542802c80c700b4949806304aa01d402184ef09820c34c5f8165190501d601682551a5e590c19c4063805a132412a404b809e0c0a016c02d09420bb4880402d8a5a147424d80272226112c01689f51a8e094c0318cf3044e34ba016c06319e646ac24d802722265bb4c5f802d1a6e34746528d3f18de0fb408e89d6805b094c02582270059018e129804302ee4444047885909ae16242ca80628097014c4b482b1317e0ebc0b6402da356126c0139113099a133c68b8d251a2234a42e196ed037e62fc6358e3f062e33ac1f682ff1395009e013804b093614b424f84a1099e147401680530506098c2c6803b04b611c42248405059203fc868816d0d5d00fe1478293184900b624d80270b8a127c26784c1005a00fc20180cb007601d437f86f705ee505c90280888197009c24d803f0b8a127c2c684c906de0774176861303e604f4057824b0196077c68440cb8466032a03ac52f0bcd00b6013804b02ee14b425084cb099a133c2608287082a0ad4095803b03c6097c64e808b0946029c03a807328ba34e4373849d01be345c0168cf88257132c2608415004e171428e836f0b2a01e409e8249025648141758238856b1304013849b0b8a127c26682b4850f126c01385c5093e13342608287056b1cd437b4287804e10d43f1423982da08e212fc49b0a5a132c28e84c119ae094c22441dd8996126c260802719ae0dbc09e86010b6504f667981c7087e0772065c02706de0a0402585c502ee127c25084cd0982347468981c7027a31ec21b808f0042198c03a861303d202bc67780cb0b01077e013836f0c7a012c2e28177093e128426684c1038e04f463b8437011e) (q (ReplayFast.packedGroup 6 0x33c01d80150d9e05f4c1583630e8a107422a863a832f00bc11d818e8323005409387350dae1c4c0e3418f8076014c81f818f0076014ca47418f8076014c13a8117000e152c20b8e270b9504d631782d8819f170c2dd80ce81d72df41908a44819f162401d8053027a00ec066c053006102962f8801a80ef08bc14c404184c645447a1400586760104052800480bf3d1434f8f16800b085c0024049802e4fec89c8fb68083010410b805e8083010402483af321e17d2024c03b008214141318283019a0cec3b0875d01d608d48fe81352cae08b4269807731fa06a2020c33b00820a0c37287630ec208cc0248535019e44e4225404980821d8c372875d04661d840fc8283002a0e7420e844b2c120124c7898812c5101060fc8283002a010426684d10676064439886e5073a080c023818e83230cec02081f900ee13442668283002a1b941ce818f81fe033c1dd4041867663c42829609285e07e414180150dca1d8c1ce87610eba063cabe89f500820f8c0678191214e03acacb83ba832304bc956841d1e9a110a0c7d8f12c121d843b1942f00a65f8209dc4d1099a0a0c00a812708c20e84212411f823e367c83783ed20e9047e08f8d9907de41c208fc3eb023d04b60968da91cb608f46d5412d9c963982095c6dd0dde0d8208cc03b06ba00ca079d2c52225037607984f901b103269b3885a813316a412540839b7a370c13b8dba810300b40c7406b80662974536870d05f6318c0358a6309be015c84a9261107a21044248a6b23ca205c405876d0ee20a7439b866b142a5c2409b83f3042e4782035c03314ba29b417d8c6300d6655c534406b8066297402b8a6d0dca29ac8e986ed013d015e17d8a67006629742ad81691e8204341bb831d06520c9c1928393026e25f450a99190dce1bb45358a6305160634c0e8b20806700cc5348287001629940018a4b09d2015c4258a6680af00ec1428033050e002c53280030d1e015c5359797124e098c06480eb019a06c202bc03314d20a1c0058a6509d2000ca83883d21ea065a019c05714ca01ac535853f0066299c00189aa80d700cc533805714ca000c52586e503222b0a019c03312fa015c5328003149600ec45c80990c1e180c3088a5f00d6285403682830656363c30e8083010218b202bc01900ad026608c8a6b01ba0aac019809907660dccb0b897d14ca000c2758a4b24c233745364119917200cc4be86e50dce62d45618a3900ae47745324099855600ec19d80eb167a03343b0809881bb0374074c0a50675037650a803312fa03740ec803b1172020c31b8a15006625f406e81d91172020c01c803b29ce04b452582b72bba0cac86b812b0385020e01d80310c96126404140dd942a48bc01d831f0b360dbc2e1819f0c3a001c8468c3f14be01b46168301047a16946d1406b942a28e40ce93be806700ec45c850500d600ccc5a80dd2c3e0f9c323833b018101ae01d809d01d208bc03582ab0d8a033414c406b80760274074822f005e29940018a4b142a01ac3988119050600c414c8f1d2dbe0c8a08cca15147215fc57e406b81d200bc532825d013a47ac81c8a5f0bc2139c23e806b0abe210440d83f926020f0ccc78a6081d300bc5328003023200ec45c85bb08d6192c38780e9285e40e42bf8a150d763dca019c287023200ec45c813b0b76196c235864b067629ac38780e9051a50bc0198e1e8277015c53282870a0a0464001803b11720a540198611055650bc23b86c3099a134409d8439211618c41ce96bc80670a1c08c850500ae29940018a4b142a0c7c15b89b105860eb40194295949600ec1178c7f18fa382c1558a152dae3f82143c057050d097629f853d14d61b945614057807600bc533829b00ae500c8598f2702c2297c53082e512f9015e0178a690076299c14d8a6d2166297c0c18a61090a4d8412e957b12fa00bc533854d2e42297c23f8069090a015c6cf425d958600ec5368a690e0a29ac1ea8543052a299c31f83130e9e297c43f91e527ae09749ee4295805e0a1e5328003168909fe06686c484c300bc26384f709ea13e452f897d04c20b14981426194d2299453695710552292c1a0800314b9097e24d97d884b3039c01d825580a605a413191510d7107860a18a5c81e703cc34d40e78076098c14180530b6a078436795470dfa039c0b68f42846b04e408985c6840f422c1038264845b08b474f423385064fec30282568463027c5a6422fa3fe08bc140823504620334835422fa3fe0a047168233019a387a116c259045a08bc70a82d10541092e1f683d0847305b435f42138aaa57aa103c09721d5016637786dd00b20d82064c0c9014907e628281ee83ef179c0f18ed083bf153427e805303de1b5c00641dda28e4c420ebd0b311da12149b09432830b12e40c2413b89b2131c31686050275074e19f833107d61e3a049c093181611fc5fd41c58c520dfa00dd0b300362d5c1c9809f169a071400c86e502862d8c93e8b60838b2d7c5aa801b16ae00541c9826302860e6c59c81d3038a04fc3de41d38a921bbc36e8059038f0e841b18766838b2d8c5b08739013e2d345af90b30d0d06fe5de8abd176635d45da417385fa1d9a0a6c715052904f610a81ae82573fb410f8f92824b415411e8e1682230f641cf40f18c5e5702074c505090d034e11b8c7c819714f45c840c98752) (ReplayFast.packedGroup 6 0x49c79d804f0132203c18187d9065e05c2095ce25044a3fe2093cffd044a38aa078c0eb01e20fac6c082191b0d03c681182191ff103ae81282191ff503a60028d9681cf001480e40cf800a3f32064c5b502f9030e017912e817b001466f821f1a5d02e60028fa720ce087c7fd4097800a3d8a044d27722f60222047c0052f9d021e002824c80a70da404a850f0301014600281ae80630014018404180823ffc11e8dfc80830894185403d800a01da00bc37f2605003e050890c800b00141878097000b003c19d800503d600ea002c33b042e38f43a680051ade005c6ed803d04a202e478b403d88e23d240028d6f001e3c1c00b8ddb00a23ba401e8f4b30aa216c3e898ef0376425cbbd403d84f23bdc8aa8f4503b61a443204017800a003c00b8041007a085c19d825708e21d347838d6f1dd25d047a4910911dd010610b825a807b005c04b4035a2021e32002c04100a609540028053010d001613180410f1a023c238803d04ae003c14180351fda3e4c80990550c4e440419d80110eba02f40dd81d5267a00148294035811e11c40208263006a3eac16f8ed8806b014c061836b00823a9401e808f19be003c7b282630f1a3dc401c874d0ec61d741748df1085e3b5c7d280350b5a197c42d910d078a39141f283e927ce3ea4002c00501cd030e131803d011e095c00782df1d723ab40e8862706761d7405ec5af04c601043c6808f007a1d343b182e9085e191476a80c8811f014c10b4087abc6084a020c03d0576096a01ec041001e0a0c6fe808712d200f4705826d1bde079cb4d40878082385c13182831bda0b7c1688dc71c2203449f18dda80a70104007828304c600ec00b8e1700a637b416f82d11b8e3bc4068910080a7005c01d8969007a033a00bc03b0506174c047800f0076005c1d786be802f003c78980171ea10146007862500a5010605e803b00a2098c020878d010e1ae2020c0bd0d4e014402040bd80a2003c04e82230d420274028800f0446023e3b0832c80a711c41324051850600f4b4d809d12d200f4067803b001e098c04780c319e63f7467a8e5700a23c1c0438ead05a63f9c3678f7100a603a405e8ffa80a700ec043805302da00140998ce721e503a614184050866109c9f591130a7200143ae9870818725a404e803d019e030c3538f16819f0a0c2ae827e818709b410d81e70d4e3bda04bc05302d1023e007828320263fb410d847104ca00f404781a10b0e09b4ae98fc6811f079c0ac4017801e3c4c75f94e4801f023c0028017007604dc156809706960a0c00780c30a82005c01d81e1011e091c13180532b0a49945db883f0f72053c06d84532a8e0cd204bc01700762972007c00f024e161c06780e9002e091c12080970e5603c204bc00f01d2005c123824103f5003e0938587019e162c074833b012e1d041418ec70d16003c9a993fb037256e438e80eb0629049e00b833b012e1a2c3a08559011e0014123847104820a0c3b1825f040d03c60478005002e00ec131834b0d2e0ab40a18ad72b0a2b42075c017048e090401d81fb06121a8a074c08f000a005c1238258819f025c31a833b05060054095409786761d04b8680170efa1c6c0478005048e11c4120803b04b20adc36180492ce62b52047c017067600ec141805302ce025c22880fd312a126c2a8808f072232ec138408f86761544047409780a6005c01d816704c60ab452e88371d39023e2ac82710d16190a024c0cf210a420c34a9026802f153c00b83690af2135c10b820d0fd2169c2ba809700920aac0744049875e167ca2d8449098627dc63685910b120a0c1e484032a9604ec39a40178a9e0cec1418553011e169c3f480172202098c14180490459023e1b4858d02de112c0478526819f421c81486910d3e40aa044c089177d03360a685b503bd018e0318266818f16ec09a409b819a500c04d8231019a002c063854d26ea369424280f10502033c51f8a451492060c51e40cf819a031c0b98127233a55ec07e800b0ab62502063c0cd233a2b0c04d800b00a603ac063832116a1031e118803b148e292431f80c706b1026e01d809b06ae002c143409b819e00ec029809b0c12068c00489068137026c01d805302e604f62a795c081370334067803b0aee049c09e809a82e703348ce80cf002a1bec37e8593030904f6066919d0076049c04781730df5049e21d912c81e3326c066c161024e1524279802f01e24f440668435095e114409e803b0bf2014c2d295c081e300ec09385f9019e014c09e80f1019b049c01d85f9019a04f60938161007616c40ee41278016033c01d813d034606740b080fd0636014c200966703ca0eb42c285770ab600bc08080090b1a049c2a68f6d21661d6c0ba84c509fa113486c90f30d1206cc4388c872a35049e37d84fd024d05ce029854d02e505d6067803b027a06742bb80530b1a15347b6864f0346002400380150aaa4814214817504be3eb20bac1ef073903c607882d8827b00ec0ba818f027a1d6c21d84310c1a101a09ec175031e00ec2a580530ece1d1409e418f8076152c2d880cf0aaa1bfc37d985d0d9a4e646f8908b028905d68598174830b014c2a6822082eb05d4aa5803b00a608341524175805e152c0c783ad02c203f4067800b0076014c27e8f27032235b40cb85ff0d1206c416a831102ea153c64381848363)))) (q (q (ReplayFast.packedGroup 6 0x3b600283fa81d70014c9140dd800a087206cc0052f2d035e00287668183001483640bd800a349a05cc0051a6102d60028f2a815300146974097800a0ed2047c0051c3d01f6002906680f7001473c4077800a417202dc0051e61012e00283b8808300dc01d4017800a052a001c03b0232023a000c005000200ec001824d0b4e01da001c001002e000c0208097002e000401d8003006e010c025856c8083001430c803a806f001402091528007001400b831b192e00ec01682810a220e540ca82ab0a76016c08c855316e22a7454b800328f6296200bc0050002116401d40018076153c0028017006e34bc6988001059a00ec06084bf0c5a4a4c2208011011a422c315813f2d7900de01d83570065005e00b807d00f6025c01b40999ff608947144037800a00ec0008d311a5e12fc3169293087e10ec220808d1f3a418c05c862b209600dc83486bb0b5501f601d854f000a005c01d8dfb1ec6010c277803300fa39e204bc03300fb04645b84017800a154c01d80970c72005c2b684b50181005e00280970aa600ec31c802307721984327865b0a9e37ec21d8431002e34bc05480990381005e002803b1bf601f42a9863902ee02b401183b901d6086468680b5017a062c00b81c0817b008c01d85d90402170404c80590d1102d62c983b70ba2173423196308153001401d800100b6419c0fa847a812f00cc04b80b1000a00cc01d804b2a1e155c0548347075a084204bc6e50dce025a058c03b0a9e0032025c0050076154c2ef804a80fb0014025800d0046064c0ca82cd02ee154c67980b12f2e196c8f086f30dce08ac33d822926b602b429485fb0d8621742eb81531a3e125c03e40ad8dbe02b2058c005001a012c67983b901320704be0803a815b00141d08363259102660028023032a05dc2a985590e825a4432786df06fe0d843be91a50bb2175c1008d1f02c901c600283b2809700340118281055607c40f281f300e20eb40258ff7004606ec1cb82cd1fda3ff47d78d81009e0262025c0050076008c0ca805b03260894113804b007609dc72784ef1bdd012e6ce90771f9e41e4711804f087610fc208811f20e6012c5e382451791026615e82f7339501c6002800d00460a0401d819500b6064c78382251bb613bc71e400d800a0034ae0800d013202b464b8071095502b63ad8098814f1a246df40a5800a003432d81ae80b3106cbd24011800a0164008800d035e196c07c4011800a026405280110cb6070404d800d2b8210ec05c80a70dca02a42408a408153026c5a98b4b169e000c27494b7166d029e51c809b012d02960198005001a570404c83571a6234bc3ad84aa813300140d7800c812f042c5a54071817a33ca008c0110422016400683ad02a9016604b800c80230034008809680270014ae04011800a5e5c07c800d800a078c3058013001a1d3401d8305000a3b4c7d18ff720ba004483c4013800a182c01d839080234424bf7400f800a4782006c00500b2078c134800f002600ec00880a9022e03ec00680ff056600ec0b480a701b9003600281e304d202a400780fb00b2004c251803b002205a405385530dce1bc436f82ef318e582404c80d900e213141e980a5016a07fc2ec800c814b00140f1803b04d205a40528ebb245205a41c58188814b4ddc0994099800a01640f1803b0131016600281e304d2003c00984a3007600440b480a900b203ecc63960880b300140f18117054e004c01d8269002205a400780a9014e154c05280ff228e027c37780ad04520162056c00505c1029600294ed03c6029408a91e0814b001437382a72f2e00ec14081e30aa612443b386f104520e443a18367168a02840df4013800a078c1348011001e029c0098015014a11b4056803b047e005400980db0152029c06b80f50dce4dbc05840d7815203ea058cbdf118d029600280150026078c1348011014e0294056c5dd024502960028013007609a40b480a701ae02b411f84811c71026615981168097073c1814011800a00ec01781e302a21b5400782690152045c159839100221a24058804b02c604a409784ff013203fc8a88135014a02844868f8281331d0c3a2852f03c6054401785550152029c37886e706ce42cc39084948097454400281e304d2003c0588745002202a404c804b002a03fc02c9146809700140f18151007600bc9628269022e02a4053804a816300142f3401183c6075a007c00503c609a409281d7000a003c092803b005e078c0a8801104d2029c05881630d121b5406880ed026a02844868e88826b0014344826b1f060e4a04cc1e302a200ec01786d50d12055c1c7841920f5003e0f1812502a200ec01786d523524b143448391060a0264007907a824b00143058124826739941c58d691e6a074c7994125800a00440f18269014e048e01d8169015a0e441828e3681f7677407d409994d229b4a888a5e80971bcc025811305e20f32025c6e705661b5402583170e3e0fc404c831106e6048c05089652a22252a091c8d72a22230204cc12312b9012e0bc81ad07e100ae002813c803b00ec0dd81f303ca0264092801d005608f46d1907d2106012c7e8402b9c4a38b47158d531bde16b41f6802b009e1e6200ec03b026608f47128e2b1aa637bc027801d1bb607341d68e228267368c08e84c91db1026601d854f000a0c047fc8fed1f5e) (q (ReplayFast.packedGroup 6 0x114a044c001011103b600095c681d70004b2f40e98002253a072c00115a503860008954804b000401240d380020aca068c00102c5032600088a8818f00045ce40c58002243a061c001182102fe0008b948177000460440b98002306205bc001182502c600089ea815300044e4408f800227c203ec001170501ce00089d480c7000448b405f800229da02ac00116b501160008c22807b0004610403580022f02018c001177d00ae0008bba803f21340fe803a8027007c0098045011a06a2009c013003e14ac298852300c5004e21f864b0cb61ac4106801306de0794000865501d5004e1068012803f00c40158035003e325c8924035806200ac01a805e805700c401a802b006216f421a8055006a00f4889861300e605dc30981e50b2a1ac403e86cd08d501f66df9148807b00c42de843500aa00d401783c9009a00cc0f98595000213247b5803c80e71b1c2bc8114807b05b47a28d6f07de3cfa018c031007a00d4219801f192e018e1ca8036807b00d401885c5007a1654031808f01d202ec03e4063800200d47a9800f0ca900c601a803080ab000401a836f00aa10d401280dc80bf017c63f8ce1046e02e202fc42d00c5015602a836f006a017c1b48c9700c700c421e9125096e034c054405f806a004a02ac36f006a004c01a854f1ea500d621f802f006a171412480870b2a011e00084c91ed608e201ac43f008a049421f804521ae014200fc49b004e444a00ec001006a1b9c04f801d005e05b4058801e803b083c15380dd0dce005430886e3003a1b948f59113027d00d602a86e7008e027c1a48035306a017a01ac6e7069200d202ac001008e141410786e50dc61b9c00a85f7007606147b596df1d6606d402a40358dca1b9c3f090ff0dce00d404f405f80e6017caa3878c80bf56fcadb810a808f1b9c00a820f0c2204c4153806280430004794805b00423ba416d85f10726117c02f8e9d008e03f202fc00100b6008477482db0be2117c1c980c516b2011e8ce80b68043000402d802101b60b74118839308be047c08e950f1ade3d240f881f500bd0086000805b002a3a7407e87ad08a2011c8ce802101a23c7c16785f10726117c05bcca316b502c679482db05ba3ba4b6f8e9c814f00049868a608147063437e407980f2013204dc37b08ea19c4258815d2e865eb425d85172829025e962804c812b050c2a098ca812342cc026408380022972040c6f3002a03b203ac001026d01c61a7819a80bb0deca59405980020e32029c0e52fd901366c8804c809f000477d404d80022eca025c37d051e33da024c00101f10106000816c807f0eac011403b80020662016c00102d1008e016801500461c4400c8559013e0c6438486790cea47aca1286110d5a03241ff803b01fa1e3405b807e807703243f7803b0f1a55f406e403b80021ddc02e8f6a805b005403a8023898a527c0008505003205ac9d9401f8002052a00ec48300c6118200bc6790cea0e7a005c001174e2e5c3d98ba4801300043334007822a153c01e40038aea093c09d40018002000c01d80510076169c00380018076002c000802f002e031c0044017800602c2005c0010006093c006843b088200ec04d99a927324d8433685b12ec1002600180130075001e01d80310007005c00f8001003a002c0018023007616fc0cf8009000e18cc334855509fa152c859913b099a0514315401d8016000c18f8040801700ec001800b000200ec001836f0bb6007c011801d005a15f407d401d800200ec001836f0bb6007c01180c3055e008c01d85c32d6a067c003801c805b00ec00182af003f00bc000401d85ce03ea00bc03b00061442005c5c30c35000e00080170076155404d81950b920244046854b005e000c18684c10051000e01d80170006092404340038002026c0ca800b002e1554155802d008600ec27785c9011a152c0018080802f000400f8017075a002c155803b233a07cc0f880f3005a15542a583950136064c01b819502fe66a414083733146124c00e400b8136065400f83ad03ca0aac0f9800b02ee4ca49ba80ad090a029a00bc00b0002005c01d80338a9e0452005c00b0001005e01d80fb06d2005c2ad8555072a012c2b380330202188c02481e9025a02546a7403381f61b24029851b007d00a629c875b02fd007e01d80010aaa026c0388195032600b40f981f10556079405f801f000200a405991c90a9656c4242841b09e62eaa014c01f007600dc000800b038200ec014879d009a01ec08c933b0066028c6d9404d8002025c0b0809b00761bcc56184c91cf60004005804f16de020c070804c805305dc332868920ae1fb41b1401f80e200b4000800b0aaa05dc01d801f09de18342a5808100060e84014843b061a016405340298002026c37990b3001600ec3c486891d12070401486911d0d000e000854b001607042aa803b02fe000c3a58d950f3a4cec744404f8076028c019401d83ca06ec01d801d040a0894097812b024e37bc70b8dc7009e04741814005800a0f72096c0050259018e0028062829700141cc4029800a00a209fc00503ed04f60028228827700149644135800a30b2099c0050c7104be0028300816f001405b4129800a159203fc00500fd04960028274824700141e7411f800a0d1a08bc0050c1504560028dfa8217001416b40ff800a0de207dc00504cd) (ReplayFast.packedGroup 6 0x40068021005a04e4262949e804301d400385410042013427385611082205c0508bdf0056438425e988c800f001c006800b002e044c0168b2c800f005c0058029004201342738007001a049c06d808928b100c601691fc8053001c04486fb001a008402684e728b2036c00580f3002d008600d80010016005c08985030e3a4c4c006802d1985001e00d80170002002c00398390041001e000800b0e3a4d14097801702be01d45ef90cd025a002c38e80072605005e00b800d0011005e651810a801b0034cf78000801b00bc05080d100e600ac87b8096800300040068016804b18540264015819a1b9c00a401b814200d2006c02f001a070400590b3009a487c1d180750bc20532006c02f025e006403a921f0121002e006802f0016005e227802d2765003600d812e8017006c097800d009a02840178017001602ec05f8137296e508c274801f804a0042005c00b0142050c02c801f023e031ca1180110006009e1c38074803f1c2c01d87f3034e0e0403a870b07ae122c3079933005a57447794017805e0034026801700161c2c01d8187084614b4234868500ea108428180a102861fcc062811f311a040c989871707c253e200bc02f0016028405d80bf01d200fc440977500e90036006801b014200bc015400d801a002c00d80a1002e007c27684e700ea038401f8be6803f0024050926d00f9005e050803d0dc2031a006c00d0012050c2a093b6801b006c3b480168017006c005800d0032005e01781c0801b002c00d80a1001a004400b89df015202c4064838124fe624c04783ff09b9005e008801b0142328c5f380e1023e49fcbf98881007a027c3e381252472039400b820900990036001812e80170284005800d003e02a4651811e803f01d4050810d110262343e380b1247200a2006c00b0a9a001403a801b0142050c0068b8d015215a409481050e6e575c075929f018d0036005800500ea006c44083810f8e48fc963803b001a15a42f787430246013c051400d80ea0284006805e801701d400d800b171a01844ef400b805e0344050801f0152328c005401f8286004403a80a10e0e04341c088810fe662343e287c7007602c407d87b9102e48fc2788efd215a2e0498b8307013e0194153818d0bc2069400f401b80361a3c0188bdf004e046401980d100ea22043e38817258a042402640338062006c08c8027006e013403a868f17be138c2a287072ec600ec44087c50f8e432c40b803300225d4c252872701b6072a019c0a1000a045c2a68032806f00c403a85e900361a3c5ef84e302321c1c44087c7102e1c9a018c01b004e0464050801900b20e040a18031009a0a4c23f803711020d7c2339501105a1f2405c809d0292051c41184e10a961c042538b99018500c608c80270032016401883810d1e0284440835f0f92152c24788230f4e4b4422b80c3240e42dc01d95d9034e034a018c119004e006400d80a100620e040509531006e1f34416889929a6603c05c4031a9ae023a00dc01b009e009a00dc027003613cc9b095b1086e02cc6da807b028e12b4718401b80620134013847f0526152408c80a10966006c01c8005022e1b941c080752a3200d201cc04d0ab61a3c00880ab06b6006403a945f0bd22c8a01bc7c7110100ce3479721016603f43448e88806342cc0134029814213c49659473016e1bcc02a40278232373c00440218a0a0f7a009c48f0099001e33580a100c61bc436f83b1014e11d404a4005802600142a98041000d00160028020801b2e344ef8327065e0112002c24f000a00e400985530062196c0068661087610fc2188c97004e06a40468028804f146c265802719e6022c232804d00660a5c10c8093017900ce298852f19fe34041f4810e800b00140098553026500160028249000f004c00340058026045401995a1008615b40bb8013032a021c21d843f0c9e02b40028593009a00dc208404181ae1d1410a8086800b03c400240378b720edc0cf40338026021a012c00300e9008601980138092009401081f10026092432d802f008d004e012802103e2001400980410132010402486bd006d010602485530aea010435e80d680830da464e865b009100860248553014a15d42a780d68027004c017804880270084026847308fe11f42a98be70cb6004c85880ba806305dc0bd800c804311b402480250cb6004c30997db088e104420f862c803b14fc038401194d60284018400f89fa11fc6a040038aa6003c001865b0dce0054371813d026201fc0208020801f000c00e86e70486094c00840038cb61b9c00180370aea003a001c5d30006014202dc5030099001606780e700b6001403b804880b7033c01281ed00b60122073c0cf0026012205dc0bb01422a22067c28501cd0306248804c80ef124409a804c80b7033c35a80c100f6016ccf8827d00ed00162088005009904ee08284eb067a57ba088c3d70099037e27d804c81a706ec0698fb4802f183c38885012d62005c37581110b221222042c1510b7649cc0e2936480bf277c02f80df010a1bcc1184137951a0284061400180024c3206fc00101bd024e00080928037000400d412f80021b52096c0010d0104ae0008654824f00048d3412580020bca08fc00106d9046600081b6821700044d3410180021eba07ec001121903ee00086b281f3000461e40f38002))) (q (q (ReplayFast.packedGroup 5 0x53b2002d9292ffa007a001c003002100060028017006a00cc151801900160284009964107aa206400680010e2a00448e8889525a2003a000c0132c8200cc01a82a30002005c016812d011200ac19983a7007e20140139338805b005c00c80132c8200cc01a800b01420f5400880010dda00fc8e884e50a86224444a90cb238a1e9c252874f07960f0c31e88ed014d004e0198017002612141fb80a6805700640058017025a00440448878800b00d400c800b00ea00ccaf88016800300cc00c800b002e00040e480748003005c033803b005600fc019801900160004337829301062dbc237800d000a00441ea854323a267b4448811d01ed00ae00b806900264d8200cc001003201d400380170236020c06887b300221534042919700560dcc06f8fc5025d005e0168009006600b4004801700261214053802d001200bc0058019243e01d2017c02d001200d4017812f002e1214cd780a6802f00b4004801709fe4812019c02f025d00b600b855b005a00f4005803300020e1c0418075002a00da01ec0010106156c00a800d007a057c01f9095107a43d429e87410e3a00cc0169743281a0504053834d135900f62ad8001010600540068033002200b49a787b300e900ce020803300ea156c01684e9007a010c06d887b007e03d40af801101121ecca2c8082808700f42ad802d00ca03cc01f909510921ea48cf805b08fa0004b8c8082808300cc03a8387001500ce01e80650ab61c54020803f0dda04b401691f701fe03bc03c847d1ca221243d48033220203b2019c033273e04ba020c03d0ab621ec06d8126807b156c01e800c807f0404531403d802a00d201cc00101060a240058b6f2ef24c1201bd34f001900d60008082802b002401e80090072005c050801514c613ac01b80810022541c424880b06e9005601c8017020e0c9c0048037006a00c417d80a1212a4d040208065015e038c153812d031a397c03a80f9002900e60048037000e0284021803f00ea13a401c8a632326425201cc037000e00fc01c4043807a0022020c4df057100f6050806a8073020403a9291002100d617d8009000e53cc1bb9735002e01d401b802d007e00d201bc0a100ad00d602c80b4802b20f442087f1102e201c9c3872c800b001400a40339226008a018c005025500ae002812880531034026402787920132010c60f0099006e280804c802f09bc039400d84f601f2005c7d30069001e0908062800300340048007004e001ca1180110ed2002c00b81130002003438a800303820354921804d107a5a3484a806e800f0284003801b01b621ecb09401b8016005c089800d0062006c00b800b0226) (ReplayFast.packedGroup 4 0xc43ef4013800200d40028017001213ac00980112a0e210440b92390682374a009c017006a0d04000800909d6001c00985611082205c47894850015004e00080090a7a004a00cc001001200ec00c801b007201d200dc0170002002401a803b0036006400584eb0dce0044a83884910160b8a00dc017006a00ec19e800500da0004004812d019600fc00d8075003a1b94008401d825a00d40008009002e0dec00e401b8002001400b806d001200d419e80cb007e006400580a10f62082c382853b0022497400f83f48033005c01a833d000a01b405080010012006409680cb007e006c03a87b10a7614fc9af83f50022007e130812e8037008c372812f00220a7c0294019802e00d419e800500da0004004815b0002002429f853d0022004e379803e800b004c002812f006a0a440008017001213ac082809b06f6029c91883a5027604441a08333007601d4096801b004a1bb40148385007d004e01a80010012005c236908f107a43d402e4005818200040048017000a029c00982730015004e00c801301b2004200cc01b00425092009c0170002002401a811b0f2201d2002c001006a00540068009000e005c08d8005037a1c7403a9345001f1e440084005822200d40008009002e002c1bd97a90cd6001444b921b212a5fb401f8011004e)) (q (ReplayFast.packedGroup 2 0x34040800b006a0ccc025400d800601d400b80350002002408d800e8007001c000801d0005001e00c8001006a00540068017001213ac003801300ea1b9c30880110dda14fca83803f107e432c00d82a7031a0d4c25481fb057e0b040d584090946037200dc017000200d4009807500121b9c008853f09d6) (ReplayFast.packedGroup 1 0x6a000c097800100120014b99883d21ea017400b4003800601d40008009000e04b400b9791007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40020 : (runProg 6 (evenMask 217) (s40020,get4 s40020 0) p40020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h29 h64 h72 h78 h79 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s40020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7633 u92 92),(R u1 Z3 1)⟩,⟨(R Z1040 u92 92),Z5047,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1873,Z5758,Z1873,Z1873⟩,⟨Z2664,(R Z6972 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z191,Z3874,(R (R Z7841 u64 64) u128 128),Z191⟩,⟨Z1201,(R Z5161 u78 78),Z1201,Z1201⟩,⟨(R u8 Z2069 8),(R Z6102 u7 7),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2830,(R Z7163 u7 7),Z2830,Z2830⟩⟩,⟨⟨(R Z511 u78 78),Z4432,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1363,Z5439,Z1363,Z1363⟩,⟨(R u107 Z2276 107),Z6470,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u122 Z2998 122),(R Z7325 u16 16),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z894,(R Z4912 u78 78),Z894,Z894⟩,⟨(R u23 (R u15 Z1589 15) 23),Z5652,(R u23 (R u15 Z1589 15) 23),(R u23 (R u15 Z1589 15) 23)⟩,⟨(R u49 Z2500 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3261 u128 128),Z7440,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R (R Z7666 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1101,(R Z5086 u78 78),Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5782,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2680,Z7012,Z2680,Z2680⟩⟩,⟨⟨(R u8 Z258 8),Z4070,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1220 8),(R Z5190 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6198,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z7192 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4529 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1416,Z5474,Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3047,(R (R Z7353 u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z933,Z4950,Z933,Z933⟩,⟨(R (R Z1648 u16 16) u64 64),Z5678,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,Z7465,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R (R Z7711 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1123,(R Z5122 u78 78),Z1123,Z1123⟩,⟨(R u102 Z1989 102),Z5848,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2756,(R Z7074 u7 7),Z2756,Z2756⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),(R Z4154 u78 78),(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1284,(R (R Z5366 u29 29) u93 93),Z1284,Z1284⟩,⟨(R u107 Z2226 107),(R Z6278 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2887 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4548 u29 29) u93 93),Z618,Z618⟩,⟨Z1432,Z5597,Z1432,Z1432⟩,⟨(R u45 Z2333 45),Z6678,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3134 109),(R Z7388 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z992,Z4988,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5716 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6908,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3458,(R Z7523 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7777,(R u65 Z130 65)⟩,⟨Z1142,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1142,Z1142⟩,⟨Z2032,Z5962,Z2032,Z2032⟩,⟨(R u102 Z2777 102),(R Z7114 u7 7),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z472,Z4306,Z472,Z472⟩,⟨Z1324,Z5408,Z1324,Z1324⟩,⟨(R u43 Z2244 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u122 Z2982 122),(R Z7296 u16 16),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z822,Z4582,Z822,Z822⟩,⟨Z1556,Z5615,Z1556,Z1556⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6758,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R u122 Z3202 122),Z7415,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z1008,(R (R Z5009 u29 29) u93 93),Z1008,Z1008⟩,⟨(R u107 Z1830 107),(R (R Z5740 u29 29) u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z6935,Z2628,Z2628⟩,⟨Z3521,Z7579,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R Z7642 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1078,Z5053,Z1078,Z1078⟩,⟨Z1880,Z5769,Z1880,Z1880⟩,⟨Z2668,Z6978,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1206 23),(R Z5173 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2080,(R Z6122 u7 7),Z2080,Z2080⟩,⟨(R Z2837 u87 87),(R (R (R Z7171 u7 7) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z4469 u29 29) u93 93),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1397,Z5449,Z1397,Z1397⟩,⟨(R u45 Z2299 45),Z6478,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),(R Z7332 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z907,(R Z4917 u78 78),Z907,Z907⟩,⟨Z1605,(R (R Z5657 u29 29) u93 93),Z1605,Z1605⟩,⟨(R u113 Z2507 113),Z6831,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,(R Z7445 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R (R Z7684 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1105,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1105,Z1105⟩,⟨(R u102 Z1972 102),Z5786,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2708 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4082,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1242,(R (R Z5341 u29 29) u93 93),Z1242,Z1242⟩,⟨(R Z2178 u58 58),(R (R Z6230 u64 64) u128 128),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z2865 u64 64),Z7215,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z592,(R (R Z4534 u29 29) u93 93),Z592,Z592⟩,⟨Z1420,Z5489,Z1420,Z1420⟩,⟨(R u109 Z2320 109),Z6582,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z960,(R (R Z4955 u29 29) u93 93),Z960,Z960⟩,⟨Z1653,Z5701,Z1653,Z1653⟩,⟨(R u49 Z2525 49),(R Z6887 u7 7),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,(R (R Z7482 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7738 u92 92),(R u65 Z70 65)⟩,⟨Z1127,(R Z5126 u78 78),Z1127,Z1127⟩,⟨(R u102 Z1993 102),Z5860,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2762,(R Z7087 u7 7),Z2762,Z2762⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4170 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1305 u93 93),(R (R Z5370 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2230 107),Z6296,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2892 u128 128),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z691,(R (R Z4552 u29 29) u93 93),Z691,Z691⟩,⟨Z1438,(R (R Z5602 u29 29) u93 93),Z1438,Z1438⟩,⟨(R u109 Z2356 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z996,Z4992,Z996,Z996⟩,⟨(R u102 Z1768 102),(R (R Z5721 u29 29) u93 93),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2576 49),(R Z6917 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3464,Z7531,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3831,(R (R Z7790 u64 64) u128 128),(R u8 Z159 8)⟩,⟨Z1146,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1146,Z1146⟩,⟨Z2047,(R Z5992 u92 92),Z2047,Z2047⟩,⟨Z2782,(R (R Z7128 u7 7) u92 92),Z2782,Z2782⟩⟩,⟨⟨Z480,Z4322,Z480,Z480⟩,⟨(R u122 Z1340 122),Z5412,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u43 Z2248 43),(R Z6364 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u122 Z2986 122),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),Z4604,(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5623,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2479,(R Z6771 u16 16),Z2479,Z2479⟩,⟨Z3211,(R Z7424 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1019,Z5015,Z1019,Z1019⟩,⟨Z1849,(R (R Z5744 u29 29) u93 93),Z1849,Z1849⟩,⟨Z2645,Z6940,Z2645,Z2645⟩,⟨Z3557,(R Z7589 u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7648 u92 92),(R u65 Z25 65)⟩,⟨(R Z1093 u93 93),(R Z5075 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1886,Z5773,Z1886,Z1886⟩,⟨Z2672,(R (R Z6991 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1210 23),(R Z5180 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u102 Z2087 102),(R Z6150 u7 7),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2841,(R Z7176 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),Z4476,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1407 u92 92),(R (R Z5455 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2307 45),Z6498,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3031 107),(R Z7338 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z922,Z4940,Z922,Z922⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R Z5661 u29 29) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2511 113),Z6849,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,(R Z7450 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R Z7693 u92 92),(R u1 Z42 1)⟩,⟨Z1109,(R Z5098 u78 78),Z1109,Z1109⟩,⟨(R u102 Z1979 102),Z5800,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2718 113),(R (R (R Z7052 u7 7) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4140 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5350,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2212 43),(R Z6246 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,(R Z7228 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z606,(R (R Z4540 u29 29) u93 93),Z606,Z606⟩,⟨Z1424,Z5502,Z1424,Z1424⟩,⟨(R u109 Z2324 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u122 Z3080 122),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R Z983 u87 87),Z4965,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1672 u92 92),Z5707,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2532 49),(R Z6897 u7 7),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,(R Z7502 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨Z1132,(R Z5131 u78 78),Z1132,Z1132⟩,⟨Z2008,Z5866,Z2008,Z2008⟩,⟨Z2769,(R (R Z7097 u7 7) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),(R Z4178 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z5376,Z1309,Z1309⟩,⟨(R u107 Z2236 107),(R Z6310 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2930 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4566,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1533,(R (R Z5606 u29 29) u93 93),Z1533,Z1533⟩,⟨(R u109 Z2361 109),Z6719,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7401 u92 92),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z1000,Z5000,Z1000,Z1000⟩,⟨Z1781,(R (R Z5732 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,(R (R Z7563 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3860,Z7798,Z175⟩,⟨(R u23 Z1152 23),(R Z5150 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2055,(R (R Z6026 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u23 Z2797 23),(R Z7139 u7 7),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z499,Z4350,Z499,Z499⟩,⟨Z1350,Z5416,Z1350,Z1350⟩,⟨(R u43 Z2252 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u122 Z2990 122),(R Z7311 u16 16),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4716,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1571 u78 78),Z5637,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2485 u128 128),Z6779,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3236 u47 47) u64 64),Z7429,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z1027,Z5020,Z1027,Z1027⟩,⟨Z1858,(R (R Z5748 u29 29) u93 93),Z1858,Z1858⟩,⟨Z2650,Z6959,Z2650,Z2650⟩,⟨Z3572,Z7601,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,Z7656,(R u65 Z29 65)⟩,⟨Z1097,(R Z5079 u78 78),Z1097,Z1097⟩,⟨Z1890,Z5778,Z1890,Z1890⟩,⟨Z2676,Z7001,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,(R Z5186 u78 78),Z1216,Z1216⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6170 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z7180 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4516 u29 29) u93 93),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1411 u92 92),(R (R Z5460 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2311 45),(R Z6550 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),(R (R Z7343 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z927,Z4945,Z927,Z927⟩,⟨Z1630,Z5669,Z1630,Z1630⟩,⟨(R u113 Z2515 113),Z6856,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z7457,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7700,(R u65 Z62 65)⟩,⟨Z1113,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1113,Z1113⟩,⟨(R u102 Z1984 102),Z5814,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2726 113),(R (R Z7062 u7 7) u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z365 8),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1276 u29 29),Z5361,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2222 43),(R Z6258 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,(R (R Z7237 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4544 u29 29) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1428,Z5588,Z1428,Z1428⟩,⟨(R u109 Z2328 109),Z6658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z988 u87 87),Z4982,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5712 u29 29) u93 93),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z6902,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,(R (R Z7511 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,Z7772,(R u65 Z125 65)⟩,⟨Z1137,(R Z5136 u78 78),Z1137,Z1137⟩,⟨(R (R Z2021 u7 7) u47 47),Z5870,(R (R Z2021 u7 7) u47 47),(R (R Z2021 u7 7) u47 47)⟩,⟨Z2773,(R (R Z7108 u7 7) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨Z1315,Z5399,Z1315,Z1315⟩,⟨(R u107 Z2240 107),Z6332,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u122 Z2975 122),(R (R Z7289 u64 64) u128 128),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z4574,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1537,Z5611,Z1537,Z1537⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6739 u7 7),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3184 u58 58) u64 64),(R (R Z7410 u64 64) u128 128),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z1004,(R (R Z5005 u29 29) u93 93),Z1004,Z1004⟩,⟨(R u107 Z1818 107),(R (R Z5736 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z6928 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,Z7570,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z187,Z3864,(R (R Z7814 u64 64) u128 128),Z187⟩,⟨(R u23 Z1161 23),(R Z5154 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u8 Z2059 8),Z6066,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2818,(R (R (R Z7144 u7 7) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z506 u78 78),Z4422,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1354 u92 92),Z5434,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6454 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u122 Z2994 122),(R Z7320 u16 16),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,Z5648,Z1579,Z1579⟩,⟨(R u49 Z2492 49),Z6794,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3252,Z7435,Z3252,Z3252⟩⟩,⟨⟨(R Z1036 u92 92),Z5028,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1863,(R (R Z5752 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2660,Z6963,Z2660,Z2660⟩,⟨Z3581,(R (R Z7617 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7634,(R u1 Z18 1)⟩,⟨(R Z1041 u92 92),Z5049,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1875,Z5759,Z1875,Z1875⟩,⟨Z2665,Z6973,Z2665,Z2665⟩⟩,⟨⟨(R Z192 u72 72),Z3875,(R (R Z7845 u64 64) u128 128),(R Z192 u72 72)⟩,⟨(R u23 Z1203 23),(R Z5162 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u102 Z2076 102),(R (R Z6106 u7 7) u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2834,(R (R (R Z7166 u7 7) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1365,Z5440,Z1365,Z1365⟩,⟨(R u107 Z2277 107),Z6472,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R Z7327 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z904,(R Z4914 u78 78),Z904,Z904⟩,⟨(R u23 Z1590 23),(R (R Z5653 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2502 49),Z6820,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3262 u128 128),Z7441,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z7672 u64 64) u128 128),Z35⟩,⟨Z1102,(R Z5087 u78 78),Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z5783,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R (R Z7015 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z261 8),Z4076,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1221 8),(R Z5191 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2155,Z6214,Z2155,Z2155⟩,⟨Z2859,Z7196,Z2859,Z2859⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4530 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1417,Z5476,Z1417,Z1417⟩,⟨(R u109 Z2317 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R (R Z7354 u16 16) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z934,Z4951,Z934,Z934⟩,⟨(R (R Z1649 u16 16) u64 64),Z5691,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3393,(R (R Z7467 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R (R Z7729 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1124,(R Z5123 u78 78),Z1124,Z1124⟩,⟨(R u102 Z1990 102),Z5850,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R Z2757 u38 38),(R Z7078 u7 7),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),(R Z4156 u78 78),(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨(R Z1301 u93 93),(R (R Z5367 u29 29) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2227 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2888 u128 128),(R Z7248 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 (R u15 Z622 15) 45),(R (R Z4549 u29 29) u93 93),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1433,(R (R Z5598 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u45 Z2335 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3137 109),(R Z7389 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z993,Z4989,Z993,Z993⟩,⟨Z1731,(R (R Z5718 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6909,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3460,(R Z7526 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R (R Z7781 u64 64) u128 128),Z139⟩,⟨Z1143,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1143,Z1143⟩,⟨Z2043,Z5972,Z2043,Z2043⟩,⟨Z2778,(R (R (R Z7117 u7 7) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z475,Z4308,Z475,Z475⟩,⟨(R Z1333 u58 58),Z5409,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u43 Z2245 43),Z6354,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u122 Z2983 122),(R (R Z7297 u16 16) u92 92),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u79 79),Z4584,(R (R (R Z824 u72 72) u78 78) u79 79),(R (R (R Z824 u72 72) u78 78) u79 79)⟩,⟨Z1558,Z5616,Z1558,Z1558⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6759,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R u122 Z3203 122),Z7419,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z1009,(R (R Z5010 u29 29) u93 93),Z1009,Z1009⟩,⟨Z1833,(R (R Z5741 u29 29) u93 93),Z1833,Z1833⟩,⟨Z2633,(R Z6936 u92 92),Z2633,Z2633⟩,⟨Z3522,Z7583,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7643 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5054,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1882,Z5770,Z1882,Z1882⟩,⟨Z2669,(R (R Z6981 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5176 u78 78),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2081,(R (R Z6130 u7 7) u92 92),Z2081,Z2081⟩,⟨(R Z2838 u87 87),(R Z7173 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R (R Z4470 u29 29) u93 93),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1398,Z5451,Z1398,Z1398⟩,⟨(R u45 Z2300 45),Z6482,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3016 43),(R (R Z7333 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z908,(R Z4918 u78 78),Z908,Z908⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z5658 u29 29) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2508 113),(R Z6839 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,(R Z7447 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R (R Z7686 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1106,(R Z5093 u78 78),Z1106,Z1106⟩,⟨(R u102 Z1973 102),Z5787,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2712 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4084,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1245,Z5345,Z1245,Z1245⟩,⟨(R u122 Z2200 122),(R Z6234 u16 16),(R u122 Z2200 122),(R u122 Z2200 122)⟩,⟨(R Z2866 u64 64),Z7223,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z593,(R (R Z4536 u29 29) u93 93),Z593,Z593⟩,⟨Z1421,Z5491,Z1421,Z1421⟩,⟨(R u109 Z2321 109),Z6586,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7362 u16 16),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z970,Z4959,Z970,Z970⟩,⟨Z1654,Z5703,Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R Z6889 u7 7),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3412,(R (R Z7485 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R (R (R Z7740 u64 64) u92 92) u128 128),(R u65 Z71 65)⟩,⟨Z1128,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1128,Z1128⟩,⟨(R u102 Z1994 102),Z5863,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2763 102),(R Z7091 u7 7),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4172 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1306 u93 93),(R (R Z5371 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2232 107),Z6300,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z7257,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R Z692 u16 16),Z4554,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1519,(R (R Z5603 u29 29) u93 93),Z1519,Z1519⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3153 u93 93),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z997,Z4993,Z997,Z997⟩,⟨(R u102 Z1769 102),(R (R Z5722 u29 29) u93 93),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2579 49),(R Z6918 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,Z7534,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3854,(R (R Z7793 u64 64) u128 128),(R u8 Z160 8)⟩,⟨Z1147,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1147,Z1147⟩,⟨Z2048,Z5994,Z2048,Z2048⟩,⟨Z2787,(R (R Z7129 u7 7) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z483,(R (R Z4326 u29 29) u93 93),Z483,Z483⟩,⟨Z1341,Z5413,Z1341,Z1341⟩,⟨(R u43 Z2249 43),Z6366,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u122 Z2987 122),(R Z7307 u16 16),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z4676,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5624,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),(R Z6773 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7425,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z1021,Z5016,Z1021,Z1021⟩,⟨Z1850,(R (R Z5745 u29 29) u93 93),Z1850,Z1850⟩,⟨Z2646,Z6942,Z2646,Z2646⟩,⟨Z3559,(R Z7593 u92 92),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5076 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1887,Z5774,Z1887,Z1887⟩,⟨Z2673,(R Z6993 u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z231 65),Z3883,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5183 u78 78),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u102 Z2089 102),(R Z6158 u7 7),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2843,(R Z7177 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),Z4506,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1408 u92 92),(R (R Z5457 u29 29) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2308 45),Z6518,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R Z7339 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z923,(R (R Z4941 u29 29) u93 93),Z923,Z923⟩,⟨(R (R Z1623 u79 79) u87 87),(R (R Z5662 u29 29) u93 93),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7694 u92 92),(R u1 Z43 1)⟩,⟨Z1110,(R Z5099 u78 78),Z1110,Z1110⟩,⟨(R u102 Z1980 102),Z5810,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u113 Z2719 113),(R (R Z7056 u7 7) u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4142 u78 78),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5352 u29 29) u93 93),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2213 43),(R Z6248 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,Z7229,Z2872,Z2872⟩⟩,⟨⟨Z609,(R (R Z4541 u29 29) u93 93),Z609,Z609⟩,⟨Z1425,Z5505,Z1425,Z1425⟩,⟨(R u109 Z2325 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u122 Z3092 122),(R Z7370 u16 16),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z984 u87 87),Z4979,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5708 u29 29) u93 93),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),(R Z6898 u7 7),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3437,Z7503,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z116 65)⟩,⟨Z1133,(R Z5132 u78 78),Z1133,Z1133⟩,⟨(R Z2017 u47 47),Z5867,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u102 Z2770 102),(R Z7098 u7 7),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4182 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1310,Z5377,Z1310,Z1310⟩,⟨(R u107 Z2237 107),(R Z6312 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,Z4568,Z696,Z696⟩,⟨Z1534,(R (R Z5607 u29 29) u93 93),Z1534,Z1534⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3181 u58 58) u64 64),Z7402,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z1001,Z5001,Z1001,Z1001⟩,⟨Z1784,(R (R Z5733 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R Z6923 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,Z7567,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z176,Z3861,(R (R Z7802 u64 64) u128 128),Z176⟩,⟨(R u23 Z1155 23),(R Z5151 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u8 Z2056 8),(R Z6038 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u23 Z2807 23),(R Z7140 u7 7),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z500,Z4352,Z500,Z500⟩,⟨(R u122 Z1351 122),Z5417,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u107 Z2269 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u122 Z2991 122),(R Z7312 u16 16),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4732,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,Z5643,Z1572,Z1572⟩,⟨(R Z2486 u128 128),Z6781,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3237 u47 47),Z7430,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1028,Z5022,Z1028,Z1028⟩,⟨Z1859,(R (R Z5749 u29 29) u93 93),Z1859,Z1859⟩,⟨Z2651,Z6960,Z2651,Z2651⟩,⟨Z3575,(R (R Z7604 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,Z7657,(R u65 Z30 65)⟩,⟨Z1098,(R Z5083 u78 78),Z1098,Z1098⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5779,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2677,Z7003,Z2677,Z2677⟩⟩,⟨⟨Z244,(R Z4050 u78 78),Z244,Z244⟩,⟨(R u8 Z1217 8),(R Z5187 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6174,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z7184 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z565,(R (R Z4518 u29 29) u93 93),Z565,Z565⟩,⟨Z1412,(R (R Z5461 u29 29) u93 93),Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6552 u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u107 Z3042 107),(R Z7344 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z930,Z4947,Z930,Z930⟩,⟨Z1636,Z5670,Z1636,Z1636⟩,⟨(R u113 Z2516 113),Z6858,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,Z7458,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7702,(R u65 Z63 65)⟩,⟨Z1114,(R Z5117 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1985 102),Z5816,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2731,(R (R Z7063 u7 7) u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z366 8),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1278,Z5362,Z1278,Z1278⟩,⟨(R u43 Z2223 43),(R Z6264 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,(R Z7238 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4545 u29 29) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1429,Z5593,Z1429,Z1429⟩,⟨Z2329,Z6662,Z2329,Z2329⟩,⟨(R u45 Z3111 45),(R Z7379 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z989,Z4984,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5713 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6903,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3454,(R Z7512 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z7773,(R u65 Z126 65)⟩,⟨Z1138,(R Z5137 u78 78),Z1138,Z1138⟩,⟨(R (R Z2022 u7 7) u47 47),Z5871,(R (R Z2022 u7 7) u47 47),(R (R Z2022 u7 7) u47 47)⟩,⟨(R u102 Z2774 102),(R Z7109 u7 7),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z459,(R (R Z4270 u29 29) u93 93),Z459,Z459⟩,⟨Z1318,Z5401,Z1318,Z1318⟩,⟨(R u107 Z2241 107),Z6334,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u122 Z2976 122),(R (R Z7291 u64 64) u128 128),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),Z4576,(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47)⟩,⟨Z1538,Z5612,Z1538,Z1538⟩,⟨Z2435,(R (R (R Z6747 u7 7) u64 64) u128 128),Z2435,Z2435⟩,⟨(R u122 Z3189 122),Z7411,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z1005,(R (R Z5006 u29 29) u93 93),Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R (R Z5737 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,Z7574,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3866,(R (R Z7816 u64 64) u128 128),(R Z188 u72 72)⟩,⟨(R u23 Z1163 23),(R Z5156 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2066,Z6086,Z2066,Z2066⟩,⟨Z2819,(R (R (R Z7151 u7 7) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z507 u78 78),Z4424,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,Z5436,Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z6456 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u122 Z2995 122),(R Z7321 u16 16),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 (R u15 Z1580 15) 23),Z5649,(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,⟨(R u49 Z2495 49),Z6798,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3255,Z7436,Z3255,Z3255⟩⟩,⟨⟨(R Z1037 u92 92),Z5038,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1864,Z5754,Z1864,Z1864⟩,⟨Z2661,Z6967,Z2661,Z2661⟩,⟨Z3585,(R (R Z7622 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7635,(R u65 Z19 65)⟩,⟨Z1042,Z5051,Z1042,Z1042⟩,⟨Z1876,Z5760,Z1876,Z1876⟩,⟨Z2666,Z6974,Z2666,Z2666⟩⟩,⟨⟨(R Z193 u72 72),Z3876,(R (R Z7847 u64 64) u128 128),(R Z193 u72 72)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R Z5163 u78 78),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u102 Z2077 102),(R (R Z6108 u7 7) u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2835 u87 87),(R Z7167 u7 7),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4454,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1371,Z5442,Z1371,Z1371⟩,⟨(R u107 Z2278 107),Z6474,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3005 43),(R Z7328 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z905,(R Z4915 u78 78),Z905,Z905⟩,⟨(R u15 Z1591 15),(R (R Z5654 u29 29) u93 93),(R u15 Z1591 15),(R u15 Z1591 15)⟩,⟨(R u49 Z2505 49),Z6824,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R (R Z7443 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R Z7677 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1103,(R Z5089 u78 78),Z1103,Z1103⟩,⟨(R u109 Z1936 109),Z5784,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4078 u29 29) u93 93),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1238,(R Z5192 u78 78),Z1238,Z1238⟩,⟨(R Z2176 u58 58),Z6218,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z2861 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4531 u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1418,Z5477,Z1418,Z1418⟩,⟨(R u109 Z2318 109),Z6574,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3061,(R (R Z7355 u16 16) u92 92),Z3061,Z3061⟩⟩,⟨⟨Z936,Z4953,Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),Z5699,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6885 u7 7) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3394,(R (R Z7473 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7733 u92 92),(R u65 Z68 65)⟩,⟨Z1125,(R Z5124 u78 78),Z1125,Z1125⟩,⟨(R u102 Z1991 102),Z5851,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R Z2759 u38 38),(R (R (R Z7081 u7 7) u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),(R Z4166 u78 78),(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨(R Z1302 u93 93),(R (R Z5368 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2228 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2890 u128 128),(R Z7249 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R Z4550 u29 29) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1434,(R (R Z5599 u29 29) u93 93),Z1434,Z1434⟩,⟨(R u45 Z2336 45),Z6690,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z994,Z4990,Z994,Z994⟩,⟨(R Z1754 u38 38),(R (R Z5719 u29 29) u93 93),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2558 113),Z6913,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,(R Z7527 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7782,Z141⟩,⟨Z1144,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1144,Z1144⟩,⟨Z2044,Z5984,Z2044,Z2044⟩,⟨(R u102 Z2779 102),(R Z7119 u7 7),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z477,Z4318,Z477,Z477⟩,⟨Z1338,Z5410,Z1338,Z1338⟩,⟨(R u43 Z2246 43),Z6356,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u122 Z2984 122),(R Z7298 u16 16),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u79 79),Z4586,(R (R (R Z825 u72 72) u78 78) u79 79),(R (R (R Z825 u72 72) u78 78) u79 79)⟩,⟨Z1560,Z5620,Z1560,Z1560⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6766 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3204,(R (R Z7422 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z1016,(R (R Z5011 u29 29) u93 93),Z1016,Z1016⟩,⟨Z1837,(R (R Z5742 u29 29) u93 93),Z1837,Z1837⟩,⟨Z2639,Z6937,Z2639,Z2639⟩,⟨Z3540,Z7584,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7644 u92 92),(R u65 Z23 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5055,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1884,Z5771,Z1884,Z1884⟩,⟨Z2670,Z6983,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1208 23),(R Z5177 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2083,(R (R Z6132 u7 7) u92 92),Z2083,Z2083⟩,⟨(R Z2839 u87 87),(R Z7174 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R Z4472 u29 29) u93 93),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1403,Z5453,Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),(R Z7334 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z920,(R Z4919 u78 78),Z920,Z920⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5659 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),(R Z6840 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R Z7448 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7688 u92 92),(R u1 Z40 1)⟩,⟨Z1107,(R Z5095 u78 78),Z1107,Z1107⟩,⟨(R u102 Z1975 102),Z5788,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2713 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4128 u78 78),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5347,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u122 Z2201 122),(R Z6236 u16 16),(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨Z2867,(R (R Z7226 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z596,(R (R Z4537 u29 29) u93 93),Z596,Z596⟩,⟨Z1422,Z5496,Z1422,Z1422⟩,⟨(R u109 Z2322 109),Z6590,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3077 u64 64),(R Z7366 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z971,Z4962,Z971,Z971⟩,⟨Z1659,Z5705,Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z6892 u7 7),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,(R Z7491 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7744 u92 92),Z88⟩,⟨Z1129,(R Z5128 u78 78),Z1129,Z1129⟩,⟨(R u102 Z1995 102),Z5864,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2764,(R Z7092 u7 7),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R Z4174 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5372 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u107 Z2233 107),Z6302,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u122 (R u113 Z2924 113) 122),Z7258,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R Z693 u16 16),Z4556,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1531,(R (R Z5604 u29 29) u93 93),Z1531,Z1531⟩,⟨(R u109 Z2358 109),(R Z6713 u7 7),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7399,Z3158,Z3158⟩⟩,⟨⟨Z998,Z4997,Z998,Z998⟩,⟨(R u102 Z1774 102),(R (R Z5723 u29 29) u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2602 113),(R Z6919 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,(R (R Z7538 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z161,Z3858,(R (R Z7795 u64 64) u128 128),Z161⟩,⟨(R u23 Z1149 23),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2049,Z6010,Z2049,Z2049⟩,⟨Z2795,(R (R (R (R Z7136 u7 7) u64 64) u92 92) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z488,(R (R Z4328 u29 29) u93 93),Z488,Z488⟩,⟨(R u122 Z1342 122),Z5414,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u43 Z2250 43),Z6380,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u122 Z2988 122),(R Z7308 u16 16),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4700,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5634,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2483,(R Z6775 u16 16),Z2483,Z2483⟩,⟨(R (R Z3234 u47 47) u64 64),Z7426,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z1022,Z5018,Z1022,Z1022⟩,⟨Z1853,(R (R Z5746 u29 29) u93 93),Z1853,Z1853⟩,⟨Z2647,(R (R Z6945 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3560,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7652,(R u65 Z27 65)⟩,⟨Z1095,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1095,Z1095⟩,⟨Z1888,Z5775,Z1888,Z1888⟩,⟨Z2674,(R Z6997 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1213 8),(R Z5184 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2092,(R (R (R Z6166 u7 7) u64 64) u128 128),Z2092,Z2092⟩,⟨Z2844,(R (R Z7178 u16 16) u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),(R (R Z5458 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2309 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),(R Z7340 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z924,Z4942,Z924,Z924⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5665,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2513 113),Z6851,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,Z7453,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u1 Z44 1)⟩,⟨Z1111,(R Z5101 u78 78),Z1111,Z1111⟩,⟨(R u102 Z1981 102),Z5812,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2720 113),(R (R (R Z7058 u7 7) u16 16) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4144 u78 78),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R Z1253 u72 72),Z5353,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2214 43),(R Z6250 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,Z7230,Z2873,Z2873⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4542 u29 29) u93 93),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1426,Z5507,Z1426,Z1426⟩,⟨(R u109 Z2326 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7371 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4980 u29 29) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5710 u29 29) u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3439,Z7504,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨Z1134,(R Z5133 u78 78),Z1134,Z1134⟩,⟨(R (R Z2018 u7 7) u47 47),Z5868,(R (R Z2018 u7 7) u47 47),(R (R Z2018 u7 7) u47 47)⟩,⟨Z2771,(R Z7102 u7 7),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z446 65),(R Z4184 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1312,Z5378,Z1312,Z1312⟩,⟨(R u107 Z2238 107),Z6314,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z697 u16 16),Z4570,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1535,Z5608,Z1535,Z1535⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6732 u7 7) u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3182 u64 64),Z7403,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1002,(R (R Z5002 u29 29) u93 93),Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R (R Z5734 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R Z6925 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,(R Z7568 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z177,Z3862,Z7803,Z177⟩,⟨(R u23 Z1157 23),(R Z5152 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2057,(R Z6040 u16 16),Z2057,Z2057⟩,⟨Z2815,(R Z7141 u7 7),Z2815,Z2815⟩⟩,⟨⟨Z501,Z4354,Z501,Z501⟩,⟨(R u122 Z1352 122),Z5431,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u107 Z2270 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u122 Z2992 122),(R Z7316 u16 16),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1577 23),Z5645,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2490 49),Z6788,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3248,(R (R Z7433 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z1031,Z5024,Z1031,Z1031⟩,⟨Z1861,(R (R Z5750 u29 29) u93 93),Z1861,Z1861⟩,⟨Z2652,(R Z6961 u92 92),Z2652,Z2652⟩,⟨Z3578,Z7608,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R (R Z7659 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1099,(R Z5084 u78 78),Z1099,Z1099⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5780,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2678,Z7005,Z2678,Z2678⟩⟩,⟨⟨Z247,(R Z4052 u78 78),Z247,Z247⟩,⟨(R u8 Z1218 8),(R Z5188 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6178,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z579,(R (R Z4520 u29 29) u93 93),Z579,Z579⟩,⟨Z1414,(R (R Z5462 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R Z6554 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3044 107),(R Z7349 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z931,Z4948,Z931,Z931⟩,⟨(R Z1646 u16 16),Z5671,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2517 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R (R Z7460 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R (R Z7704 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1115,(R Z5118 u78 78),Z1115,Z1115⟩,⟨(R u102 Z1986 102),Z5846,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2734,(R (R (R (R Z7067 u7 7) u16 16) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z369 8),(R Z4150 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1279 u29 29),(R (R Z5363 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2224 43),(R Z6266 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2882,Z7240,Z2882,Z2882⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4546 u29 29) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1430,Z5595,Z1430,Z1430⟩,⟨(R u45 Z2330 45),Z6664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),(R Z7383 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z990,Z4986,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5714 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6904,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3455,Z7517,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R Z7775 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1139,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1139,Z1139⟩,⟨Z2025,Z5872,Z2025,Z2025⟩,⟨Z2775,(R Z7110 u7 7),Z2775,Z2775⟩⟩,⟨⟨Z466,(R (R Z4272 u29 29) u93 93),Z466,Z466⟩,⟨Z1319,Z5402,Z1319,Z1319⟩,⟨Z2242,Z6338,Z2242,Z2242⟩,⟨(R u122 Z2978 122),(R Z7294 u16 16),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),Z4578,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47)⟩,⟨Z1539,Z5613,Z1539,Z1539⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6748 u16 16),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R u122 Z3191 122),Z7412,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z1006,(R (R Z5007 u29 29) u93 93),Z1006,Z1006⟩,⟨(R u107 Z1827 107),(R (R Z5738 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6933,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3503,(R (R Z7577 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3868,(R (R Z7829 u64 64) u128 128),(R Z189 u72 72)⟩,⟨(R u23 Z1166 23),(R Z5158 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u8 Z2067 8),(R (R Z6098 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2821,(R Z7160 u7 7),Z2821,Z2821⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4426 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1361,Z5437,Z1361,Z1361⟩,⟨(R u107 Z2274 107),Z6458,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u122 Z2996 122),(R (R Z7322 u16 16) u92 92),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1581 23),Z5650,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2496 49),Z6801,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3258 u128 128),Z7438,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1038,Z5040,Z1038,Z1038⟩,⟨Z1867,Z5756,Z1867,Z1867⟩,⟨Z2662,(R (R Z6970 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3598,(R (R Z7626 u64 64) u128 128),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7639,(R u65 Z20 65)⟩,⟨(R Z1067 u29 29),Z5052,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1879,Z5768,Z1879,Z1879⟩,⟨Z2667,Z6976,Z2667,Z2667⟩⟩,⟨⟨Z194,Z3877,(R (R Z7850 u64 64) u128 128),Z194⟩,⟨(R u23 Z1205 23),(R Z5164 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u102 Z2078 102),(R Z6110 u7 7),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2836 u87 87),(R (R (R Z7169 u7 7) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4462,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,(R (R Z5443 u29 29) u93 93),Z1385,Z1385⟩,⟨Z2294,Z6476,Z2294,Z2294⟩,⟨(R u43 Z3009 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z906,(R Z4916 u78 78),Z906,Z906⟩,⟨(R u23 (R u15 Z1592 15) 23),(R (R Z5656 u29 29) u93 93),(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R u113 Z2506 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7444 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R (R Z7681 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1104,(R Z5090 u78 78),Z1104,Z1104⟩,⟨(R u102 Z1970 102),Z5785,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2688 49),Z7023,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4080 u29 29) u93 93),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1240,(R (R Z5316 u29 29) u93 93),Z1240,Z1240⟩,⟨Z2177,Z6222,Z2177,Z2177⟩,⟨(R Z2864 u64 64),Z7207,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4532 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1419,Z5478,Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z6578,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7358 u16 16) u92 92),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u23 Z941 23),Z4954,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5700,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6886 u7 7),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,(R (R Z7478 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7736 u92 92),(R u65 Z69 65)⟩,⟨Z1126,(R Z5125 u78 78),Z1126,Z1126⟩,⟨(R u102 Z1992 102),Z5852,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R Z2760 u38 38),(R Z7086 u7 7),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),(R Z4168 u78 78),(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1304,(R (R Z5369 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u107 Z2229 107),Z6294,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2891 u128 128),(R Z7251 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z688,(R (R Z4551 u29 29) u93 93),Z688,Z688⟩,⟨Z1436,(R (R Z5601 u29 29) u93 93),Z1436,Z1436⟩,⟨(R u45 Z2339 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3143 109),(R Z7392 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z995,(R (R Z4991 u29 29) u93 93),Z995,Z995⟩,⟨(R Z1756 u38 38),(R (R Z5720 u29 29) u93 93),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2575,(R (R Z6916 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3463,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3830,(R (R Z7786 u64 64) u128 128),(R u8 Z158 8)⟩,⟨Z1145,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1145,Z1145⟩,⟨Z2046,(R Z5990 u92 92),Z2046,Z2046⟩,⟨(R u102 Z2780 102),(R Z7120 u7 7),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z478,Z4320,Z478,Z478⟩,⟨Z1339,Z5411,Z1339,Z1339⟩,⟨(R u43 Z2247 43),(R Z6362 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u122 Z2985 122),(R Z7303 u16 16),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z4588,(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1563,Z5621,Z1563,Z1563⟩,⟨Z2476,(R (R Z6769 u16 16) u92 92),Z2476,Z2476⟩,⟨(R Z3208 u128 128),Z7423,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1018,Z5014,Z1018,Z1018⟩,⟨Z1847,(R (R Z5743 u29 29) u93 93),Z1847,Z1847⟩,⟨Z2643,Z6938,Z2643,Z2643⟩,⟨Z3553,(R (R Z7587 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7647 u92 92),(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),Z5056,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1885,Z5772,Z1885,Z1885⟩,⟨Z2671,Z6988,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5179 u78 78),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u102 Z2086 102),(R Z6134 u7 7),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2840,(R Z7175 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),Z4474,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1404,(R (R Z5454 u29 29) u93 93),Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R Z7337 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z921,(R Z4920 u78 78),Z921,Z921⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R Z5660 u29 29) u93 93),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,(R Z7449 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R Z7691 u92 92),(R u1 Z41 1)⟩,⟨Z1108,(R Z5096 u78 78),Z1108,Z1108⟩,⟨(R u102 Z1976 102),Z5799,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2714 113),(R Z7040 u7 7),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4138 u78 78),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5348,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2203,(R Z6244 u16 16),Z2203,Z2203⟩,⟨Z2869,Z7227,Z2869,Z2869⟩⟩,⟨⟨Z602,(R (R Z4538 u29 29) u93 93),Z602,Z602⟩,⟨Z1423,Z5500,Z1423,Z1423⟩,⟨(R u109 Z2323 109),(R (R Z6598 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7367 u16 16),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z982,Z4963,Z982,Z982⟩,⟨Z1665,Z5706,Z1665,Z1665⟩,⟨(R u49 Z2529 49),(R Z6895 u7 7),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,(R (R Z7500 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u1 Z91 1)⟩,⟨Z1131,(R Z5129 u78 78),Z1131,Z1131⟩,⟨Z1996,Z5865,Z1996,Z1996⟩,⟨(R u102 Z2768 102),(R (R (R Z7094 u7 7) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1308,Z5373,Z1308,Z1308⟩,⟨(R u107 Z2234 107),Z6304,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u122 (R u113 Z2928 113) 122),Z7260,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R Z694 u16 16),Z4562,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1532,(R (R Z5605 u29 29) u93 93),Z1532,Z1532⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6715 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3179 u58 58) u64 64),Z7400,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z999,Z4999,Z999,Z999⟩,⟨(R u102 Z1775 102),(R (R Z5724 u29 29) u93 93),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2603 113),(R Z6920 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R (R Z7545 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z165,Z3859,Z7797,Z165⟩,⟨(R u23 Z1150 23),(R Z5148 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2054,Z6014,Z2054,Z2054⟩,⟨(R u23 Z2796 23),(R Z7137 u7 7),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z489,Z4334,Z489,Z489⟩,⟨(R u122 Z1343 122),Z5415,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u43 Z2251 43),Z6386,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u122 Z2989 122),(R (R Z7310 u16 16) u92 92),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5636,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7428,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z1025,Z5019,Z1025,Z1025⟩,⟨Z1856,(R (R Z5747 u29 29) u93 93),Z1856,Z1856⟩,⟨Z2648,(R (R Z6958 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3570,Z7597,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z7655,(R u65 Z28 65)⟩,⟨Z1096,(R Z5078 u78 78),Z1096,Z1096⟩,⟨Z1889,Z5777,Z1889,Z1889⟩,⟨Z2675,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u8 Z1215 8),(R Z5185 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2100 u72 72),(R (R (R Z6168 u7 7) u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2846,(R Z7179 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4514 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1410 u92 92),(R (R Z5459 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2310 45),(R Z6534 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z926,Z4943,Z926,Z926⟩,⟨Z1625,Z5667,Z1625,Z1625⟩,⟨(R u113 Z2514 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z7456,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7697,(R u1 Z45 1)⟩,⟨Z1112,(R Z5115 u78 78),Z1112,Z1112⟩,⟨(R u102 Z1982 102),Z5813,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2725 113),(R (R Z7060 u7 7) u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R Z4145 u29 29) u78 78) u93 93),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1275 u29 29),Z5360,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2216 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2876,Z7234,Z2876,Z2876⟩⟩,⟨⟨Z613,(R (R Z4543 u29 29) u93 93),Z613,Z613⟩,⟨Z1427,(R (R Z5587 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u109 Z2327 109),Z6638,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R Z7373 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z986,Z4981,Z986,Z986⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5711 u29 29) u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6901 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,Z7507,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,Z7771,(R u65 Z118 65)⟩,⟨Z1135,(R Z5135 u78 78),Z1135,Z1135⟩,⟨(R (R Z2020 u7 7) u47 47),Z5869,(R (R Z2020 u7 7) u47 47),(R (R Z2020 u7 7) u47 47)⟩,⟨(R u102 Z2772 102),(R (R (R Z7106 u7 7) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4186 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1313,Z5379,Z1313,Z1313⟩,⟨(R u107 Z2239 107),Z6330,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u122 Z2973 122),(R (R Z7282 u64 64) u128 128),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z4572,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1536,Z5610,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6736 u7 7),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3183 u58 58),Z7406,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z1003,(R (R Z5003 u29 29) u93 93),Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R (R Z5735 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z6927 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,Z7569,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z181,Z3863,(R (R Z7811 u64 64) u128 128),Z181⟩,⟨(R u23 Z1159 23),(R Z5153 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2058 8),Z6054,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2816,(R Z7142 u7 7),Z2816,Z2816⟩⟩,⟨⟨Z505,Z4358,Z505,Z505⟩,⟨(R u122 Z1353 122),(R (R Z5432 u29 29) u93 93),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u107 Z2271 107),Z6450,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u122 Z2993 122),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u15 Z1578 15),Z5646,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u49 Z2491 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3250,(R Z7434 u92 92),Z3250,Z3250⟩⟩,⟨⟨Z1034,Z5025,Z1034,Z1034⟩,⟨Z1862,(R (R Z5751 u29 29) u93 93),Z1862,Z1862⟩,⟨Z2659,Z6962,Z2659,Z2659⟩,⟨Z3579,(R (R Z7611 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,Z7663,(R u65 Z32 65)⟩,⟨Z1100,(R Z5085 u78 78),Z1100,Z1100⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5781,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2679,(R (R Z7008 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u8 Z249 8),Z4062,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1219,(R Z5189 u78 78),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7190,Z2853,Z2853⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4528 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1415,(R (R Z5463 u29 29) u93 93),Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R Z6558 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z932,Z4949,Z932,Z932⟩,⟨(R Z1647 u64 64),Z5675,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3378,Z7464,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7707,(R u65 Z65 65)⟩,⟨Z1122,(R Z5120 u78 78),Z1122,Z1122⟩,⟨(R u102 Z1988 102),Z5847,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2749,(R Z7073 u7 7),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z372 8),(R Z4152 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1283,(R (R Z5364 u29 29) u93 93),Z1283,Z1283⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6274 u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2885,Z7242,Z2885,Z2885⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4547 u29 29) u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1431,Z5596,Z1431,Z1431⟩,⟨(R u45 Z2332 45),Z6674,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3119 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z991,Z4987,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5715 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z6905,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3456,(R Z7522 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z7776,(R u65 Z128 65)⟩,⟨Z1140,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1140,Z1140⟩,⟨Z2028,(R Z5958 u7 7),Z2028,Z2028⟩,⟨(R u102 Z2776 102),(R Z7112 u7 7),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z471,Z4276,Z471,Z471⟩,⟨Z1321,Z5404,Z1321,Z1321⟩,⟨(R u43 Z2243 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u122 Z2979 122),(R Z7295 u16 16),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R (R u15 (R Z750 u7 7) 15) u47 47),Z4580,(R (R u15 (R Z750 u7 7) 15) u47 47),(R (R u15 (R Z750 u7 7) 15) u47 47)⟩,⟨(R Z1541 u29 29),Z5614,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6754 u92 92),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3193,Z7414,Z3193,Z3193⟩⟩,⟨⟨Z1007,(R (R Z5008 u29 29) u93 93),Z1007,Z1007⟩,⟨(R u107 Z1828 107),(R (R Z5739 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z6934,Z2626,Z2626⟩,⟨Z3517,(R Z7578 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3873,(R (R Z7836 u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u23 (R Z1173 u7 7) 23),(R Z5160 u78 78),(R u23 (R Z1173 u7 7) 23),(R u23 (R Z1173 u7 7) 23)⟩,⟨(R u8 Z2068 8),(R (R Z6100 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2827,(R (R (R Z7162 u7 7) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4428 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1362,Z5438,Z1362,Z1362⟩,⟨(R u107 Z2275 107),Z6466,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u122 Z2997 122),(R Z7323 u16 16),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z883,(R Z4911 u78 78),Z883,Z883⟩,⟨(R u15 Z1582 15),Z5651,(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R u49 Z2499 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3260 u128 128),Z7439,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z1039 u92 92),Z5041,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1869,Z5757,Z1869,Z1869⟩,⟨Z2663,Z6971,Z2663,Z2663⟩,⟨Z3613,(R (R Z7629 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40020 ok40020)
