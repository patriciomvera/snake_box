import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 9003074055346641010738) (lf 57349)) (node (lf 972865490711134344) (lf 102258474024988) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001394393259) (lf 122608298541094) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321741) (lf 8560226076996030562318) (lf 6510321741) (lf 6510321741))) (node (node (lf 40134926016521) (lf 3473761) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026919682631049378) (lf 116559775957036) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 129757338894444) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 882796797167697958) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 100066497314844) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 1004410478170505224) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 7674593206973476683784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 7231889378995314442276) (lf 16040960233) (lf 16040960233))) (node (node (lf 12013707411) (lf 1597536) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 950367283447365652) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 846770197829599244) (lf 729159) (lf 729159)) (node (lf 8255266875) (lf 8781713119864653971494) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1204363) (lf 3424567) (lf 114361961513040) (lf 1204363)) (node (lf 1279072873654468628) (lf 786460) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12685099180) (lf 950373881993625642) (lf 12685099180) (lf 12685099180)) (node (lf 1827023) (lf 6493992585651732906004) (lf 1827023) (lf 1827023))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 112162400469046) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 1062972120760156228) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 801737501433020464) (lf 1908841) (lf 1908841))) (node (node (lf 927828394321764486) (lf 10940039198) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130303739076749) (lf 1004399483322499084) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 936852085713534984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1908913) (lf 801730897383931940) (lf 1908913) (lf 1908913))) (node (node (lf 83418980840616371656237060) (lf 86871082516496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573477) (lf 14161281080) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 882808890453426188) (lf 1728711) (lf 1728711)) (node (lf 3260675) (lf 1044938479052324906) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 9003083092232709718120) (lf 4630814725)) (node (lf 8191210140627843104918) (lf 10603986974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 116010422566962) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 7231925398996240449556) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 31339370061833) (lf 113263388508236) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 9002641686692668473352) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 114359947362360) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750792) (lf 11544059948) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449436175) (lf 1004392886386851854) (lf 7449436175) (lf 7449436175)) (node (lf 14027448521) (lf 8781289767206029213708) (lf 14027448521) (lf 14027448521)) (node (lf 7852564565) (lf 936852087592583204) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910023) (lf 113259361976336) (lf 1677910023) (lf 1677910023)) (node (lf 11437512781245968695318) (lf 134154579869812) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14564368585) (lf 1071944681774759950) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 1044931877552980016) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 918844280247222312) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 127558314950712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 792723705108496420) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017453136398098442) (lf 13087408144) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944578863022218) (lf 950340894362599432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 882793497022201864) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 1044949473497514064) (lf 15906726093) (lf 15906726093))) (node (node (lf 114910844559501) (lf 13087752250) (lf 114910844559501) (lf 114910844559501)) (node (lf 92484965266054652776169490) (lf 1044957718626762766) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728659) (lf 1062937482385784844) (lf 1728659) (lf 1728659)) (node (lf 2023667) (lf 7674638259462424887334) (lf 2023667) (lf 2023667))) (node (node (lf 31337759285257) (lf 98966247473176) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 1044951123033391140) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810643) (lf 8781415869095107444750) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 103366038847538) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3408175) (lf 134153036005432) (lf 155655)) (node (lf 1946378259) (lf 116553870016540) (lf 1946378259) (lf 1946378259)) (node (lf 138001528610987) (lf 1062965521677123622) (lf 138001528610987) (lf 138001528610987)) (node (lf 761941) (lf 738678309751390228) (lf 761941) (lf 761941))) (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 7600977387255553949740) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 116011631624260) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927751) (lf 1098969579281874982) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301854223) (lf 1335324) (lf 5301854223) (lf 5301854223)) (node (lf 130303739125925) (lf 1062965519663857672) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 792708304966385672) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958121) (lf 8781415881189735350308) (lf 1958121) (lf 1958121))) (node (node (lf 1220629) (lf 1597566) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1062972117538930708) (lf 29140480991253) (lf 29140480991253)) (node (lf 974931) (lf 792710503989641228) (lf 974931) (lf 974931)) (node (lf 1711434936395595868) (lf 8707655929791062081578) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1597587) (lf 3359035) (lf 936856487249707076) (lf 1597587)) (node (lf 1302559) (lf 8456503324) (lf 1302559) (lf 1302559)) (node (lf 105015844192414) (lf 1071979318270083114) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401457348696) (lf 9002749779680795328532) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 900803498022609028) (lf 3482023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339370061863) (lf 12214845494) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 1071984268823871592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 936845490254381104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854093) (lf 954870333990141982) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707655931444491223180) (lf 116011228561420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523155985) (lf 936853185225162760) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 8560090981101837107236) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 918813493921382416) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 14966816928) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023647) (lf 8781695091172493295628) (lf 2023647) (lf 2023647)) (node (lf 3326211) (lf 8560226092389193351210) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 88521357598865) (lf 12080021544) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747322053) (lf 950367285460631602) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 882786895388934164) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 116562057658446) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 7674485120582419595272) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 12752224416) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015053) (lf 13087703092) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450033) (lf 1004396184921784334) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 846758103201513484) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662549) (lf 1098981674178215972) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691175943) (lf 10200776728) (lf 3691175943) (lf 3691175943)) (node (lf 100617327796375) (lf 950352990869733412) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 846766899428884494) (lf 14564270233) (lf 14564270233)) (node (lf 3178773) (lf 936852088397889584) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3473749) (lf 10134610055) (lf 10134610055)) (node (lf 29140078370853) (lf 954875276826345512) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528711) (lf 134155384815672) (lf 4899528711) (lf 4899528711)) (node (lf 7852564517) (lf 104464611803172) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 878288798956634136) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416811) (lf 1004393985495842824) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301381) (lf 1098966279136378888) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1099005863165591656) (lf 15906676909) (lf 15906676909))) (node (node (lf 114910844690577) (lf 13423108168) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816619602099) (lf 1071979316391034894) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762089264516544363790356) (lf 6493992581253686394892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 8560090982201348735014) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988180) (lf 109961363914776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414197357163462682) (lf 1071979317867429924) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1827019) (lf 7674638246268285353998) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 1098976173398360114) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 1098986069003108408) (lf 1138821)) (node (lf 10671579283) (lf 12080021532) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 1004399485335765034) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761885) (lf 801728704534691860) (lf 761885) (lf 761885))) (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540137479) (lf 109963242962996) (lf 56628540137479) (lf 56628540137479)) (node (lf 128106595147973) (lf 127558315655272) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 103365502828586) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 116559171977244) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915728511141) (lf 1004380791624548364) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929432590) (lf 8560081958509419560968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958065) (lf 846773497975144484) (lf 1958065) (lf 1958065))) (node (node (lf 29139004497941) (lf 927853686511222860) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 122606553661476) (lf 64325255864357) (lf 64325255864357)) (node (lf 581655) (lf 8781442889593360089100) (lf 581655) (lf 581655)) (node (lf 1720444884832141406) (lf 9002812842170206535722) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1044949475376562256) (lf 1409359877)) (node (lf 1288081172555022350) (lf 94568603549726) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819284126) (lf 122607358115888) (lf 12819284126) (lf 12819284126)) (node (lf 876645) (lf 846770198366470164) (lf 876645) (lf 876645))) (node (node (lf 5033271307) (lf 3342709) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999399) (lf 116560715481146) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 1099009165123027054) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 1098975076840013872) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 112163272884264) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288686631) (lf 1044957718492545036) (lf 3288686631) (lf 3288686631)) (node (lf 53331750395977) (lf 8781587002582412951560) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 103365099323428) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 94567664025616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319574676) (lf 116012436684880) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023575) (lf 738678309348737038) (lf 2023575) (lf 2023575)) (node (lf 3211529) (lf 846774598292095024) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 10805821584) (lf 954863182198259752) (lf 10805821584) (lf 10805821584)) (node (lf 117111478853765) (lf 1071972721737187378) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 936852086518841364) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559941) (lf 3473791) (lf 15944059559941) (lf 15944059559941)) (node (lf 7181131819) (lf 14228111444) (lf 7181131819) (lf 7181131819)) (node (lf 44535388872717) (lf 7674512142180183867400) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 129754989854828) (lf 16846250155) (lf 16846250155))) (node (node (lf 97317584773263) (lf 12214362166) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941055115281) (lf 122605076414478) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728595) (lf 765699906978791436) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 8781587017975575740452) (lf 16443416757) (lf 16443416757))) (node (node (lf 12282175639) (lf 810731499300388888) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161190) (lf 950357388916310052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761883) (lf 8560027918612425900046) (lf 761883) (lf 761883)) (node (lf 3375385) (lf 1098981674983522352) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 113258154016808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 116011631607876) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 1062939682751217700) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 10200834072) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1004399483054063624) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 738665109437841416) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 747687701855387684) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850312) (lf 13691805772) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133603213615283) (lf 950349691261059092) (lf 133603213615283) (lf 133603213615283)) (node (lf 134705007206549) (lf 8707601870102859120652) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007257) (lf 1044926379994841126) (lf 2007257) (lf 2007257))) (node (node (lf 88520954929289) (lf 10201333784) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559987) (lf 1004399485067329574) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056403) (lf 1044913185855307790) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 8560172053591711318066) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1071984262045827128) (lf 1138823)) (node (lf 12550627467) (lf 13422362652) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 122608164356138) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 936836693356052500) (lf 794719) (lf 794719))) (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 126456052375714) (lf 12080382004) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107132035269) (lf 130856850538606) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1044928582776586282) (lf 16577847527) (lf 16577847527))) (node (node (lf 711647915559436422) (lf 89620801191966) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304812916909) (lf 1004392886252634124) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297862) (lf 936823494652919816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709681) (lf 8560081973902582349860) (lf 15906709681) (lf 15906709681))) (node (node (lf 46731190509573) (lf 774698303697944592) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996995749) (lf 122606956314666) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827033) (lf 103363488710668) (lf 1827033) (lf 1827033)) (node (lf 3162371) (lf 1098971775351849002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 1071984267280367720) (lf 2483134469)) (node (lf 88521357582479) (lf 109961766567966) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 936845485086998576) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 846773496901402644) (lf 942187) (lf 942187))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 57727649128485) (lf 113263120072776) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 6493884492663606050824) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1044932980823097394) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 13087014952) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449485351) (lf 1099000914021089292) (lf 7449485351) (lf 7449485351)) (node (lf 12396576851988690042896) (lf 6124958620587021942796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 1071946878650089508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 100065222246416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 129756533358700) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 103364831592462) (lf 5973385241) (lf 5973385241)) (node (lf 3178765) (lf 103365904629808) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 13825065000) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 14966816824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 9002947938064399990804) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932933) (lf 878288798419763216) (lf 42333143932933) (lf 42333143932933)) (node (lf 837764100167843978) (lf 14966816851) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947084) (lf 792721504474628104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 936856485370658884) (lf 7315742797) (lf 7315742797))) (node (node (lf 97316510998665) (lf 107214598553654) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 122608298344462) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 103364831576076) (lf 679955) (lf 679955)) (node (lf 7986896951) (lf 846770199574429734) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282224791) (lf 954846689523728408) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813353) (lf 116011094540324) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 846767998940528654) (lf 614427) (lf 614427)) (node (lf 3391773) (lf 8707908134668730171440) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 122609506680912) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 792724804620124198) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 900827138058944536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 116011094310920) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306960629901) (lf 6494001586253917896712) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 6494019616045590200356) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422773267) (lf 14228676692) (lf 3422773267) (lf 3422773267)) (node (lf 8929061901273753084066) (lf 950357387842568212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406036) (lf 8781397853597086302220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040507) (lf 1062952877293404198) (lf 1040507) (lf 1040507))) (node (node (lf 720660063086346376) (lf 10603446300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648939) (lf 116011094556710) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 936852086116188174) (lf 2056347) (lf 2056347)) (node (lf 3326245) (lf 8781587025672157134898) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 9003083062545895768114) (lf 90117)) (node (lf 972865490711117960) (lf 327708) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276715) (lf 950367284655325222) (lf 105015911276715) (lf 105015911276715)) (node (lf 794717) (lf 8707908115977032499214) (lf 794717) (lf 794717))) (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 11543511084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 130856045215854) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 936839992696242214) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080514063) (lf 107214597963804) (lf 2080514063) (lf 2080514063)) (node (lf 130304007577771) (lf 950373879711924232) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 8560036922513145774088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 7674611236765148987428) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 1032227) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 950373880517230612) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 8560054939110678544396) (lf 974937) (lf 974937)) (node (lf 16846315707) (lf 6567833617236861780010) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3522871) (lf 127556101046376) (lf 1335435)) (node (lf 1279072873654468620) (lf 1032220) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916332548268) (lf 1044951123436044330) (lf 103916332548268) (lf 103916332548268)) (node (lf 1826975) (lf 6567779561946705330196) (lf 1826975) (lf 1826975))) (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31338833174565) (lf 113261912113206) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 1071972722945146948) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760200) (lf 96767761121328) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 927828394254614662) (lf 10603749406) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304812884109) (lf 122604942196748) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 1044938476770623496) (lf 1712209) (lf 1712209)) (node (lf 15638077617) (lf 846774597486788644) (lf 15638077617) (lf 15638077617))) (node (node (lf 99516071190675) (lf 837748699420753936) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 14966587448) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 936852085981970444) (lf 2023635) (lf 2023635)) (node (lf 3285391) (lf 1062952877561839658) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 10604232734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 122607492333618) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 8707664924895688933396) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 57728186064937) (lf 116561923440716) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772246155) (lf 720654014831771656) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 127554087092280) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605734408) (lf 13087637548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7449403407) (lf 950350790370050062) (lf 7449403407) (lf 7449403407)) (node (lf 114912858284177) (lf 720657313635139596) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852564533) (lf 1044938478649671716) (lf 7852564533) (lf 7852564533))) (node (node (lf 3691192343) (lf 116557896908816) (lf 3691192343) (lf 3691192343)) (node (lf 11437512781245968597014) (lf 134155385176180) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1777877) (lf 1098966279539032078) (lf 1777877) (lf 1777877)) (node (lf 3457297) (lf 1098975073886732336) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 927851479636181032) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 129756532932664) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 801730904363253796) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017453136196747268) (lf 918841536031588368) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 122606285029384) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 936836692550746120) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 1071971071261786192) (lf 15906726061) (lf 15906726061))) (node (node (lf 97317584773257) (lf 900827140340645946) (lf 97317584773257) (lf 97317584773257)) (node (lf 92487031319406406334308386) (lf 1062965520066510862) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1744981) (lf 1071944681640542220) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 8560081975002093977638) (lf 2023655) (lf 2023655))) (node (node (lf 48932092846101) (lf 7379508360984463310872) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 1044957720103157796) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 792711603501269006) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 882803388063350834) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 127556100358200) (lf 155659)) (node (lf 1946378251) (lf 6442778652) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 1071972720931880998) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 747685509006147604) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3691323431) (lf 7822338316140471222316) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527523827993837576) (lf 116012436930640) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 792727003643379754) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 548892) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460059277) (lf 1062972116733624328) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465414) (lf 846773496096096264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927441) (lf 9002776810074652622884) (lf 16040927441) (lf 16040927441))) (node (node (lf 15944596496403) (lf 918844288233209928) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412517) (lf 1071972719723921428) (lf 64324987412517) (lf 64324987412517)) (node (lf 679959) (lf 846773496364531724) (lf 679959) (lf 679959)) (node (lf 208915397509212) (lf 801734195918815274) (lf 208915397509212) (lf 208915397509212)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 1044942878306795588) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 10603528222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819316918) (lf 1098994318964588586) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401457348688) (lf 747678905762365460) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 1071986467847127148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059530792) (lf 1044931881311469616) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 44531361898509) (lf 107214597963816) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709976289488486540) (lf 122608298328076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 7674728314962298044424) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 8707664933691781955620) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108257235077) (lf 927820693310341136) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 14966833312) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826967) (lf 720657313769357326) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 8781695107665167712298) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (node (lf 88521290481808) (lf 837769590141796392) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840344261) (lf 950373882530496562) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 936830091722686484) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 3959791659) (lf 13825212494) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 8781289765007005958152) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 107764757299268) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059469) (lf 878304194132918326) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288703017) (lf 950356287928270862) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 9002677717688710758412) (lf 14027432081) (lf 14027432081)) (node (lf 16443662517) (lf 1044939578161299492) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893331) (lf 954846689523630104) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 1004396186398179364) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777817) (lf 855774098683625486) (lf 1777817) (lf 1777817)) (node (lf 3277077) (lf 1044938479454978096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 24741763391493) (lf 112156629106728) (lf 24741763391493) (lf 24741763391493)) (node (lf 6912794631) (lf 14161526972) (lf 6912794631) (lf 6912794631)) (node (lf 6778560549) (lf 882795697656070180) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 83567380332568) (lf 112711552835723) (lf 112711552835723)) (node (lf 24741897609229) (lf 950352988990685192) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1099008062188847212) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674566190327676371080) (lf 13423370312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100617462112403) (lf 1098994317085540366) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632852) (lf 6567779557548658819084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023669) (lf 103365233541158) (lf 2023669) (lf 2023669))) (node (node (lf 10330573028832560988168) (lf 112160387203096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1414197357163397146) (lf 1099000915631702052) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 2056415) (lf 8560081961807954444302) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 1062952878098710578) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1044949469739221048) (lf 1204357)) (node (lf 10671579275) (lf 12214255644) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029082) (lf 950357389318963242) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 87970862792724) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499207) (lf 3178857) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 112162266251316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 129756533604460) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 104465014456362) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124972175) (lf 116561319460892) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390243469) (lf 1004384090159480844) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 7674647250169005228040) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040730801) (lf 855780697229885476) (lf 16040730801) (lf 16040730801))) (node (node (lf 46731190542357) (lf 112163273293900) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 116009618112550) (lf 64325255864341) (lf 64325255864341)) (node (lf 974871) (lf 801717703244398604) (lf 974871) (lf 974871)) (node (lf 1720444884832075870) (lf 103365501976618) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1062963873886077008) (lf 2483101701)) (node (lf 88521357615255) (lf 98966650126366) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 116011094638640) (lf 565315) (lf 565315)) (node (lf 827459) (lf 9002776801278559600660) (lf 827459) (lf 827459))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 57727112241161) (lf 12483035194) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 5239505895649074839560) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 97867272749106) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 113260637044776) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288686607) (lf 1062965519932293132) (lf 3288686607) (lf 3288686607)) (node (lf 44535388905489) (lf 9002947931467330224136) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846348531) (lf 104464610951204) (lf 16846348531) (lf 16846348531))) (node (node (lf 954846693886673028) (lf 774698307187736592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098977826827436180) (lf 122609506451536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002143725928598) (lf 765699907113009166) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227913) (lf 7231925414389403238448) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 88521290481808) (lf 12482723880) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377247941) (lf 1098994319501459506) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1062952876085444628) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 1032288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162573) (lf 9002677715489687502856) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 130854501482606) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817679) (lf 13087719478) (lf 114909770817679) (lf 114909770817679)) (node (lf 1369121227708629008) (lf 116011094360078) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 696403) (lf 792721504743063564) (lf 696403) (lf 696403)) (node (lf 1103514964915290292) (lf 9002947946860493013028) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546515) (lf 10200875032) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161174) (lf 1004400584444756004) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778267) (lf 8707601871202370748430) (lf 778267) (lf 778267)) (node (lf 3408153) (lf 7674728336952530599984) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512007) (lf 122608701374532) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1071946882005975076) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 10939990040) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416805) (lf 950357387037261832) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 846766899026231304) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 846768000416923684) (lf 8523735147) (lf 8523735147))) (node (node (lf 7674638256168252833928) (lf 13825761358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816619585683) (lf 950350790772703252) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 8781388846397831544844) (lf 134704470204565) (lf 134704470204565)) (node (lf 1908953) (lf 882808892198256678) (lf 1908953) (lf 1908953))) (node (node (lf 88520954912905) (lf 10201579544) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559979) (lf 950357389050527782) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728667) (lf 1062927584633225230) (lf 1728667) (lf 1728667)) (node (lf 3227941) (lf 8781532982476628590642) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 1099005860212703288) (lf 1204359)) (node (lf 15944730714125) (lf 13690830876) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665325) (lf 116011228807210) (lf 103916399665325) (lf 103916399665325)) (node (lf 778319) (lf 1044923084413141012) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 126455045701766) (lf 12080627764) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 134154580115572) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1062942981286101034) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600770206283894702214) (lf 107212987236382) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577741) (lf 1004393985764278284) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 1044909887320424456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941713) (lf 8707655926492527198244) (lf 1941713) (lf 1941713))) (node (node (lf 46732801187861) (lf 9663905808) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 116010289201200) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777863) (lf 1044912086343680012) (lf 1777863) (lf 1777863)) (node (lf 3187075) (lf 104466222497834) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 1071986466303623276) (lf 4630618117)) (node (lf 105014166282391) (lf 112160789856286) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630403) (lf 1044951123838697520) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 9002803822876323872788) (lf 876611) (lf 876611))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 31338833158153) (lf 116561655005256) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 630578718380752904) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1098976176351641650) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035244958226898321416) (lf 10939777064) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449485327) (lf 950340894765252622) (lf 7449485327) (lf 7449485327)) (node (lf 114912858317001) (lf 6493893502061884063756) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 1098968476816965668) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 102264245534736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424767508531) (lf 129757338665068) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288969) (lf 104464343220238) (lf 6510288969) (lf 6510288969)) (node (lf 3244301) (lf 104465416257584) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 14227767336) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 14966833208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 9003074038853966594068) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 878301992559493136) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578930204834) (lf 1004379691844468744) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939107644646129676) (lf 801728703729385480) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1044942876427747396) (lf 7315742765) (lf 7315742765))) (node (node (lf 114908697043081) (lf 12482723875) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284441139) (lf 950367283044712462) (lf 32439284441139) (lf 32439284441139)) (node (lf 1745107) (lf 882793497290637324) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 792724797640802342) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159239) (lf 83571339755544) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 122608164306980) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007643) (lf 8707610878401625505806) (lf 1007643) (lf 1007643)) (node (lf 3440925) (lf 8781695110963702595632) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 127557510332520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 91270202982438) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401546) (lf 954870333587488792) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11068532859376786243596) (lf 122608164077576) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898132676) (lf 747672308692598792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943823) (lf 6567806592340562624548) (lf 16040943823) (lf 16040943823))) (node (node (lf 82814444134824463330082835) (lf 786467) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 116008409301012) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 6494019602851450667020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007723) (lf 8781532975879558823974) (lf 1007723) (lf 1007723))) (node (node (lf 7969714099905612644488) (lf 927828389891653660) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399648923) (lf 122608164323366) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956932425629850) (lf 1062952875682791438) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 9002947954557074407474) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 127555966140472) (lf 155653)) (node (lf 1269787) (lf 112155286634524) (lf 1269787) (lf 1269787)) (node (lf 138001528610995) (lf 1044951123167608870) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321693) (lf 8781695092272004923406) (lf 6510321693) (lf 6510321693))) (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 11543756844) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 130856850522222) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1044926383753330726) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 107214866432028) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059301) (lf 1044951121154342920) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 846770197561163784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960209) (lf 8560054952304818077732) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013756563) (lf 1335422) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 1044951121959649300) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 8707628891700623392780) (lf 729111) (lf 729111)) (node (lf 16846250171) (lf 792726996664057898) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3178809) (lf 129755124301932) (lf 1597579)) (node (lf 10478164980977407000588) (lf 954875276826345500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685050028) (lf 1062965521945559082) (lf 12685050028) (lf 12685050028)) (node (lf 12986944728738600517712) (lf 738671706507608084) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803497552822404) (lf 3342701) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 22542605918217) (lf 116560447045686) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 1062965524495695952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059760168) (lf 103365905481776) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1187857) (lf 13087522846) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 116011094343692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 1062952875280138248) (lf 44535523156041) (lf 44535523156041)) (node (lf 1712305) (lf 855781796741529636) (lf 1712305) (lf 1712305))) (node (node (lf 117108257235091) (lf 9664004112) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 12617777235) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728663) (lf 1044938477039058956) (lf 1728663) (lf 1728663)) (node (lf 3293443) (lf 1071960076816597034) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 11543085096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115941660810297348) (lf 116011094655026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9002812830075578630164) (lf 1990885) (lf 1990885))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 57727649128457) (lf 13690994764) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 6493893499862860808200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 129753110380600) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724190736521) (lf 12080930868) (lf 79724190736521) (lf 79724190736521)) (node (lf 1360113478563840014) (lf 1004393985898496014) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 14027448465) (lf 6567707499954620760076) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 1062952877159186468) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563207) (lf 9664462864) (lf 2080563207) (lf 2080563207)) (node (lf 105015642841255) (lf 950350791846445092) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 6125057700878335901710) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 104466222546992) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 109957605818408) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 130856044576824) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 90170691354660) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136398098436) (lf 107212048416784) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055131685) (lf 1004392885984198664) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1044923083607834632) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1062977066146562152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114909770817673) (lf 954870335869190202) (lf 114909770817673) (lf 114909770817673)) (node (lf 92487031301390908245950482) (lf 1062972117136277518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1098966279404814348) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023607) (lf 8707655927592038826022) (lf 2023607) (lf 2023607))) (node (node (lf 10330428896601853558792) (lf 100065759117336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1414162721943142426) (lf 1062965521542905892) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2056413) (lf 846773496498749454) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 1044932977064607794) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 1044942872669356088) (lf 77978150488493595035746308)) (node (lf 3959660571) (lf 8456044572) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 1098994318696153126) (lf 138001260109995) (lf 138001260109995)) (node (lf 761933) (lf 765699907515662356) (lf 761933) (lf 761933))) (node (node (lf 79791760605869320014209030) (lf 3228003) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3691307015) (lf 100067638165556) (lf 3691307015) (lf 3691307015)) (node (lf 99135754527527676485877768) (lf 122609506697296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798631) (lf 801734202898137130) (lf 7986798631) (lf 7986798631))) (node (node (lf 113809185431691) (lf 1597468) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304812884139) (lf 1071972718918615048) (lf 130304812884139) (lf 130304812884139)) (node (lf 100948774286038799349235726) (lf 7231916385199915925512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040927409) (lf 6567833613938326896676) (lf 16040927409) (lf 16040927409))) (node (node (lf 46730922074131) (lf 927851487487967304) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987412501) (lf 1098994317488193556) (lf 64324987412501) (lf 64324987412501)) (node (lf 778263) (lf 7674638245168773726220) (lf 778263) (lf 778263)) (node (lf 208915397443676) (lf 7231925411090868355114) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1062957276816310340) (lf 1089541)) (node (lf 1288081172555055126) (lf 918821190502776862) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 105015844192414) (lf 950357389721616432) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401457315920) (lf 6567806583544469602324) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128487) (lf 112162668904506) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 1099008065611399276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621353596925313064) (lf 1062946279820984368) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 26939175854089) (lf 1335336) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709974640019669132) (lf 1004410478438940684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523123217) (lf 8560226073697495678984) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 8781451909986754379812) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 79171279978512) (lf 117110136316053) (lf 117110136316053)) (node (lf 846776247694688404) (lf 116011631378500) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023623) (lf 666610813934665742) (lf 2023623) (lf 2023623)) (node (lf 3514795) (lf 9003056036550084984874) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 88521290481808) (lf 12214255656) (lf 88521290481808) (lf 88521290481808)) (node (lf 112713432342661) (lf 1044951123972915250) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1062930883168108564) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559947) (lf 3408255) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020251147) (lf 13825458254) (lf 3020251147) (lf 3020251147)) (node (lf 59928551710733) (lf 720657313366704136) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 114361827065936) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417992841) (lf 12214255651) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288702993) (lf 1004399483456716814) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 738678309214519308) (lf 14027399313) (lf 14027399313)) (node (lf 16443547861) (lf 8781532974780047196196) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 83569326391320) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322663) (lf 950356289404665892) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 7231862345302922264590) (lf 761931) (lf 761931)) (node (lf 3293461) (lf 1062952877964492848) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 88253503491431971867082756) (lf 112158642372648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 14966833340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 936838893184614436) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 878301993096364056) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964965) (lf 1004396184519131144) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 6494001601647080685604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638247921714299016) (lf 13690830883) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133602945179827) (lf 116009215361044) (lf 133602945179827) (lf 133602945179827)) (node (lf 134704738771093) (lf 738667308461096972) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023657) (lf 104464745168934) (lf 2023657) (lf 2023657))) (node (node (lf 10330573028832560971784) (lf 113259898847256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11585104749883086422042) (lf 950352991003951142) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826971) (lf 8707655914397899292686) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 1098981675117740082) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 1071971067906097208) (lf 1335429)) (node (lf 12550660251) (lf 100062001020956) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 116009885696042) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832795852) (lf 103364831641620) (lf 14832795852) (lf 14832795852))) (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875298439) (lf 113261777895476) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614601) (lf 129757338910828) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 882798996190953514) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 13087014940) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304007577765) (lf 116009215295500) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 9002812823478508863496) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941737) (lf 7231916400593078714404) (lf 1941737) (lf 1941737))) (node (node (lf 46732801155093) (lf 684626310882066448) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 122606687879206) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 8560090967907697573900) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1720444884563640414) (lf 882798990016839722) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1071971073140834384) (lf 4630585349)) (node (lf 88521357615247) (lf 100066161770526) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 122608164405296) (lf 581699) (lf 581699)) (node (lf 876647) (lf 6567833605142233874452) (lf 876647) (lf 876647))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 31339370061861) (lf 12483280954) (lf 31339370061861) (lf 31339370061861)) (node (lf 7181295691) (lf 5460866824533992112136) (lf 7181295691) (lf 7181295691)) (node (lf 1908965) (lf 103366039699506) (lf 1908965) (lf 1908965))) (node (node (lf 44531361882121) (lf 116561319460904) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449485355) (lf 1062972117002059788) (lf 7449485355) (lf 7449485355)) (node (lf 53331750395921) (lf 720654015100207116) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 936838887815708708) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813074) (lf 774698309201002512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098981675319459988) (lf 127557510103144) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288981) (lf 792721504877281294) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 8560090987698906873904) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 10805772432) (lf 13422362664) (lf 10805772432) (lf 10805772432)) (node (lf 117111747289221) (lf 1099000916571226162) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1098981673104474132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 102815948431499) (lf 14966587475) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551661581) (lf 738678308946083848) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 134153036365940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559503) (lf 900827140072210486) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686289) (lf 122608164126734) (lf 11879686289) (lf 11879686289)) (node (lf 680003) (lf 801728703997820940) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 8781695104366632828964) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 900803493189976088) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 116009483042852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 679963) (lf 8781388847497343172622) (lf 679963) (lf 679963)) (node (lf 3424537) (lf 8560172052492199690288) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 7527082324569524437036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503843527) (lf 114361826435152) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 1098968479770247204) (lf 16443613413) (lf 16443613413))) (node (node (lf 774698310208405636) (lf 10201096216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416781) (lf 116007603994632) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 7674584199774221926408) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 7674593222366639472676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 13826023502) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 950352989795991572) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 9002749775282748817420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135256306680024) (lf 936852087726800934) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119307280490633) (lf 7822338305145354944536) (lf 119307280490633) (lf 119307280490633)) (node (lf 105016045559963) (lf 116009617260582) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056395) (lf 104466222268430) (lf 2056395) (lf 2056395)) (node (lf 3260709) (lf 9002893911361545863218) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1099008059235991608) (lf 1335431)) (node (lf 1279038238836817932) (lf 13825064988) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916332548268) (lf 122608298573866) (lf 103916332548268) (lf 103916332548268)) (node (lf 1040479) (lf 1062937482922655764) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 102266795671606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 950373883738456132) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1071950180540858410) (lf 15503777959) (lf 15503777959))) (node (node (lf 927820697673220230) (lf 878304192522305566) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915460010125) (lf 950352989259120652) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 1098953083654176776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941681) (lf 8781442902787499622436) (lf 1941681) (lf 1941681))) (node (node (lf 83418980840614172431630340) (lf 711647908646338576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460787) (lf 122607358967856) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023641) (lf 1098955282677432332) (lf 2023641) (lf 2023641)) (node (lf 3227907) (lf 882808892466692138) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 1099008064067895404) (lf 2483200005)) (node (lf 105014166282383) (lf 113260301500446) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 1044957720908464176) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 801722101290909716) (lf 942147) (lf 942147))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999397) (lf 13422559304) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 846753704886501384) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 12617777208) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389073414974177288) (lf 13087260712) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2886000655) (lf 122606285078542) (lf 2886000655) (lf 2886000655)) (node (lf 14027448525) (lf 846754804666581004) (lf 14027448525) (lf 14027448525)) (node (lf 7852679253) (lf 104466222448676) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 11437233557518980268054) (lf 130856044986478) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6510288921) (lf 936836692953399310) (lf 6510288921) (lf 6510288921)) (node (lf 3293453) (lf 882802288551723056) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 786472) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 116011630624824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 747687708834709540) (lf 7047258181) (lf 7047258181))) (node (node (lf 80999653353768227677749252) (lf 878304191582781456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053936882281627786) (lf 950337595827666952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 87970057486344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1062957274937262148) (lf 7315497005) (lf 7315497005))) (node (node (lf 97317584773261) (lf 12483584058) (lf 97317584773261) (lf 97317584773261)) (node (lf 63225878470707) (lf 1004417075643023374) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728707) (lf 936836692819181580) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 846773498109362214) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 116011228758052) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 8781397854696597929998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473693) (lf 9003056039848619868208) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229436549) (lf 112161729380396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 127558315638888) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 103365234393126) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 107212585287704) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292645) (lf 122608298295304) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 846767998537875464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 765702100364902436) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 1335392) (lf 10134659219) (lf 10134659219)) (node (lf 8929061900174174208146) (lf 116011094409236) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 6567806579146423091212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007675) (lf 8560226090190170095654) (lf 1007675) (lf 1007675))) (node (node (lf 972865490711134356) (lf 86867861291036) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138001394393267) (lf 104464745390118) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 1071960074937548814) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 8781695112063214223410) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 129754989428792) (lf 90119)) (node (lf 2080612379) (lf 113254932480028) (lf 2080612379) (lf 2080612379)) (node (lf 105015911211163) (lf 1044957720237375526) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 8781713106670514438158) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3539297) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 7527172396562072010796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 134154580099188) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986864231) (lf 1071947981517602854) (lf 7986864231) (lf 7986864231))) (node (node (lf 5301739535) (lf 286748) (lf 5301739535) (lf 5301739535)) (node (lf 95119232770189) (lf 1044957718224109576) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7674611221371986198536) (lf 1695823) (lf 1695823)) (node (lf 16040960177) (lf 8707628904894762926116) (lf 16040960177) (lf 16040960177))) (node (node (lf 7748434236364146507923) (lf 1032259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 1062965520469164052) (lf 64325255864371) (lf 64325255864371)) (node (lf 680007) (lf 6567833600744187363340) (lf 680007) (lf 680007)) (node (lf 138004951548090) (lf 846773498377797674) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 1335443) (lf 3277113) (lf 130854635929710) (lf 1335443)) (node (lf 1279072873654419468) (lf 116556688949276) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105015911309471) (lf 1071972721200316458) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 846766899831537684) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609030) (lf 3285391) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112241189) (lf 12214599734) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 1062977070374420584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 882802294725836848) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9346855575561) (lf 900827138461597726) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488486564) (lf 122608164110348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 1071960074534895624) (lf 53331750412365) (lf 53331750412365)) (node (lf 1071986469257216176) (lf 7674647265562168016932) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 117110136283283) (lf 900799095143464976) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460773) (lf 14161510560) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827015) (lf 1062952875548573708) (lf 1827015) (lf 1827015)) (node (lf 3318163) (lf 8560172049193664806954) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 954857684640038952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 116011228872754) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 103364025581588) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 57728185999369) (lf 13691240524) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 846754804398145544) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 134151156957240) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417992845) (lf 12080144436) (lf 88520417992845) (lf 88520417992845)) (node (lf 1360147563826954254) (lf 950352989393338382) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 14027432137) (lf 666609714423037964) (lf 14027432137) (lf 14027432137)) (node (lf 13724904574675183108148) (lf 1071960076413943844) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691241495) (lf 9664708624) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 1004393987374891044) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777865) (lf 6567779558648170446862) (lf 1777865) (lf 1777865)) (node (lf 3358995) (lf 882808892869345328) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 1351717) (lf 927853678659469352) (lf 1351717) (lf 1351717)) (node (lf 6912811079) (lf 134154579509304) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 103365100175396) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 107212584484888) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131661) (lf 950350789967396872) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 1062937482117349384) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1071984265401319528) (lf 15906676941) (lf 15906676941))) (node (node (lf 114910844559497) (lf 107214866989114) (lf 114910844559497) (lf 114910844559497)) (node (lf 92487031319405306755432466) (lf 1071972719321268238) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632900) (lf 6272631652368769122316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 801731996895559718) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 102264782405656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414197357163462698) (lf 1071972720797663268) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1810587) (lf 7231916388498450808846) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 1062947375842525234) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 1071964470836232248) (lf 1106053)) (node (lf 3959676955) (lf 11543085084) (lf 3959676955) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 950356289807319082) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241755165) (lf 792721505279934484) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869320014209028) (lf 3309923) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6912663591) (lf 102266661453876) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485861384) (lf 127557510348904) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 93469226237994) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 109964249595932) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739125901) (lf 1098994316682887176) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 7674638242969750470664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958097) (lf 792723698129174564) (lf 1958097) (lf 1958097))) (node (node (lf 46731190509587) (lf 109964250038344) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 116009483894820) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 8707655913298387664908) (lf 974919) (lf 974919)) (node (lf 14093884496544902529118) (lf 8560090984400371990570) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1071964476071067716) (lf 872488965)) (node (lf 1288081172555055118) (lf 927828389891735582) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12819316894) (lf 116010288349232) (lf 12819316894) (lf 12819316894)) (node (lf 843877) (lf 765693304271880212) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 31338833174537) (lf 113262180548666) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 1099008066416705644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908967) (lf 1071953479075741744) (lf 1908967) (lf 1908967))) (node (node (lf 44531361898505) (lf 1597480) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 1004417075508805644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412305) (lf 8707800026287440527368) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 9002812838871671652388) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283269) (lf 79173293244432) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574692) (lf 122608701145156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1630359) (lf 846758103335731214) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 801737494453698608) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 10805821592) (lf 918834384642424872) (lf 10805821592) (lf 10805821592)) (node (lf 125908377215173) (lf 1062965522482430002) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1098959680723943444) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 3441023) (lf 42333143932939) (lf 42333143932939)) (node (lf 3959775243) (lf 14227865684) (lf 3959775243) (lf 3959775243)) (node (lf 59928820162629) (lf 666607515399782408) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 127555966599272) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015049) (lf 12215148598) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288670225) (lf 116008006647822) (lf 3288670225) (lf 3288670225)) (node (lf 941365585509941392) (lf 747685508469276684) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 8560226089090658467876) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 86871619387416) (lf 10268893319) (lf 10268893319)) (node (lf 855784546461073558) (lf 1004399484933111844) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007709) (lf 7674584203072756809742) (lf 1007709) (lf 1007709)) (node (lf 3326229) (lf 1071960077219250224) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044227608610) (lf 113256140750888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893181639) (lf 107764756668484) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 1044925284241702948) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 878304192119652376) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964941) (lf 950356287525617672) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 6567779555349635563528) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 6567788577942053109796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7674638256168252850316) (lf 13691543628) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102816485367955) (lf 122606285127700) (lf 102816485367955) (lf 102816485367955)) (node (lf 134705007206597) (lf 846766899294666764) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007273) (lf 936839987327336486) (lf 2007273) (lf 2007273))) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104749883086422042) (lf 1004396186532397094) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728715) (lf 9002812826777043746830) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 1098982774629367858) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1098992666072973368) (lf 1597573)) (node (lf 12550627475) (lf 12482723868) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 116011094589482) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 882793497827508244) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3228009) (lf 84122371432581) (lf 84122371432581)) (node (lf 100066766635142) (lf 116560312827956) (lf 100066766635142) (lf 100066766635142)) (node (lf 128106595147913) (lf 130856045232238) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 936842191719497770) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 13087260700) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915728511117) (lf 122606285062156) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 103363220275208) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906709713) (lf 7674638258362913259556) (lf 15906709713) (lf 15906709713))) (node (node (lf 29139004465157) (lf 83572547584016) (lf 29139004465157) (lf 29139004465157)) (node (lf 11363716797751741415444) (lf 116009886548010) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777875) (lf 9002812825677532119052) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902529118) (lf 1044928579018096682) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1062977068025610344) (lf 1409392645)) (node (lf 105014166282395) (lf 102265185058846) (lf 105014166282395) (lf 105014166282395)) (node (lf 614467) (lf 122608298623024) (lf 614467) (lf 614467)) (node (lf 942183) (lf 792714902036152340) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 26940786647049) (lf 112163608428616) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 720652915320127496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908937) (lf 882803394237464626) (lf 1908937) (lf 1908937))) (node (node (lf 44533509398541) (lf 10939531304) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288653839) (lf 1071979316256817164) (lf 3288653839) (lf 3288653839)) (node (lf 53331750363153) (lf 6051171644292049518604) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 1044925280483213348) (lf 16846315699) (lf 16846315699))) (node (node (lf 7822230218758660702340) (lf 98965710602256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 127558315409512) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 87970460139534) (lf 5973385289) (lf 5973385289)) (node (lf 3326217) (lf 9002812845468741419056) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 13690830888) (lf 303139) (lf 303139)) (node (lf 125907840311429) (lf 14161510456) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 9002893894868871446548) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 107212047613968) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 116009886015530) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344237589254090412032012) (lf 765699906710355976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 130854635700334) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 954870335600754742) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879678096) (lf 116011228577806) (lf 11879678096) (lf 11879678096)) (node (lf 942163) (lf 87970325921804) (lf 942163) (lf 942163)) (node (lf 8523800691) (lf 9003083054849314373668) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 918817891967893528) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220062870) (lf 122606552809508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007691) (lf 747675607227482126) (lf 1007691) (lf 1007691)) (node (lf 3375389) (lf 8560226095687728234544) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541129293831) (lf 3391835) (lf 22541129293831) (lf 22541129293831)) (node (lf 99517413499013) (lf 100067101294636) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 116012436914256) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 765703206855852070) (lf 15906676933) (lf 15906676933))) (node (node (lf 918813498284261508) (lf 13087473688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403915789) (lf 122604673761288) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 8560027915313891016712) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 8560036937906308562980) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422724115) (lf 14228414548) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 950356288330924052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 846767998806310924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 1044938478783889446) (lf 2056315) (lf 2056315))) (node (node (lf 119307817394313) (lf 86864103194652) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001528627387) (lf 122606687027238) (lf 138001528627387) (lf 138001528627387)) (node (lf 1663131) (lf 882808890587643918) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 8560226096787239862322) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 107764891746372) (lf 1597575)) (node (lf 10478164980977407000588) (lf 14227767324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685099188) (lf 950367284923760682) (lf 12685099188) (lf 12685099188)) (node (lf 778271) (lf 1098966279941685268) (lf 778271) (lf 778271))) (node (node (lf 684626317392527492) (lf 3195245) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 109963377180726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1062965523690389572) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1098971778305130538) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394321764490) (lf 10603487262) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130304812884133) (lf 1004396184787566604) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125265038) (lf 882808890184990728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908945) (lf 9002803831672416895012) (lf 1908945) (lf 1908945))) (node (node (lf 83418980840616371454885892) (lf 6346391609265000529936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 122607493185586) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 104466222252044) (lf 1777815) (lf 1777815)) (node (lf 3252619) (lf 936852087995236394) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 1099005865178857576) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 116558836432926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1062965522348212272) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 846774596413046804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 57727112224777) (lf 13422805064) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 7674476113383164837896) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 107762877497400) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750796) (lf 819749694678155308) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449436199) (lf 950349690858405902) (lf 7449436199) (lf 7449436199)) (node (lf 114912858316945) (lf 7674485122781442850828) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679221) (lf 882808892064038948) (lf 7852679221) (lf 7852679221))) (node (node (lf 2080579607) (lf 112159850332176) (lf 2080579607) (lf 2080579607)) (node (lf 11437512781245968695334) (lf 130856850292846) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5973286937) (lf 1044923084010487822) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 936845484885475376) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 2617368583) (lf 2617368583)) (node (lf 1351843) (lf 1032232) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 127557509644344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 765702107344224292) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 1004380791356112904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 103364831543304) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 1098986071956291652) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114909770817677) (lf 12482797626) (lf 114909770817677) (lf 114909770817677)) (node (lf 63225610002451) (lf 1044951121556996110) (lf 63225610002451) (lf 63225610002451)) (node (lf 1990867) (lf 1044923083876270092) (lf 1990867) (lf 1990867)) (node (lf 7986798647) (lf 855780697364103206) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759301653) (lf 7822194189957278826520) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 122608298524708) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 846770197963816974) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 8781713125362212110384) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (node (lf 810742502000967812) (lf 113261241024556) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 129756533588076) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 104464746020902) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401540) (lf 107212987154460) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511147) (lf 950367282642059272) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707800064226900869260) (lf 855775197792616456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877774) (lf 846770199440212004) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403094675) (lf 786499) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 116011228626964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729171) (lf 765688906225369100) (lf 729171) (lf 729171)) (node (lf 8523833403) (lf 8781587019075087368230) (lf 8523833403) (lf 8523833403))) (node (node (lf 972861642219094152) (lf 100059182333980) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399583387) (lf 116011228774438) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 7674728318260832927758) (lf 6510321749) (lf 6510321749)) (node (lf 3244331) (lf 9003056040948131495986) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p33819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8c8508d2b0866195c1418281005a01340288cbf19a20b9c17a8d071a5e348485586c9074e344c69990ad8dde199c2b290ac8caf1e9c17190a11a5610cc3cf827d1a1e195c33c867d1a5e34cc17a82e9197e341c690804d21ae02ec1d2839919a2344c07e8565007e42b626390c5088d1e9e3d38d20902722dc409505b8bea140253ac43908c1291e03885b2915f229c45747a7a0b634cc13e8d0f04be2c0c53a83a519a234643d3804d063a0a0c85086731a5634b42b282c32176291a3d3ca750732344c1d28cd120b634cc3cf8cbf006e42b48508d2b0866199c2b290c5088e131c3d384d51a5e19e436486eea18b1ca43d1c83b0f4622bc3a34a758f3e434c69590c50cf234bc86b8cbf09fe13548568a74a1af097c026831d04fd431612f8281215b0c143d3505b84be19f43d38d21074e0c14140483980d60a6a408c8b910211ef634b8d2c8f4f341c13e8d0f210e0ccc3d3806b19911e9e683827d1a1e097c843833505361a6c698479fa0b60b8c3cf8d3321b61e9a3cfc38104be1e7c142805119a2004c82d90ad21b20f8c13e838d1a2634841bb830521891e7e82d90d720b60b8c33c90df04fa34bc33e8d330f7a09ec32b86410702434c695843304be00ec26a86df11421e7c41c8447210e158c2b2829b19a2006c0dc505b870209f4687825f050209fc33c804d1a5e437482d48a58f56229285ac8b70ff542b612d8d07216a0974689825b215a341a86fd0b520b543661c0827d1a1e097c86c82e3050209fc33c804d1a5e437617a8cbea1b30e0412f90d90cf20a0486dc31f1a4143663d38d3320b642d468387bd1a5e19841c090d31a56435486bccbf063a348286ac0af09aa424c16950d384be015433f8284a19f1984219803b09aa1d14223505b8f4e34cc1c0825f04fe014466883931a311ef6697838104be1ae435f8d07216a416c13f47a79a5e0e0412f867d05020a14016804d00aa014465f8d2b19a21e9c35f90ce8f4f34bc33184d508661b7c45088a30f3e1e9c41c87bd088e066c07180af219f42d4683489d913a1b7a448c63f0f56224284cd0991a0d1e6e3cd8d208d8f1b1436385faa18b421c1e28d28a17f195401582950caa00ac3b481db07ad42d61828d20a15b0e0412f90ad0c86191469083f906fa008416f50ad8702097c1438011002642641be865105bd42ae0268cbf002209f4687825f05ea348469783f9217d09f612f90ab1a3242b4668827d07020e141c98d131a4234cc33e82870026108c3cdc3f11a5109f68568cd12156097c85a90a11a5609f48698d29218a0a0c007829b052e1a5c1db83c51a5a344c32e81771a420e9c69985650e521e6c1b250c5a15a334433e8d33215642d485086730952431432b86412162341c8698d2b007e10cc12f8299053601640358cc9016634a41e28d1302ee1ca40068747219e1e62858c25f21a20a0c32086432161434e13e90ab04be096c12e8d071a26434414186410c860a641b482daa1a3003c008829b0c920b7213ed0ab214234ac12f828104fa09fa867c8b711551e6e409879b219b22ac3a350cb8d920b72864c17706c1205e3d18816a16b34a485a8d330e3a3484697867d2156097c1d382870022013402a8cbf1a5613fc26a8a7505de341c1f982d8904b204c45b8824a18f10e402a867f08b943162b185651a56430e21c80550cfe117a860c40320c142fe36482dea16b340485590b51a26348485ec399084942ee2e1857aa17306743e6c7a70f9942de45b87fca16b09648568cd1215634640bb872907720d94409879b1156428469586670aca1d1a859c6850d49205645c8814895f097415883b9095e00241b250b1853642be00c82dca15b42b41d28d20a15b0144855850584be09fa27fc5050bc613fa855c3111a4142a625e8500849708f412550a79146429643c87bca1471eec41ac8b31071108e398837c84fb0144668804d197e00b4008843304be190c32b86790cfa09f46978d3309aa159422388350f361ff416e8d0704b61afc05782ef05a60f8c2118d20a143097c02a867f0505427e45087f391661fca84ec665007a09d284dc6d3018e0b7a84cc3f91a411ee63dc883501c6066c2235097867a3322446c79f111a18fa84ac6cf05b9424e36f87fd116e2272848c6830d49048646587e2823f047c00c8120a11f031c2fd508d818617ea845c0c10d920b82844c69b0d861bfa423c8a9108d421e6808d0f0662341a842c2ad054233da833c62120cd420e05d830101e92ca65948b2b0b65420636882dca0ff1e143c18654a0fb4164123907b842600aa257c685052512a6257859b095141e621c85730cf61182366c6cd0d9617ea83bc5c903fd41d62e48200a0e721f4356c8bf10c91aae356862f0d5541c610980c8a0df219c45a87daa0db1f6442ec8bf10f9135e25984d68f5b1eb442e506b835a07fa2c6c5930b1a1e42834c62108de12e429d851aa0cf11bc28f5065897213ea831ccf91a120ac468850618d9e0b8282fc5cb040141763c8885f8fd622144694203841a0fa20fcc2030b3e07e2208c8371172217a207c4110bf2103a82dc01105b941660e98211048d415e30f9055840e413a829c2150481414630c85b50bfe18a2827c1c704594136300853509ad412e30086190a6a18962de8624a09302e405e85faa08f06041bd504584ae09c2821c04b01ed) (ReplayFast.packedGroup 6 0xd6e3bf835aa38b47144d8515f8c4611bc2a1915ea3cb1dfc8f1c61d0f214786077802aa3bf154c2b451dd81aa088a8edc5ef0b6520863f388b5104246ba8ecc465091944360cd910ca3af066c11051d5871a08828e9c8190f4b003443c87a4a3a3181410391718c3e45c284ac2632129473e3368654a39b0a8475151cb843212f42fd51c9831208828e3c553031215aa8e2ca7d01f6035429a8d5ca3871c740b9504f8c3e413a8e0c5af03f521ae442886a8f8b20cc3e2485591962152865c04301e907b613190ca83cb07b42c281e4a37f176c2e78220a37b16142c183c28aeb156c2ba4d078ab6341a8ddc1c322d946e60ec876507ad3d7e1458f5ea36307343118249047e08040fe810b236146de34b8774a0c73d8c1639062a36b26c45228357051646ce1a78f5ea363068c8cb51af85160f0a8d6c54120cd2036454880ca357064c11045798ab615e28d4c611032245ec8a981e8a0bb187482e41a7835e069c01551a78c46076410a8246a34b08348bd51878bee140a1e8c6190c061de48c343cf879e16c41e851a38fbe2214462505da0ba08b28d0c1d1233f17140fe519d88ee028a897c623225d466e28a811ea333027483a5197812e024401551958b9207f28c9c8bf105546462a984410acd207e465881e90df232c4378594a31f176c899518d91a2216e454885aa317081c30f918aa2c7187c8b1518b8c0a18a443d88cb0fc6413a8c4c4b90a31461e3c8913b0c510d6e1ad82028af306b42bc518586d20ec28c1c39303cd46062af85faa2ff4124015517d8a8a147a8bdc191044145e603f81e6a21f19cc1404d31840e1de41108d31221d458e3bc9163209d45de2dd85370c4d45d6302912a8fd7415c3f5888511a645ce3bc9132a2e344ac0df8887045a1fb641987eca2df22d4410516d8c0a16f489581e922d721fc8b4c8b50fa9459e3b187610ca945963bf912522c7217c8995145a28a1f8a85dc55b217545861a08fcea2bf044c28d515d8ab6184c2bc515b8ab615e22bac4490ae93abe7578e8b067e39e2892c1c7224945662ad8574910722144415157841a08828aac22122a742643e95087840e06fc843822ca2a3075c054c4730b65029e053800f0151453e30f8103046145363a5874f0ca9452e0c9910d8aa644328a4c77d0f15451e2e581fca28718748a15145919621ea887c61d221d450e314887b1196443e3f188c9221d45062e59102a27f084c085823e904720cc411513d8ef24144899913b90f644e646588c8a26f1d940ec913586d20f4a899c61d22631d743c8512f884e0764829512d8c3a18a42c18790a25716f431451158c3e180c84b9115117a160c45f887d0c5144a623784aca24f22fc45e51258c3e083c11651239182219c2b5512190fa414288fc86b110a23143c5511d81aa01fc65b511b8f1621748284867916a219a88bc553222d44663ae9114a22f16d42b5907320a1445630e8779212e1e44889c8bd222322fc466510f845a164c3c8510d8ad6442e43388b50fb60882882c78b0c52217642e88bca20707440fe50ed8e761e2a86dc8850fd542be8368220a13322fc3ec50978ef21e2a843c22120f31f8c698c8cb0fad34be3b283d50eea019434b829a9a5307348294271808209c2683c613089215da65fc0bb21291fee04487fb116e1eba408c2610d3a436a3fec76320f1194e329864900ca0a6a3cdc04b01f91c1e05d80f4878f052407a40ff81fe42bc843424b90221fc207fcd2901fe425c1e340ff84fa33d43cd8cbf007203fc694825704960f8c20190991a0e09b405787ef116e1ff416986bf0d8234bc3838d308497092c6904d01818a17ea125c24b08411e6e132824b0f3643b468390af1a020cf466490ff82920d5a857cd290f36440a84bc3f11a4103fe6948d1904fa33d415182bd1a02425c69640fb81f6004407f4d338d361b3c857829e99a31b2416d43c79a3209f467a838f072233443de8d32849734841258d2907e20f1c20f85cb073607fa84bc265078a1a5c14c43c7839a0f1c21447bd84ca4412125c24b1a02425c03587bd21fe3482884c69710711ef668c826504fa33d415e87bd053543fe18b8cbf04fa33d401c83191a5e1994171825704e21fbc45b8d2921fe341c18c8d2f0d7e0b8c13e8cf504ae0c5c65f80af0ffa0b4c1f1824b1a02440e1e2842aa12f092c68090ff1a0e33241a08d291a621a6c881424ba1fe341c69490970496338a883c0690b6544160c083a30845440e13283c50531092e0a8824aa20308f421450ff85fe348287ec0c105b943ee21984d5088d43e62fd904909ca03f241ec8791079426613e8cf505d6426287bc4e709f217ea87ac2a71a0143ce0c090f1809606c2877c6850d5143b605d82d8a1d713d42fd50e98d261952873c4730055439621985650889438e13286490ca20a7c00d837ea183099400c8021053e192c1bf50879a1e09946808337210e0ce46648d311a52030486050e1815a04a406e50df8b8216ca86ec0530ae606e286dc071053941e634e85b29163014c83c47ab8f5622c244bc8b3112d436610c821700551e663cc800ca15b08f421750ab842e104a695c25907720d8a689c6d10bf522b645688b31141118621c84f708c11e9e21986670aca111a3cfc25f00a20e9414344e389e6138c2fd465785c610cc856427d8f3e09f4687825f0f4e)) (q (ReplayFast.packedGroup 6 0x1442285c61b0a15143e30d850e84e7095c139426d84ae09b2417c833105d2076419881c8fbf22143ef479d91661e723d9c8b30f65212e45c884a906f22e441b47f191721fc2428c8b9113d213e4548850900f22a440347c391521f0a420c8b51081212645f8848906322fc4274805917e20122eec8cb0bb905ee465817a9053232c41447a990621ea2438c831113520fe418883e88db21e4236486190f221823dac8790f69209e45388268f97229c3e5463f916e18fa3ccc8b70f3118fe444863e909b223c31f484b911618fa2eec8750bb9212643b85dc8b2b21cc2ca484190e2165225bc84b096d1f1e42484b68f53213425b446d908211b20bdc7c702f500363d4800c8f431e84006479d8f3a0032904c68505270964149422d8c3e08b2903c5bd0c4f186431345758b82184c2ba47958c3a1e52694c6231a511e9e01f87a6a1fb098c87e483984c220e265fc263197d422e131908a88470994211508184c64202830c26320c10a1e12f8286850b097c14244598872116222fc43908bd1ce62af8738830f15840c3428184be0a02141c25f05050a7e130829e85b3098c16c429b84c20a6a14cc26105310a5e13082968afb156c2be45778ab615da2bdc55b0af5131621e84c488b710e422d445d8872117228dc6210a3511ee21d847a85c3098c170520584c60b6a16fc26305bd0b7613182dc8a3b188428e45198c42146228fc6210a3d1486310852099eb09f467a437d84ca0df21bfc26506fd0dee132837a86ef09941bb437984ca0de2823c265208d480e0e8905e848b188c122423f8c4608fa829c62320a5090631182408487188c12151a7884e469a884c2612211426e131909aa1630bf485850598c4641628fbc1cb03f546ee35082bf0952428473651b58b8e1adc3ba42478c46091a8d0c6f914fd44fe23885b2a0ab11042444a79845617642864a3188de150c2564941803606da3ecc1c30c4b16f430c81eb22d61892314c4b90a010a76021809e84ff15a42e1855b128218a413f8a730ea206b42bd90a107660ed4210836907e229dc35b87750b621d8c83b809d012a0a748da427f948a15a42e1855b12820e042128a310fb21d943b5876d14ee0f6475e9009200a09fc723857b2142462213fc1f30356345c13f82bf1e6128c60e681d1146244fc53b47d98c5215a42e1855b117a1f6453f48bd8c4211bc2d947d98ad2156c2e18a830c520e0421287d90c2222f45188251040e02740ff818904421f7c44288c514f122f62b4855b0b862a0c3148381084a1f6430c8611049226c4297862b10fa22fc45e8a79950a21163bc878b0d6e1f8e39d87748fb32ea482f85b3013a125423789b11d9a14bc53f4629950618642b485c30ab6184453d85bb0c5221ec43f88cb116a1f8c42287d914e61d440d6915d0af629f421f90a10a620ecc1da842106d229dc82a87750d42123c03a8a7903fd250e350848e8fb32a0c53d85bb0fb2250c82ac75507a22a124a1c381084a29ec5228a7707b216ec30886190c5221ec46587e3128629e60e691f6928729ec75e8a770b76184430c862910f6232c3f185690b86156c5228a7920aa28c23ecc381084a2a0c53d85bb0c221864314887d117e22f43ec85690b86156c4a08a450eca07444a18a79146209441038221031207fc04b827f23121e2c3bc8a84a3130e4c1ca8f3094f316ec30c862910fe22d4422887d117e22f431182490b6626c423185370102123454286a10ef229e24a1c1d10eca0e0421285690b86156c308894112862ea48d0905f0b6606240d281ab00ce088401580a3040e34bc518513f840e458c542512b83fa08040d291969a5f188c89f4a81884e07641e94a79a1da1dd2432c7451a5d1f5630c83dd23751e4610382208ad32a0c54085690b6a184430c85c70c5221f445f88bd0d6e2a143bc87910e761dd43aa83d08ad32a042a98611148a29ec2db85690b3a167c2e589dd1506064c0418619225621f443f88bf116a1f6443287d50ad607940f3874507ba06fc5398a77146244c453c8427226944c630891568ad315a4540510d8e8a4432891c8c510a722144294d2f8aa61844891478f90d623122b4ca7b15061e3c5228083032618642db85530c2244ac43e887f117e22d43ec88650faa15ac2b481e50e7610fc22083dd14fa29dc3b287750e2a1c7c27f80cb044d1e3e541861914f616dc308862910f621f446588bf10521f6445e878f084229e4106877d04421e2c0c4819b0e7629cc1d8835907d11e3e542878f13b923263bc87918c221e2a3c7c779150629ec2db86110c3218a443f88b5108a21ec46588c924061cec3a28a731a5e1e3c518820722851e3e30c8a7b148a188c12489b10a6e02043c786a10eea1d543c8478f8b6e123424784630b1e1194220878f14fe29f4378853d231134be3bc8619128234bc8988a769a5f07441b48d2f0401480e3bc8a830b6e1844882c619220948060e881fea2471e2c0cd9122a2eb18648ba51ff8216043c01551fd889e19528fdc8cb0fc6413a886c611221947e630c8628a3ef415c5185155a2aa07928fac60b0326455a8f9c52b23b1443e12f910ea3e306248ad51ef916a21128f6d16b03c947ae44391570fc320cc3f051e9919618744648790a2230f7c539482b8efe44ca1adc75d06b64794888882aa3cf18143bf820d2287450c2c2858320b9) (ReplayFast.packedGroup 6 0x48442a924d04554a0e081822ea50319ec22c482f905e231a93fc79124fb41b48fc527b910647e293cc1cf014549de05b80f4a4eb0744100527388de1462938cd2f1a6549be43e916ba132449c8b5526d8bae1362935c8830c5549a625985dca4cf1d8439c445b809e116a932c5b103f9498e2fb8500a4c3119453f51bb8bfe16d429884412375481e903856aa4bf117c33b8500a4bb01ac14f5065820e1432507c53d20c9227631f889c84ff1af42ee421b843609fc507525ba28a189a92cc3750e71495e2cd85af03fd1ea63d4800ca4ab172c0ff52538cfe29d2928c85b1101493e0e68200a49b1644286524b8a4e29fa924c43f0955491e027845ca45348a446852458a16490e8c68796a43b150490e5241a3de122291fc101048d48f603080a0a477028400d81b0a473216c3f440a980d202a28e3c73b238d48de024804309fd48d602580f4a4671d9c1b68738a463175c3cb518f824244e48c7904ea45f1954916c4bf0df61462915c369234e104c207878521f948a642d850ea44f08541235225804206c2911c0c12129484e9099132a4431644244521f8df21e528f8c73b23e14876237851aa43712f427e521988ca1432425c6a51096225290bc04908b5485625d85faa0fb076c83e521391a6484686d8230a0e741cc2b3520f8c0a47e4103920d90f60484115520ba27647e2903c6ad10fa47e2434c84f10d14716288918d0f2546ee8ef86ad234321f4313517d83a600aa8bdc77923c545de122916d847e0854215516ba37e1e2a460c8c10f1545463508774a29719ec22e435389721462125d04504960d4a86ac4b30a1943462ec850ca10f074c0c34ee18d360a7a426c7a510993866338845c9a3318448a44a83950607aa61cc0550cfe0a1a541d16910fe18b253fc4b30a1529f684c889e94f70da41e74a77a2b2456c0d7845c94e71dd421f86a1090d26c68ac87d980a611722b4c4b90a3512563b287748437283c2b485c3043626c43ec84950a462a0c29b91c50a5e29ec2248a7f0d6e277623784a4892b1f6452289dd043626c403e8a0f0c2215a42ad85c314e6125453d80a714ee29f407d80d5196d29de2df86130a7a2a0c53f920708ca21fc8f79169091210fc68c4495936201f435b8547150629f407d92070c4a03544438a77196e357c58b87c50eca12540a18ee10b6529ce3ec8a4513ba086c4d8807d141e18442b48ce31506029c90391c522d643523ecc255043727745078c3914f6086c29186110fb1086e52289dd187229ec0418a0f0c2215a42e18a8314e614ac2988a7f14fa184c25c821b09fa34642bb80cb0fa6062484c82268437086c5078569150630e453d8a730a5629fc2988a7d097229144ee80832142115470c80a500c2019c28d4e1999aa337415e82b519ca1c8466c4a8583124572539c21b141e15a45418a4513ba30e453d80830c22156c2e18bb319c6189453b876522220294022804914e6386210dc9dd187229ec50786110436148c3ecc5450a9629fc53e8a8309661194903887b10aa142c37c8a848c4b0f743ec421b8436277461c8a7b141e2a14541824f0ef245d4295853110f629fc53e9139022612e428e86f10f25086e4ee8c3914f629145078625029a055c0b1821a9a33170c8ac90d10aed086e4ee85bf148a020c50786110ad2170c5428a83049e1de4903887b10fa21fc89c912723de45a468c848d091210fc8438a7d04360b0c0f2818914e706442bd875114e5421e30984ff210e456268cc4630b1e11943cb8a7f0de2147a312c5bf0106184467a8a851506189469687211a320ad4687462599ea0af4312859307a144ae0528045009215ea88dc045009215da888c1db21f7019c2d950c988a6456261cc54d18713b8616181bd0c4930e661c8a0f13ba15a42e186b7219201d45418a4522ea2a1443f916921aa29f4770852714fe11bc25290a1222243ec0a7871120cd44468888e6f222f0ad4761511185720b0c73250fb9d563984771c2bd1d453b86864809900ea291477090fb1d52053c3888ee320ce468287dc2b9058639b40f28283214219f484e50d58b86341c2ba90d183121d4488881e4a1932a0c52284a91462112453f8a7d0a4e338c8dd8ee09873153461c50c58e7642760c4857aa10b11c432a4c39941e18442b485c313ba1adc5418a8522ea1de443d887d10aa44e4893908502c61e4c37887270dae1e3210dd17510fa449c43d86190c22363461c878d1f92133421085dd234e086c3ea8a76a10f1cec36b8788a10b12b42548a3108c6112453f8a7d0966149c37c850aa0fb07540154657870e195a3dcc4330f7129e630d8a789a6717148954d318cc64352668c6032235232e3088d30917f18648b648b98c3e421a45bc60b229522d61c390c49167188c83e48a98eba46ba453c5ff222d227e308917a913718848be488f8c3245da138c66b04e1222e31191509113098c66848858cc643ea43cc2631a6521de155908490eb0974864487384c6434216dc26105b520ce12b909c845f187c117462d8c3218b21b2c25d06c90d8e12e836286cf09741b3436184ba0d82169c25b05a5110e2198442888b10cc22244478866111a137c25704dd09d612b82748a1b186c286456b8aa615aa2b3c5530acd18ae30c862a8457187c11542318c3e08c23c9c61d0f251e5e30e87968a27186c28945118c36))) (q (q (ReplayFast.packedGroup 6 0x2986367939e945f188436786910dfd26760609060926324c41838305164d24c64ce8931164d28b61038605043d24c6516899d272609e413b825f0bda17a42d586230bbe166418f8399074e0e941278251166a061c8ad809d012205340b2845f01922cbc2808b2d0056133c4984a2da72616ac3118599145a0e944d64a2d933a2c9a4d6c1ff049d267618e8313186a4e4c9cd93a5133a26b24d1c5ed0bd64e824ceca2d133a0c743118a61134603c412849a38c4217b42f585a90b3228bc4d493950c0229942a786b70eea0e8494b8417134529963108623023e2d72530c6211356051c5aa4a2f8b4e16640ab815f028e2d74295852727522982516c62114e226bc0af80f1028e2994536499d8c42188c517899d02be03c40a38a2d14cb149c5ae49ada74a4e6c9c986210b4e166453789ad02ae057c078814714d62d742928a6527531adc25653a5a74a4e4a9d3c12504a14e9609293a38c4609429aec75126b94a8e2da92a2a7430da420b539b86664e6a9cfc69b0dfd4e762678a60a7370c7460c539994ba29642938a56a72f0cdc5f753958c4226b44d5852713514e4e58b830706262e645ce8335177e2e741998331167a2e549c8c69b10714e3e01c826ca71b188431180c100d6048a80dd01b18c230c415c8bd6a07f0e3c7a4501ba03630f415e8bcea0370ad41618be29e973cec80d82b91f850efe7a58391207d0ef61df859307794e2e15c82bf1a114e262e385cb01494e1e038806b0a35427e3329385213e1b7a9c2c03920894e0e24d90c68c5f18bc31a86dea70302249bfc83f0f6d22fe0c883df117d4df637c8792a6f71194295850ca6f31cc41bd5377871e0e14786535180c607bc9a853758dfa11d428c44538c2612e429e86e708a613ea9b9c11520e14dc624f86710092117a9aec5cb035a45749ae857a89bb16dc26e536f8b7614ac313536d86760d0c7b0536b8b7618b29b4c54506aa1c9a9b3c9e90aea27aa8a2c5810b22189c8a2822ca6cb2344469885b1106142c2c08626a6c7171404b81ab03f54d866c58f1105ee3f329afd20505c202ec1974d2b8e5234aa9aec76503a24d6e3ba81ff26b30124338849f08b94d5e183804d01f93fa60ab816509f93db61458f6c99ef3fa479b8ef7055e33da7f4cfe905460aec6814fe99a360a947b84cf999f20ae415682c519d533e67f482bf054e33e27f4cfe919d94d567a18da505e23f2a9a9cce51d0a0a947375351808a0292961c1c325854cfe9a8933f1b020bb46b7533f85de4cfa9a8cda71e8a0bac7d1534f802200840d9534d801e006c0d9534b804a005c07e4f3d9f8a3cf41799024a69319e414153478f8a221a9a2c0d502854d0e33e8280a6833d046d182f11f914cfe17b8efea67b0134282533ba09248d299cd09904394cde8368222a34342648d053358d9e48128d2c2ed1c393fa61598eec9f074ac48d24e45804206e271ed049248a03d2711ce3d1c8a3cbc1c98e229c8b0e441c78e449c7b3fa471e83951e41361e7c18d6b05ca361a7c1c2eb05ce3c326becd7d1f060bc477d53338cf20a0292ec04b0371089e34d925c843b08742e88226a6631734313532f8c02189a996c117022a00aa995c04f016e03da994c101037a08fa993c8990d4d4c96028857ca647014402a8576a55b4ab48fc531fa2b24c7c8ad5321a2b645640c0931f80a606c298ec5e50bce105298dc54d218d4c663fe829ea62f0354299813ca62b41649888247116617dc989c4770a354c462d781d70a364c3e260802aa61b147c28e85af0bee091a683c5c11a0d4916025804f0aed47fe37c84650966491283dd2f923fe4be4122824303ae41ea985c0b702394c262de91f88c8b19141bc53078d4e4c1643887f8a543071c10392a104594c0e41891a0a60317d427d52ff842a090a97ec59f0b5e12aa97dd2a1209d044623b81110a354be610881d304814bde3a288a6a40f17fc90352f5a516110a843c211210d4bce353808925e31ed444c52c583864b12977c04301ed4bb629392eb8966143a974c0db1a9145f60eb917c89bb181c22084dca23f447c2b552e78fe61eea972c6dd0f194b7e96f92e725ca3e1a973c2e505e23602972c2eb1b154b7e78892df1dfd4b8e17282f31f454b861768fcca5bf0b9c6b74941801e250296ec05125b719f4143469580a629d2349c6950d2616ca96cc5ff0ad54b469688ed4a5af1d748f4d1e90c4d4b56089823ea5a711048ef478f8f1e425a968ceb50716399a967c30f03d94b3616b86549047208c46a52cb841a184411152c988de150425652c787b646a2962c191117d07a60c881e8a3d347a443d41e580fa07920ddd099224106d60dd801303694b0e0c988bea583171c35b84a4a57f152c0b652bd907e003295dc04d01e9132e26585dca573030401547c7911a1f1a95bc77910c94ad60b484fca56742bc8ba52b1a0da45d20f4c3db03d14abe05d82dca55b463c43d52ab8a7a147214ec06505394aa60248a74a54f042411552a591064142951c5ff0c4d4a868a29050a53f1d741e8529d8e8a452294dc6910cde19528fdd1fb10f54a6636980c705b94a5e107877f22854a560268286a52719d4948c6c30ca9428e8518442a51f0414115528d8506003c14d528b907e1fe2944c213022a08fa943c207045921a623d85b289bb159c43484dca50b1df42ee524d8fae) (ReplayFast.packedGroup 6 0x2a1a5cacb91172a0a8c5d14c3198622c1c15b8be298630ae46484af198624e7c5e782bb15e14e7e16082b515c930c66188bd7056e2bda62dcc5b056a2f7a265c4cb04e94e6e0a693a2a36f09440ab81fe995f32bc5ce4c3d979e2bc415f8c3c97df1a5c14f4afd820a2cf234ac3c507650a5634b8065053d05e60bc85a90b56188c14a841b085e316c5f783110d2a2f7c57e83d697df16a42d58bf717de0e641e94c7397460b0c16091b6934716a42d583d707aa31cc4d14c91858a2b9257ec2bd057632446508afc8d2b316c5ef82a3057a0aec34a53938d360a62657cb9505522e8a600c06b052d2fc66008bf115e20a945e74c0198020a841558ae498032ba415b8bc6852b0a546364bfb8d761b7a5f7cc3718b60aa416082c30d2b32bc60043038c46093a14ac9a30c4610bc16b843106d205e462c9393052a0eb41d882fd173a1dbc1618bb6852b188c218842f06d216ac2d483d51346098c16b81790bd2169c2ef859917f62fdc1d7830306020d5439287210ea21d2c3a785010d2a2fbc2528295272a4e5e9cb82c705762f8a9cbcb07057a2b929cac04501454e4e2d585a907aa29ac0bc939327462fec1aa8bf697f7098c2f585a90b3209e41d5923317f54e4e2d586230b320eb41d8830905fa4e8c3b7824f271f1c9c0b281fea60f1a5c5f751b795c632845db4bf7a0364c1c5fb8c3105460aec8db5307a0362f3c5eb82a905822f1c6508ae497ef0a8415a82b717ee328457b51b7a0362fc46508af0a287019414d4caf85320a5c34b8065160d329e0328296994301945a2c69705352c4e19a8bbe9257049c30bc05b01090c3e092824c82f305e4589830f019624ac5a283250c2e31ce3118403085d2d165898b4513460d546394b45968a0d549d14b45860624ac18782e317222d143888bbe968b2eec35d8b4498e74e8c5d54c298ef22d2630184b30a4e2b669b287928e5716ec55d417982f224d430bcb1318d9132e97380dc82f32d2426585a90b5605e41e944cb876e0c3c49582e30702188c5e9938f0fea209c12781dd07c2310a0bcc623085e0f8c58989a3076e2d24495830f05c60e0430b85a90b560eb41d783d503124e349d1812517b62b645aa8039271e02b43f787f7102642941b1836101be03743958179098e183c11088b10fae132c6394b898d76427a5a4cb1317512d16392909f09a62eca49ac623086124ae5a28b130bda17ac49589a3082924ae5a48b4504ee097c58986230bbe166416a8b89183a0e7c1b7836922b62ea4127825118520774092802b127a24ac49c913d126930a62d586230b32093c128809103fd30762f685eb0b5216ac311841307aa10c25c4c5eb16922d1416b827904be16a42cc8b890e722fee8db8bef8536007c32a4b898b5216641b491b705312d265a28b130bda17ac2d485ab0c460e8420b841305fa10c41ea938d14d6321461a833b16a92d165898a6518d92ce6084822e965305340ff4b1388362c4a4edc779228524f62d58599135e276c49e919703fd2c4e3118a2b14be297452991e714052bee33d877495db0194538c69b053529b63108623029e047a498c62302c60942187c30f0836169c2d485ab0c4616645368931061e106c18b8c3714cb188c2174931861e106c53289310c4610bc3108623183a0ccc1988b5916723002536c42f1651299618589318c4610bc595430f94ca24c417183810c4229b41a48a7115da00cc13687f910e22bec187832f166e1b243808b310cbe1bfc3828681168a2cba187ca6d14e22bb4532893115f60c3c5894a2f80ba0a4a187c6cf0c421bfc3408a2f01764184535838105c600cc13687f910e20c3a5a2c4850d4d0c3e18785a90b56188c5a2843108060f525a2cc9517de3242589ca7119092bee1a48327064a18843118b45016e048c08f806b028e2e541988b9895db29c45368349126218843118afb064e0c945a280b71626048c576806b06622ba25a2c621171242245fd8b4906622d125fdc333272d2e26614833316d12c4e310862316252c6e092811e95f729c45368afb061e2cdc56d86210c46422458d8337162203045c44afb94e229b41a48931065e02ec57d4bef8cca1a9257dc6210c46321457d8a6b17f60cdc5aa8b8980c2048a538ca6d14e22e2419c833b16aa1884311811f028e4e345ca4b8994da2e24538426f8cbe1a0c983826e97d31a0c3534b898c42188c19a833906762fbc5a48b3980d602dc0914b35824a03da596c5730d2929c6536834912620c9419c833b16364e345884a6d94ca24c417183810b4e16a42d586230b3230d453887ef0ff242d44528a6d06060c0459a8b290cca2ce458d8a6b166e1aec21883c5075a0ebc59a85e90bbe1c9436f8b2f0a02133c4588b2c96730c043118b391622017c1a18b37145e2cc490483b708612ce6310862306aa047a536cc350c42188c4d18b2b183a1c4464c834114da2d624d1c623134610c2589c145023d2c2e032802a94e3095c171827104da09bc019803d0cbe19a43328a7116160c6c5968adb16262fa459c4b0b96162e246578ca117d315cc9b84a71994e0c6c5984a6d8292047a4d1c9a3085d29964988a6516322f2c3118b9104a205740a38bcf06662d02532c93116320c045e78a65271a2d04535833b17d129ae3108a6094cb0c04310862314ca2d0408f8147172129965e38337179d)) (q (ReplayFast.packedGroup 6 0x235490f4b018b9e176c8b84617825a185a57bc45f09f52ba661a8b1f18312a265448b2888c3013c33b846094d7271456285331579299e27590c694c71a5c339928c935b0e7c209459985b248140088b10885b2c8c593430386062ea49d18303135a29ac642842d02f2169c2cc815702be051c63c8b550a122bdc53184ad0e2a05e4216815702be169c2cc8303135a31e40a38b5514d632142848af714c612b45438b191489298e3108a6f148a298c57485312142299c27b8b1895ef2bc45438b1695d318842f485df14de298c2988b0114ce13ec38a8c7c94d70c0c4d68af7085a05e453587090e062c5c9d08a4507422c6256dc26504c6105a4dac0bb259d26b6216815d2745268e60c82ed19010c0e57b842d02f226d459889a30e2a0e9c1d4901b135a29141818ae915b52cc64da842d02f217ac2f485a90bbe16645988775150e1c7c38486b50d6e1abc5fb8a4512620c0c4d6839b009606b439c845f09f64d2c07e802301762cde36a8654966326d42168179074e0ea43b7901b135a29141818930936b10b41c0871d0e221c844da83a7075226b41818ba317222eec5db8b6f177e199415e803d160f1a0c62d4ae987e62eaa572c72115d22f1c5f182b315c92ba65988ae9054e2c1a598c2a5057e301a14ec15905392cae032809e965330c461e4b218c920b72580c48508fe2c0257bc623085e2bda58fc2e517b52c666408c3505e62f6a58bd01b009a0a0c33e93a0962701349a44b118c860a0a57bcb3718d92b8e0ae825095b72b6c5c84adf81760b6256dcb9d05ca2e62543c6731367013414149ad8b56188c2cc91b703f924d60ab825092632e445dd82f317392466032816a885b10b448c89b315b624c45a68b5505e20bd45a08b65074e268a498cadb136624c448c89351359268e2d48599134526b663685a90b3230dc17882f517be32541d389a38e2a1dd249ac1790bda17ac3118935150e4e6c4d189ac950f16ac3118599150d2b6e4d98931123210b40bc85ab0c4616645888b27165624d4543c3a5049e2ca412849b3936624c43118b1304a126ce498842d163124c648c8179162e2a1c5ce89b3175124662168919167a2eac4988b9d15b631cc6574adb82f22912498cba302f216a42d5862314ca10c4536836907aa2b8c8848bb7058e291248cc6210c46246456d8919085a2d64588893116821c744da872516ca1dbc3888b5d09a62bdc5c48b6892332b7c2168b1f169a2c845a881790c46093c48c939f16812c865a68b5102f22d841618a44963f18843118b1f029a047a58fc1790b56188c2cc824f03fe0e945984adf885a2b7c5aa939b135a31b42f685eb0c462c7c4d1c39f14ca105c9c689a308612c7e9cd817916612b7e9d1842d02f205440b18b5916a22b7c4988b410576291258cd3a302a22d5256dc151023d2a2634b829893331ca41b34935933224d45448bcf05ce267c5e54a8985e20bac4cf8c1093332c8458c82e5164e267c58f493d8862104a49dcb27126b24d45ed493985723232265c039099524de00c82dc926b0bc461a49318bda17ac49893a302c626b41cf8a65082e42c460e49318b56188c2cc83a5126124660bc85ab0b320e9462c81fe885b26642d4859915b610b449a89192036246e1d38774923304044cc8a89085a24d4311824f03ba094409285ed0bd216a42d58599166e0fc41f980c90eea1cec1d481ff030e24ec49b9115123624648cb4937927224dc8cb493b927624f259bc179084124d64cc8a890c4610b40808adb126a2cdc0bc8c59085e0fc4648c76f076531663398c98966f188c0f9824e926b4e8c38f816c885b266456d8a89020210b449a87150cf205e464c85a90b3226b41d58774935b16ac3118599135924d64cc8c5915b62c9c0bc8bdb186a0bc49cf442d964e2cdc9d18179126a4aa49d185a90b56188c2cc93a107420eac1ea842d049e29ac9c74935a74605e42d586230b3224d41e292a9272e1c9c0b28c91274316a42cc8774a72f188c535842ea5531c7c339816d1933011c1414b37964605e45fb8a4494d717ac2f6841714d63072598caf114892cbe1b4843095b72b6c2d586230b321c744da8721165e0ea4498c24f126207fa57bc17915ee058c1ab4b2f82f24e8c0b193a1165e2bde9cb8af717ad2cbe5228b2397b60bdc6404adb8c42169c2cc8b230e4a1c443908b2f166e2cc428493a302c62b6c25682c7090a298a62dc6a5260a09ca544cb2b255205e461b8c6d15120e9c62d8bdf191b0bc45224c6198c21fda544c6210bd216a42ef85990eea1c7c38a8709191a140464a8c9905ea134c2848a88a5534aa49d14c618f6a021257bcaf7057e31829d2c0890f6a1fda9d0c5ab0c46166464852a9962631b2648c3ab13592c4e0b185ab0c4616644d683a91369266658b8b1313322a1e5d58c91175126664cc8b13020205e42f485df0e4a1c744da8a8702d614043a7875125512c4e080899902de2e740bc8ba9175610841f9870f16262e629cfc2b5148926d62d485990e421dd24cccb17175226d45ce939f133204ac3928bb2a73f2c5c5d489b5173a2eac648c17908420fcc38e8b9905de2eea4dac179025226644d9c2e717322eac4cfc3f3084126660bc8623133e26d44cc89b3175f081c30289da950f2ebc58b85e90b4e177c2cc87210e3a1c945db84a51776140c5d9847f09aa) (q (ReplayFast.packedGroup 6 0x1cec84b543f8ac2157c1bd52118ef24df490888d30b0a220c9e55211a6fa234c0849210a55b1de43c952a987ba22a28eec4b92551417603e91dc960316f40df875d255a2c042e8905ca87b1d7482e48458b8e2112a1dc5c322b950e635b84a8a4d749ac4694625810618928eec3dd03d5434642a8121020a08c4117859121a129fe2938a7e8a87150c8ee53c5809a4f12a1bca53286b01d40a0c34f028150ce25e80c8a8631bac28084ff09764e5c869832ca85f10bc1eb542d8c06425aa15c37319f14636132918ca853025483b542789721472a12c6032796508e42e878ca8431f2c41d541f8bfe159aa0ec4b90a7a1402a0dc07503fd4aae25c92aaa77b156c31084b90a7a4dd49de457788aa15da541c53700fe2a0aa0cc5ad00e5505e41b8894a6630204246453b897214ec939450d8fd2048442d887b266214329dec4532779460629e84b926ea1884237922d23021b9c2258a0ea303195483f9180a82b151c256540588ea226a93fc5d70a154906302927e830f0dcc0c351fb8a5649049b74f4fa3f6189a696cd2d1e9e0a947be527da80a2332516c60524fa28b28bfc5a5039e45faa09c4750b654c1e3009306a8231bdc426540f832615aaa06c189096d502e0c98a96a813412407e5407832646ea2bed15b0afa17048635405a3260faaa01c67714e950061768e90a7ff00cc3328272a7fb01440dc43e780a60f9a9fdc2f71d59452e2bb914b22b534ae0d18d2a80af17240d58056a7f30994131840ea7ef062489853f586aa2f1a9f9c6eb06aa0cba8d7c6210972114c9ba907f0bf6044486c4fd19fa200aa827c1c7235d20860e38821209d4fc602581b2a7df0d5410d45698c221b749ee91a30f1914fe29f8568a7db4ac496553eb91064dba9f4c45509f92dbe3048b6ea20f01b488351718c0645c29f3c06100554f962a58172a7c700cc1394d2b842e34aa92fd25f09f94f86276845aa7bf18fc45553dd8c1e036c11153db8a6e05029ecc0911fb205ba5aec20f16b94f5e2a584fea66f0d6499b53d5a14e1b7a85cc17721714f4e323802aa5fb040497e52458a9605ba85cd0b91031446e0698222a13f01ac08c405788a2446c922932300ad213e3ee87e1109e231c84f52618a4a49829e8c4490951137e26f85faa79f434c19453cda1b217ea920d24110fd4f2e30191f8a793468c111524d820a12cc9268222a493118c92450d58a4e43529ddc4b327754f1e3b4913ea78b0c1c97053c38cee11629e0c60d25c94efe29484d6a77b41fc2fd5123a18e0cba26dd12309b54eee294850c94ff163c53f50e78876439a9dcc6d910992dbe0ca8b6ea76f1de43be8ab4920312cc4804b2f882e2cbc20a53b588f21a7a9d9c47700e54ec61648324a75f0134967500b9e623f841c48e46877f0efc80545218a421c3c28d53ad816e4eae0308118a4a7015492943ef80a20a1212ec25b04ba0fba9d4c0b702314e8e0c0837ca74311dc2d9539f852e0a649cdc06f0ff94e5e06382e0a71f097c13183249c33126470c538d8cf20a129c5c6c905c14dce2ce859f07a54d963978786a6af0414286534b8ca20b829a4c061013d4cde41483e8a64f19f418989b2a61f0f141bf4c7d879e0f5c0ea837c8c3f187c63e53078966149c37c93650f294bf603a8170a5d7149c99752e1817603e296ec2d508294b4e86984a8a59f19f414252c18a8a1472954c4770a414a36310846f177510d621a9326a50b21748a4526d88e21a7a932c277065d484e3718654905f20bc1f544d98dba035c26c51f78ef247a28eec46f0219470603280a2a0e714c422090730c4d46de89c91e4a31b097c1d6513b85960faa88fc5db045d437e00780110231436e91c850ca13f1e342e7926ca07f0b7c3218286a03710ec2ae85b29fb3039c076802a9fa317140d291f69c531c7c38d8fd89a570dbc67c41fb8b2e16940fd4cf98396061a657c59d24c93256132826107a932362d1855f06fa0f52489cfc71fa2159471c49118b364702481c0610086028a480c5530c0e2122047c911122600aa046c903120200aa000c08d0002023a642c795231a4baa63ec20f250931e62fb823e98e7181c9694bf184c24c1a137c2b904dd2b965728bf098b70bdc84f4c3d8c0a4ab261bc60f23b907a60e181e89863071c9094c1d857a4e2a608c3871a551e461c9903e8ab30b9497044b78c0a1e420bdc55902f511b621b84b6886b10d423643e78cf60f9a603c4c126e52f8e05d935697bf011c2824bcf81820b62138c25704e1221601d888497970eac96e4bc786b20fb4164832b07320ca25c4c19b17112d761f4882d2326436c4668b5c977f147c28e8477261d2eee2ad90de8a1714ac232850a976f44342ed88649757085411f4b9d849207341008d2f232d2e262ff85b524fd2dbe3a2911e96a315245a84b659c46393c1c18e28969b15345a8487799f22d3443b8ef7056e340a5b0d2fd20e92d761078b59a3c62d562c9822c880f101c2fd44dd8a6613724c8d35f064d26364c885270a6226324c8c9910a56262a440c84f11012d4621c843b013a17242534b4d99f2344478c82a51ec52d0621c843b25812cc62ff933725452ca610688b69647170c2bb4b1f8b96157421d876503a216ca086c10d0982146a4eec54113b90f9e2b9845e87cb0f9c2ed83e4916f16e445b4b17a2ea44ec4154b118fda) (ReplayFast.packedGroup 6 0x15499251bd84aa09440e6922690b345f42d9451188ca14b4288485790ae2164356916f237a15aa8e2c6f92389545e3bf879289b312cc26c5515a37e478a972c61125c953ce1a694f2a4634dbc37c887b10aa44e4918850aaa27064c8ef53c1a7ba176c9e0540f8c16503a460c8670bb62302a88c5db0445543e2e19158aa1b0624a85c751287554262bd818904394efe30780d5277d541e2fc823ea3d7064c30285bd23d6189aa82c77914fd540e0d3915aaa03468c464512d8fae426489c887d2259090610a81cd04920902a7fc6d7230553f60e68249175553ee2e591b0a9f3164c8bd4a2d8312032c51654f78ea215e2a7ac77f23ca23348c9913aa6c34d84315524d840e0354294924ca9e7034c0a154f18b8e22f256cc6010a4e2b62a77c529245153b62e384aca65713b499543ef8cfa0fbaa30c26504c20f3a700c65d28c1002e005800707720d9431b82929bff37fc77a82b31a5937fe13382bf1a5933267008cc9090637faa75c613089213ea412c387104953a61a7947ca9cf072c0d19146a3db47b48fc54e587064002a71c55f06f94e560329394a9c3030c08e54df907e1edc04353e3839e43ea77cc2ef1df14b8e33493e2a2ff072c8bf5137884e44da8c4c5c308bd3bfe0ae8149047d156677f92e30ab23e1a77fcf111e8a0ba477f5009842608fa723d0091c8d3f867f0838707223c8a7f0cf3107163f82804d18920114b7601590d925b9537637d9272a5a7153435b92d310ed475e30591d6a9b7195483f874b06e2499a412c3e1104a5272a6cc31117bd535e33282f7270948a637c810724521e5aa6ac76507a5534e0e883d2a15f062485754d1a282480c02281b8a99f190434b94cd8ea61dd2827c3d9209d4ec610692cb07d6032c9d84b5d8efe2d72a65c20f22e153260dc81fea5670644959513b841a44eaa63c77d04052b6637c84b315b149ee2c1927aa7bf4f7c3a354c58b1e144a2c3c84910b6161c28954c39a3206241ac873b0765530690a8654a97f0cac1d28328a26b1d9489a54bd80e20a6aa5dc1cf012a41d2507c53d141e48b49ba86e78dce19528fdc5bb08ca47eaa5cc0eb01e600aa59bc55d0abe17bc2f88b36a96f19c422f54b5899e120422154b3893211623d1c5650f464392a58c5090a7152be0e885c9278d52b635f82d2a9531a5ca5454ab8dd613fa3d5c7ab0e8d52a6408829f00de16ca8b6d16d0861529e00c80110145529675282a11cf9528e0958d52a9430064008809ea93f05dc0ce549d8e520d92a4dc65f04e552361dc948ca9330a8c13950e78b92439c0158095094d520608985452901525e030930aa28b084411f50db821208bc8a290daa437073c124810f047d015e04e85c90c261124683854900ae129c0d290e701d2486a93cc1fd24f207e2a4ac31d150d50860ce9421088d411e1d19046a927006c010811c944b135462d45ff8bfe18043028a24a41b081c906862aa923426443e862a95132a249cf548fa1a60a1433984aaa6c34d1c09f4ee39dc64d82a46d0b5102628bc31b8364a6ff1974241800126fe110aa45d38d06561412a44d06d22614f4e12f93d30509521e02394858ce60a12a41c5610ab606e21bcc73106f152060e68d2f047e05c41089196a343183406a91a125950fbe1d583eea8cf016c01781270111445e33587f1106e519c1394fed81820b826b7d1171add3d262c28591091926b61d289ac8af317142bc46d18da20b7a5d9cfed1e920e0c8044bb197622ecc2fd4feba00e0ee47f5547f90aa44e4a35544f8c12513aa3ec28b068d29fe89c88550df229fc3cb5095a12a519600c829aa07f0e6418283f928ca0df4010903ea8f73c3c79b82ad1de14d867308e65058639ba712ce25071a3cea88bd11726c20bc46d3511785ee0bcc6c54d6f9e8a35bc9b04ee39dc60ae488b4ee39dc63aaaa3cc7fd10d151de36892049173064445c54758c0214d431554738c361804934547182fe06c2a37c55b0abe1d4aa36c547089a13ec27e8715008612a2a35c5110a1e163c91854698b5e08fa921c231045e16442c985d90bb6490c2895467832a1112a32c01300220fe418282df0ca319441be47b98cc613543dc5463805e196426a94618906110aa2fc40320c151761e28226a36346c41088b9ca8b71b2487e54598c0a47e2a27c193117150ae4a7941f83a21d9464a50d18c0618aa082c52f21a221ec08250c98e9a170c86452d98b6a4b6210bc21728554e5e2da941ea4b31d9c92c4c738b6e31ca481c1451205438e3699396a1830f1420190c121c60b8232bc03b0cad38f62ad8e3c8f7300ec3dc51ff8a4a47fa988c1d326214b1e0e192c69a63096c698544989761b52942c603250a4f2aa1ec3a126af1cc43a952398b1a21ea5acc20f227204843bf8b58a23f1be4a24462d838e50f22c6c121223e1632082c1050a5e513c31685d10b9a1604117923926ad515e060909ea23f040c88f518fa31e511aa2ac6b50ee92bee9b8804915f6117aa29c52f21a1514629b936aa89f14bc31590d110f551363ba944b8e3e1c5427f4a798d6611c425245d58baa21ba286c52f020a16ec447846510f6143442a8a78a89321ec8a7c12122721e4c3ca85db16a9163689c81210b1a453a6b7c2f51add511e43d862aa88b0fc41eb54438cea1d4a8c1c7790f1937a68c181ea9a7f34fc0998de8a883))))) (q (q (q (ReplayFast.packedGroup 6 0x1904350843f02b205240b084a901fa006414d8435099e2ada21ace83067a36f20c6c6a1087e0a0417780f905c635340c6835702b20584a9d8cd51cda12a41afc2c727390636263828101f20b8c1778d4d21fe36c40bd812502b2335401a805b1c0220fc3db8089058e39920bdc2e306ad04fe331843300ba1aa44498895113242d431f8799106e1ed45178557296a3804222808b0112070c1af8759099216e40c6813f0f821f0c42a817b0a1e174c21a85948d53198c35444978dae03e47339529009a0a041748ea505c6141454393271d9e125c70a8ed507020b8c3d58637807e198c41287a3107a18dc44c86a2892f0ba475293271daa0b8c02682830c822a1c7678505073e3af475a84970f5711f4241826b19bd125e1748ea5052a337c24b86ab0562450c73e44978e52198c21986bf04b6224c31f86830e223b4a14ac663006a0b1ca9386dd08850a0674787ab1d2a198c14a847d01f2397c36b82e317323a7c74884970a0a0a0402880470ce6383466b8b611d320e4c16381e113a12e6617195390cfa125c141804d2a51209601f90e4892f125c1d2803f1c191eae07c8e5f095f0b8c85044a382ee523224bc3a5074e383474f84a321c90a5607c8e5f0dae0b8c8508e950cc60a5474c8673221e2a1c14195291aa201441d384d51c1a3a7c25187a6852b03e472f82e3052a014428283a51d210a5614a8cd701f2397c17190a11d2a120c01a8663092e1b5c70684af2a523544a3184a326861eac74f47cf80ba1a1415982928f57383466b8e8f03f207841c989e289470e9c74f8565094512be8508e950cc6013499385051d3e15948728e9109470e6474688b51d1d125e14a8cd701f2397c36b82e31d363a2ca91804d1d22525485085051d323a541d28483058a383474781f903c22752214c7ab0f9d0a5607c8e5f0dae0b8c62c8e990cb20a5474882e3008e3ab474f8e9b2a46316474c90a10a0a3a541c08399074a3a347068e8f0e5200fc2b288b50f461e9c23f84c71d2e056c96d429581f2397c1718c591d32196402386d717be326433e867f1d3e3a5413595291aa20e641d2952e84d7056493c40f985e60bb474582f71aa210a466b815900862e6436b95332802099c171953b234a0e0407c8005008200f41358edd1c1a0ea41cd80fb01ea3bac746801900421ca414a8ee5294e11f42ba849d0d5606cc44981dd03de42d44098825095e0edc98c8e76852b127ca5340f9a34a0e04133953b05e60bb474582f71aa210a466b815900862e6433286d72a66500417180f91c1a0e6c07d80f5097a02e49c08e99294e528424f84a30942125ca9e81ef0b6613ec41e85e50fee526473b8295079a10642105381a34a0bb417b8d510852335c02182e305e63a2c0ac80f50702099ca9d8665057a09cc3fc88710d5611f4a5340f9a34a0e04133953b05da10a466b82f71aa20bcc74586650dae0b8c0c4953f0ff221c407c8ee5057a550423e93810d4d55060ac804324f3529c07a40f98cca0bb41798e8b05ee35442148cd704ce54ec8d283812a7e1fdc41e815900861b5c07c953d0b9649e2a9ec2ed0852335c33282670dae11f424f84a12a7a3a5c267844281f3010c17180a7294211f424f80f92a7a131c221553f82b2010c1399499057a39dc74c829500ca0a740e880a3094607f29c0c6810d0a450c73b51a585c61b5c21294009b670b8c212442985da0bdc6a882f31d16199436b826705c601d401984292a7a54ec15d91a52a7e383402593811d2e52d4240883d1b661fdc07d80f504e6008425e8391037213ec2b88e9ea703012c0b080fb01ea131c2778021037206c42b185c5088e08048ac883d03a21fdc9bc827307063a328d2c2672a760aec36b84292a7a00cc17682f71aa20bcc745866507024ffc3fb883d296a3a5c0b091a51c021c8c74c51a585c641d626380fa9b6704940a481611b663a5c02d9381296910a636b82ed2a8e550421491a503c23a3a749c177133110a617186d728020bcc17682f71aa2551caa0804f006601d474586652a9209cc3f787f5115e10a474f83a920e910a640981dd2a8a0e6c74687292a86158c0d9802102ea05fc0be80f5293a0d9c77f83b707c610a4749554583ba06d40d8856303023a34aa1c7290e8d550617682f71aa2013c019807505e63a2c33286d705c6551470695432a9209cc3fb87b52a820212aa4c38120ea3bac1c88e8ea0eb013c2b983e7037206d40e59074aa8b0bb417b8d5105e63a2c3329545070254faaa2c04f00660b8caa28272aa8f0aec74755458fee1ed4aa080852a87049402780fb24ee13b46d9812f1d2d550602d8db3078f02dc1e3553f84ce54ec0f0838f0576062403a81f913a154f676e8e6aaa7739941768e8eaa730b8c9a15537907e1edc04555358f6e21c43535529aa523562775ce9f05da3baaa99cb9705da2ee276ecedd05da3a528d2d1a51c193b9674c82ed1dc95006a008ed0a22f225444c91170f6a022aa98c5630e8d54be7068e8d1d1e54b62b288b5110954ae26a856513e954a676882ef1d21549ea0b86aaaa4b0b8c07d52db85c63a6c07d95229d5b0e9c96d4e9b9d360bd41778e8a9d373a6c1738eacaa47354c6b082e91aa15486850857aaa3f11bc4ee928d245a54762279166a347468c898528b8cd611149458270aa3739e473082a519b15466035811ca64b) (ReplayFast.packedGroup 6 0x148c5a04e998a9a2d0274bc75103612dbe2dc8b6e9d2b170c3b2901a9d1b1d44674c5c519d12d967118b65070a0e2479d4e8ba802399a744c7650c46076480d4e85831245022f5c5f10bd616ca741c5bb23e53a06111813d040a48fa736c08322a939ae0af80fa9cd31ba49094e5f8cea195270dc051074a141270cd175032249ba707c67d2879362611e93aa9aff0bf464c47c788ca119c3e34d6d9b1235b41728d7e9c170e9c9674e01835a467a6e1d3cb0b0645ea6d5c5bd253d191632282849acb33cc1558ef29ac70cd480c4d5fa54a234a6adc8d110b649826aac2a31f8135462fb84fa917322e4a3a4d4f81aa51d4836821c99d306b42bd4cdb8312451a65bc75d260d2e660d6950a971f07348cc4b618eba47fa523c5bf22f1275630591aa933316b43b0922e9233291ca3c422d840e12dc83c822c917341b461b48af8a7a13fa449cef107123d9a41dc731208d20de2f286d4902b3a1415e8e5c8f9b0e9c9a147c18f823efc7b782a11e691f063e08f1705523bd23e0c2a3056a3d823d5d15303cd1e8e0e192a88f3f342467d82a119e11d66022923a8d5302dc82146378c0a081c7a745d3806a3802287cf7105723d6a24bcf5d1bca0cf47c344358bb253121afc5bd059b070c82e42958c264ef2140c611117107d6307924c82eb081c0df91a882ab016c2418295011103e61c3949c817b197423f8443282e1a8a002c2e301f202f47338005084902ce2768e18810f146c37f403f809e43e2002c0f905020bbc05e8d4d007e39ac027953b05d2398473382e3016639b40aa812502b2052466a8db105960012018c671248d001602d80871cea07d41a08e7302ea0e0400280311c120e6c4cc8e62833b121416386aa82eb06740ba870d011239bc14ac7b710e21aaa0fac81b10e20d04739819d02ea1c343558e6e82eb12140ba419d858e05d63868e6e810f016c1c0839d0752398c704817703c200c41a0833d1ce639740ba88190f6a1f340428087033a0b1c23e8563296e39ba0bac361076e4e4a0aac0f905020bbc05e8d4d007e39ac0278e6717222e3c17180fb01ea13d4824842107ee39a205ec03f05020ba405e84af1d4e05543928ed882ab0bbc6ad82cd05c60ba475382ef1ab62a1c76d804d1d5a3b7c75f86611c2e0e4c86b82830732190475b872902ee05d467081551d021a1415881f482eb0b1c0ba41f587721a941b28815112905d624286ab1126204c749813f87c6108205ec03f05c6428476540b382c213b407d403f827e00fc14082e901f207d4730953b1cde02cc70481e1017a39748848db102ea1c8c736417580b600d43318481296a04bca6f40bd9c1207841748e61006a198c02e82af0e4639b42409537296902ce01f80f903ea39bc140813f092e0b8c212839b075239d41c082e305d239841778d4d00960f1c6d8805b0166398c394817501f603d405e872300b600d4331843f0dae39b427d8481025e52d4309883f03661edc0ee808682eb012c01a8663024a05847368481296a20ec41f88af0f6e021c0ee9531036502ce01a86630866096c010817501ea05240b08db11cda02cc02d92bd296907d609f803f092e0a0417782951abe07d4166c3a521ad07d6171804d1d5a3ba476180351c3607841c981f5217a3ae20fac5650cc607d214ac13f006a125c331828105de0b8c339879f04d6355c6a1910f03c20e041d383991aca35542b281f484d70b8c54341f582ee1b74a10413f807e125c14082ef05d20b8c09f81f5196e2a1c67241f585c631640238eab1abe3b0c75694d902b23ba41d283991c360b3475c413f807e03e4737828105d21c84730403f892e10fc14082ef05d203e4171813f08fa120c23f803f03ea39846a68cd5052a012c93c41f580a22f2c1d2826b1aa63364754815b01f603d42778019004202840dc81f522b109ae1d28bcb00a2536465b8ce3052a03ec07a84ef004206e40d8818d8b8a456201fc13f090611f414082ef05d203e401f8e09199a350c707804702b20d7a01fc0f9050200fc09f847f1cda0ba43928e60807f04fc23f8483092e0a0417782e9007e063486b8d52831b53643928ce2807f04fc241847d092e0a0417782e905c60e9c01f8eb119d206346b2403f827e120c23e828105de0ba4171803f19ba3a8c6ab818d808e09aa01fc565092e0e6401f813f08fe120c23e866305020bbc0c684351aaa22d436e8446886b013414a82cd19b60d7e05180a7039e451a166c565007e198c17188b520ea111a14ac15902c2338a0c6c565007e04fc23f84830cc60a0417782e90dae354c66c8ea91d42056c45a92db098e111a09fc49705020bbc17480f905c604fc7308d53009a435c7568381074a3ac431b8e0e827f125c140813f031905560ac8065053a0a7c05181d1232904fe21f86d705c604fc0aa804d21ae4c9c1418381074a0e643208357059a1a84331843f0866096c0ac814902c212a40fc835f067a10d414d8059052a33747608e131d6600d4a5a817725790a5614a8e1f19d2078416389d4852b18dc14a8ccc886b382c31b8e8886bf370c31b8daa82ab13fc2a58356827f0b3417786bf05d2096c171843506ae05546a78685067a0cfc69a814f196e00d4159813e82ab055469a83411ac61a6c389891905350556350843f029e055465b84a91aba0d7c6ab443585c603ec171804d0506)) (q (ReplayFast.packedGroup 6 0x3e1228ac0b702961454a8c4d45806a4dfa6a0c53523412a0e2df8a8292ab01044aa492b805e24aa46bc5b511ad136630684d89a7303046c44d3180824a2a68ec5b92a2534263008e22968315845a04b3d85de2cf2223c66b088d340e1c68e9299db052c9954cd3828a4eb2666c5b9281d323625f94dc904b199c4124a8786262a1a589c32116252ece30990c8972b0d3410d4b519072192487e4b4da8c242fa5a0c5a519192cf635f8d3095cb03c49f94ad58c124a724c9c3a500a206c2223c041088d26363028b4c9317081c88d4975839a4d8c83d4971808649da4b3c78324b1259602180bb02b603d24b1c1e10115255e3e6952092ab19ac97a827092971994822492f925e4b9ca6b492f8072134c09580de830b0e741fd8185084524a679b82b31de1249e17982f51a992476a8d879f123a39723cfc2ab05521e7a2bbc6130aed247615a8e7a922f245c48e906305860b04681491d922e33ec7ad82c51ee1245e48b891d05560ab468d491d922e34241598fc0922f0aa415882af1a21143e287891728f60aa41588f188a1f247428782b5057a3d8a48ecef11dda0b0c77b491785420a9c6aa49159ff639641c29016921f347466983851a2924166a38d4b070e351226cc52909b123fe47f8f810676376a47fc339066e381a47ec2f511fa0ce419b8d4091fb35e419d8d3891f73d947ef83431bd923e61c48ad491df23bc74383351ced23be19c83311d3923b616186a491d311f423d48e781e21bac2a58ea10e4e4dc40b648e58b5a53b2471c5b510c923760dc802b039e34ca10fc60b01a2066410f48db8c0a386246cc4b30a4e436a012c017003e028401280f711ee25c448688e1223a25aa46bc193240d191e8de92fe8237081c117402993022624014811b0c8e25d437c8c288c9b51fca2346478c8e3a644c64647932625d474c898b26d621ec42a91390df249fc9be461f813a41da286c2c3057a33b208dc0290235093632e884a823725d408d86030a5e18ac43d89712a0a262208dc8e312ea046c46c85270c0212cc46b820721b5046e30f88dd12ea239408d8cb711b5046e311912f163e0952014c0290c8e2382014c64700520934128801f0c8e0094126811b12ea041c59e8b1f086236ea126c975131214bc48a862b10f644e431185cb039a406c3aa917a811f1ceca16408d8312506a014c64700523a5c47d808d04aa19342da912f11da4a7c47e408d92ea14bc74b88fb254621eca2988e8805323bc323801f0c9a09340128eb912ea3a5c3238017005206cc00f80a1004a023c4aa808d12ae01fc0c982551999023e2de852f122a189c43f916910f6186c00b8029004a007c0e1850d011e243c2a9846510de1d7448b450d9db6070c523896a849b191c4ba89151d2e23bc2de852f0c4e21ec0908017005206cc126801f0142239c0df928f0a1a081c48748e7924e23fc494807f11cd1936323861f11de258c326890491df151c5a0464d91ba005c014801f08fa19344778e970142095403f81b312ca239e0c98ccc8c9b1814447887b2272172c4b38baf22e62474744894a8c8f191c30f864d11de25d400b8029120a3a5c0d98965032610e474c8ea10a96258c210852b1ca11936323861f12ea2d444b185bb0a56241448a862710f621f489c90990c9a252c8b989668c9b172c744864d281a2472326cb1f0bbe07442e58439087a45047f481fe8c8f239c3b288f9163e074400b864d0c8e007c14d83d506d20a1449785df087210f45ca8fe915c923e64ba89151dba2ecc47c887b02423b947654bb39dba24544ba8bb3122e447c3154ee58df2453a765cecb11f9263e0c9933892b314ac5d848e792ea005c0148025003e24544738edd122a25d4908898f12b2071c084920c9dbb3b744924e978872005c01485c30c26456474b8edf8c262c8a76ec9751dba44bc4a9890d13121de43ae891524624df4469888322ea23dc5a8896a91cf2ecc48b808d0eba1de491892d7121e16f45a888e69dbb152c21c8249122a10f44ba8989121a23dc3bc88f910fa4264893878d0dae4f5c27d80cb0c26087476dc19312f123e68ba88f89db31de4a114ed590f644e48b94a7d94fa21f2765c1bf040e4a9a75cc11d234d3ade30291aa9d63062439d8eb09d6b444c3c64b8f84922e3a758d1a31a313a9e95891f49d43152c07894aa9d3f1494259846520c938962a386eb29d5050608381409c4716d4839498f8a563a644c74bb38a563a644874b6596ca388c1c3838b1c49187e4c4861f12ea260447b85bd1766249474f929f12a53a7e311898103b23a2474a85c712d614ac48691eb12f12ece30f88f72996260231bc5bb0a5618da57ecfe11765187e4ba8afd0c3e23844c489810a5e245474dd26b10552bf630f85cb12ea009400f88e112a62c7c74489250236094457e461f8c3e25d25a6d25b250d2b561c78eb2922b180c30889148c3f260430f897116a225ac2dd852b121a3a6c492860315aa496c5a64e9b8c061df42e58e9a969b180c313912510fa254c84c93f722812b56124892523ce262230fc9810c0612cc4868b4d15aa0924975892510f6048430f858b250d2d364c085bb169a25aa56ac5270c061df42e58ad5124a3a6e744895325ae262256ac4b30c064bac43d81210c3e449456a8b1f12a525264a4835b131122b63a388ad0dbd23e69b7862b11f2) (ReplayFast.packedGroup 6 0x3746139391168d052e019855b05c60bcc612846103c6307c610866b090209cc3fb883d0f6a110c06e84c7168e051c07d40b395d600cc15a800b00122fb4130855d0ac209b43fb883d0f6a02cc06e8b4700d602dc015804b16ea0a4c0f0814a852715742b0826100d602dc015804b16ea1a5c0f18c250cca33b428a8c1f166e111433781a18aca30aa06ec05b025a0222059caeb0066002c15a826d0ff222943fb87b500a600245f6855b08fa02cc5ba83a91c32012c61581dd296e307c2408c2103c6309406e8c270a2a185c5a340dd82be19a435d86df098e03dc05b81a081672bac019800b056a09b43fb87b50b4a165c0c481e103fe02cc06e8c1e83c70c8c2788e6a81bb1204610815f04a9001e60782b500122fb40038697181e2c74178826104ce157c2ae8a451cd20ca2003cb1d0072002c60782b505e209b43fb87b5107a429402982670be617c42f785e1184603740038e2316ea078c60f829306c21e9c4aa8c2b08fe0e74610816504a21c6c19485030842068411e841886c3134426a8c210e363092149cc2305e216842cb847d094a09bc3878c2683c700245f680650cbe2c7401c800b056a0bc413687f910e2229413085f30bde15742b08049005603240f1847d04de4e4461341e38092156c90b845f098e19dc612862f0d49001e6118c0f163a0bc401c82670ab62bac0998939010a0004194800708fa120c06f8c1f098e4f0a06ecc23181e014c2d1859701ba2bac0f08b7503bf0ea43ba40dd83ba2c740048bed04c217cc2f7855d0ab6158403280dd03be307c024802b0192053491e89c3093604dc61041df8cbe2c7401c800b056a0bc413687f910e21fdc41e8d31110a11fc6128c210e0a078a06ece2316ea077432f803900160ad4178826d0ff221c43fb90a500a600245f6819321c22d1c0a680dd0092307c2b28c2b073a077c0f1d091184d077e2d185a5044e0f4c11e90de81bb00e400582b505e209b43fb90a521c22d1c0048bed00ca09842ae8561005648f4055847d01ba038c1378137184e308424d8705183e135461241a18bde1684290854e80a70684575805316ea00f4005800917da2bb46138ca11846197c15e8b068343014c5ba800b0b4a165c03a82bb03c207fc4e840b38ab6013ca5b80b308fa052e61081390001022e2d185970ee9014e005855b0ac2010458e8039037206d4022805303ba2bac60f82bb0cd609cc3fb87b512562d1c0458c1f0cd6002c58e8039057609cc3fb883d00122fb461294632212308a045c00b0ab606d40ee85a50b2e15840dc804504022bac15d8053183e19ac0208b1d007209cc3fb87b5214a10944958b470ab60b8c18c8c0f0266021400080070902037c61084411cb1002e1c0838f07220e0c5ba8c2b18261dbc61182bd00822c742b090dd033e307c0058aea8083012ca41400b9ada30943b78c2309060bdc20440098512306c0048381070639545a08c1707e2304a004cc1b0546156c72387f70f6a002433586650cd2197c60f8c251856308c2309371163a2bac01c805d12c60224042847d03c20f9c5ba4009983600241dc8c130abe0edc2b0837f07e2305a004c00b163a391c0458c1f00821fdc3da87ef102642d460d82a3182e00240d08aeb00ba28bc3458c2702962d1c19b81e282972bac60f814b03be078e3868c0e83bf078c0ef919a83c72bac60f85a10b2e308425384810272269a0a5c125029602242408c20834306846078337168e334c0efc23d172d068618b815906ad00262d185a518461a149048a2f0012017c5758b471ca2099464a8c131cee0d82005ce470116307c02087f70fea1f2c3f78813216a306c1518257001614e20cfc55b0ac201141d181b88017305c5cb8075086620f456b855f0aa215847118b7500160fc4749837f18560edc3d385651d12035426881a1033e077c0f1800905264824347868d0b2a211c246882480170a242d185a507aa304c1dc800b02ee21d43d283e300be44045a34e938abe15841f8839d06f93a262ad87a70aca13444e181651841388e2ad8561008a388a29cce470116307c02087f70f6a1fbc4098c1b05460a242ad85a30b4a2bac02e89630a7202145ba81dd182e06d41d4839b18560f546098c111cef0f8c2154e5982a6270a045c7f70f6a022c58e8e590ff221c4151855b1cee2bac9b890b3184539de01c8c1b0546156c2b0805d12c614e40428b7503ba06ca4b1c12712c5396660d82a30092014c5758b7500ba078429c892b12c704cc5a38b971b76303a045c7f910e21fdc3da82a30ab6013c8598c2326e252dc575847d00660174045896303ba38645ba4e479c8e19a432f8c2b0ede308a723d499005a00cc01e8aeb16ea391c5cb4e5587020e0ca1f8c129ca3010c2ae8561016e4f9a723c55b0ac2388e0f981b29c33156c2b093f09c0f2df40f08af89bdb2b9c0f08b7298c32ddc0f08aee8a730a94019838f03c23184a4c44118886104429c4ddb8c2614024d4c4d1135136167e68d8b05de3e1a6b8cd7105e20bd41738f069ae3376c6b882e51b09376e17482f31acd2f9617882f517c936ee11e815104a136261c894e4993b135464e4d6d8cea51ba6aac4d3193d35362db91908a2f18842d085170bf51e4672387911c4e0e4472a440989aa2552203c409080d352e3b390e89a8f35b46a38f0f05ce3bf26a3c2f105d6))) (q (q (ReplayFast.packedGroup 6 0x206c40b8871100252b41698cab0d7218c431a83310cf219546058697085323b4654425780720ad413641a197f230341d38bc480f3014c12b8007015e19cc12d81a105c60a0c02880790e1a10a203cc5970b4a07fc333803b08660e042ad8aef185e30cc5bb81e1073215944ec8c2d02ee22d4a4f88250f9201e43cc44298b2e169433982e3050601440ff8667007610fc21980af01960e042f7855b0bc2128c2b284290732315c70389cb01a6036c5d389c3256a27d2214c5970b4a19cc141805103fe168c53183d50a722fd46f68bf3293e1ca4214453984b614e457a8c6518820174360868b0e5205dc426453984b614e41578b0d15e61b04345872902ee0ee4448881b01f114e62ad89d914a207841dc8af2894719cc14180511716298c25141a180a6068410d831f062a30ca0d0c05304ae14e40d08aef06222be20d0c25700a614e406585e1087e17bc281855b0b4a165c0d081ff0a9e15446178c3f18c254aa2a8c0cb0bc210fc2f785030ab60c4463f952b03c2315a0d0c2570a72032c1d294bf073e31fc333803b000e02bc26a86bf188a1ca40d087bb01be04d43928c76834310cc339825f000e096c44686810341153e5bb831116f914e633985a50b2e0a0c522805103fe002c1b08b7b055e298c5b943618196178421f85ef0a06156c2b289df1516078426a8c628017032c2f0843f0bde140c2ad8b0900162b82029c257087e032c33980070bde156c2f0834905ce0d842818539161213540298283151601442b28ae080a72c2426a80cb0bc210fc2f78503297e014c57045398196001c17383490cce156c2d28597026614e4a5f81ff0a9e0b042a88b870b2b15940f089d88aa30b9c01d80af09aa1afc9ea80de8a9f032c2f0843f0bde140c6318b7b09aa014e2b280528a73032c2f0843f0bde140c2ad8283148a01441608b7b0016318a28ac33117e9128e19f8b7286c3095c12f8009000e0d841738445074a0c7c5bd8ae1058229121b0c2e70aca0d84230c31f04350d860c485970b4a07fc2ad8c5715f2381c16089d884af0d8462c825708c2001a250c33518a1118612f8009062a30cc222c33519050d8612b8c5901961c84195425798b210fc06585ef0ab6178418883a507320c7c2818ca104ae31046278b7917e630b426a8565055229a212bc5a30b4a32841ea80cb0bc210fc2f7850304ae15945bd8b77170e13545b982a90772293a12bc0cb0bc210fc2f785030ab62b0c2ad85a30b4a135461f8c6319420f5460482a907722942029c55b1585001e2ad80071792305c029825718b2521c9b8831d063e0e9c1d28399183e2c746128c2b182a2dd460986672a59095e0038bc9182e022c2af855b0cfa0e9c3a9405380a63052042c4d51a89014e5758c17000e2f242d28597088a2dd40ff81e1010a308c2308257163a013418e836100a63ab44f183931855095e04280071792165c2ad85a104ae494ca0a90c284af095c6078aeb026611840428c23000e2f2460b844516ea07842cb85a503fe0b042d08c1f0956351424184d513c630941c98d6d1855118604280071792305c204c5970b46246a042caeb000e2f2460b844516ea07842cb85a503fe095c60782c104be17bc2af855d0ab617843398409163a021434b89d90caa11841d38c2b0aca307c92990c321421264372850088c32c7460b8007179217bc2f0910f21a60c7c60f8503184a13544eb44458ab6158402883a5037102165f6805d005e095c60781330582305c0f080850f5e11142308c13070a128a230c55f0ac2168c2d2837d288a0dea222c257181e0b0460b800717920e041cc84a3182510260038bc9292a305a1d1c4c724a50d862ad85a10b2e12ac25684ed24a509ce2ad856127f9095e0038bc904ae001c5e482730f9a305a139cc2b04e6001c5e480510b46165c14186730ee909ce60a827316ea16942cb81ff04e62bac0f080071792156c8508c1f0aca276415782c717da298c611429398b21dd2139c0071792095c0038bc90b46165c64c8c5904df19f43ba42578622305a0f1c65f054e43ba0efc47d014d068638c870d166d0026348800880a7156c137400b8aca13545454007982a001c60b40098abe15743369290800f2e5c0038009062e05741ab4009800e014c0058b1d0072068457582bb0012308ca4d87f70f6a077c5ba81e112562d1c5cb8dbb1835077e2d1859703bd00260d08aeb05762c7401c8053001600245f6855b0d2e44245a3805b015a078c49581dd03c22dd49a6829a83c7095c3d787b10fe209cc971863318561e641ce83a9182605dc5ba41a180122fb403281a1057a2d1461141a1800e00245f68aed163a09842f7855b0bc22e5c7118b7503c6308c34b93710e322cdc60f8503184a19bc26a81a114d1078e0048bed15da309c01c800b29361fe443880b38d06197c3524007972e303c15a800b00122fb42ad800701660194711804302ae2dd401e81e305c60bcc07d8c25098e118460f866b04e61fdc41e814b0885078e7118b75007a055c0048bed0086019415a800b0ab609b43fc887103c60a4c6119371148a028c60f83230942255461284cf18410a4e15a86aa83c700245f680650086055c0a5c47d014502ce0038c0f056a002c2ad8aeb029602cc61181e304df11f42418485183e4f8461041e38066002c15a826d0fee1ed40048bed04de) (ReplayFast.packedGroup 6 0x1952045c69701160b041628c5e81171a5c0458b0505862bd2045c009000e190402382830aba15841318065005603041828b530012001c320804705060c14029833b190502160298009000e098c1c0855d0ac22e2c04282270d2e2e141628ae1008e019401580c10115089e0298b8b22862b841628b852212022e19d8b3a810b098c2af855d0ab603e45b882f105720adc5c28ae122121a5c9b88b3b170202b4094866b04ea1fdc85280df088a017e36491ce80a7014c004800700be488c4ce841b18ad017e029805f066e2d3a02fc05f00a600240038c5708362fd434d946520c1017e0298009000e017c62b8bf506c6089a02fc05f00a60024003834905122f5462b82f106c632441b3405f8012001c029855f18ae0c1481f9223044e2d3c19b8bf480a7002400386cf00be0b8c9118053266a0b741f9801916a629c404540538012001c029805f05c617cc2f88085074e0e842099334810b0024003805300be0b8c91182f5085202141d88bf9266a0da443c40858abe40fc11387031811017e0298009000e157c0428305207e0e9c9118227266a168c2d283d50012001c1f183f317fe2d5c5bf8c9b188e0964056805f006e30441dc8177103224fc3d242278b461694250408580a6002400386cf04c6157c2ae80850d36195413c867d2726461499a408580a6002400386cf04c6157c2ae80850caa09e43398227148902165fc82570d22014c0048007010a488c2194085844e002400382630aba1584184827705aa00ac21980610b2e16940ff80cb0bde156c2f08c7b18fe2be47038ba7026602144ca8c7102a6140492942578012095c0034433866e2d4a214c33716ad089e15482c31809014e0298227075a0024003840318d5089e1a48009000e098c02983b5044e032c19784330d36095e4ce8b5301170cdc5fc40538116002400382270836267418682e301f21b3c131834907020e7402984a30a1e10a42d185a507aa001c13186cf00a61cec4ce82570fee1fe485288710a2a02b409490e101be183c29c854f066e2fca29cca4b041a14e22a7c4c70ab60ee460484d51806418433d801114e914e6525877d105e452228acb4316c62d7c33290b28947002400382630d9e157434d914c888b2e1c26a8b80844f002400386cf04c6168c2d29223044e0d8c1d98445094321e41e983f326691116029834906ce0bc4214cb3f066e2f121b1c3f92669089e00480070d9e098c1a483ad076a4cd41b4887900a60d9c1788bd880a7157c2ae929a801300240298363044d0d9e2878a4486c70024029833306c61a6c214883916ad0d8e199833100122ffc5a183f1215a2e4a113c331066631ac5fc945d16a5022e384808a81f300e401b8b7080f313446aa400980a603e45bc8c4505ce00dc16480af00f22f441b187f7214a156c2d08597044e1c3c625813701be131c2698c4f28064f0c00a8049001212b21b1c38104ae3102113c2c9015e0b9c03c8bd1006e0e04624866b04ea1fdc852822701be04dc3878c4a844f134426a8c4f0e0a312a03cc5a30b2e0e9c6208c53044e312403c8774844f00dc2ad92532186131c23e822701be1eec44b87b306c62bcc16081e100010d8e23e855b26e2313416186aa844f04dc0998c4b09362bca029c053066a089a029c0f90942014c222839d066a32c2029c0f909420984164855f0aba156c1b38363073231ec34b867300a62cdc32a8c7124a61b94850436381f20d9c1c0833506c510a62af856107e24c3a1b1c26105ce02bc2af855d18ca2f9c65482570d2e1fbc85b83630d721afc32a866d19550d9e39d85a30b2e45421b1c2d307c6157c2b08c51261e325a113c331181503e61b183e306b2145419a85a30b4a0ccc07c83d3044d03e61b183e301f2099c1ac83ad07661454130833505920d24065836708522ef21b3c33306c60f8c07c826706b20eb41d9851504c20cd4164834901960d9c5b384298d3610a4219c55f0aba4a4a1b3c36307c642b207cc0f9094603e41b3843288530ca42104367a7220ccc59f40f986ce0cd429c836307c602bc12d83330a9e0edc2a883a708522cec5b38b6b006e05dc34d80f9102e2cec2d285970536450c02c81ff15ba1e8416081e111d510a61d383b727222e2c658817701f2206c4388421063e20e465586810d2e19842144617847a093a2a8cc8327222d4a2a7c42b044f2d5c1138c968a730d8c1f1851586b2168c2d283d506620ccc5ff8b4322022e4a1b3c515066a0ccc6329391169d0d8e1b183670a29128e1988bc488670cd45f3436786c62dec1b1835905ce02bc01b817706ce0cd429c8c6486cf05dc01b82e7015e096c1c0836710ea18f431c82d30ffe1e741db8059052d0d8e1ac82e7015e096c1c0843309461fbc12b8363006e05dc29c8d0306ce21d431e8639076e0ee416987ff0f3a016477081a08a73096c2d185a51032205c40082d3066618ec19887a500b229c41ea8b9317fe2d0c11e843086c70e0417380af0866128c3f782570abe15745be8b7104be0e9c1b18817100252b41698b870d720cc433c8b730d3619521b1cb8d0e520e04608836316e60edc11383331675128e85b881305a60ccc31c833106c60d9c1db81771676089c5b94433866a0b9c05783811716320c0bb843317ce095c3f790b710260b4c31c836688670b9c057855f0aba097c1d38cb11a06)) (q (ReplayFast.packedGroup 6 0x206e21d843d0052151440d48278d9e1bfa3f7c0bb0fdd209605d82de9037146491192990a35181e3038d4c903310ec3e48028902b186c48048138a622632400cfb91c720e147d847f5986a30641738b268fe336143f887f505ce369a3facfa30fe30bd41748d808fdf010c07e47cd866e3d623e5c3931ce91f262a2851a879b0f341e2873917e11ed63da89271ce20bc46b047b59cc24fec6a947b382264b02175cd7105d51ec616c8bcf018a08fa3d7c77f059649f48f247a589724dd23d0c7a11c5e3e641c68f8a8f431e8471983851f211e861c983871c590bae17587a105ee3be23d0cd6905da35ea349c7fd0d26143a1c4c7a10f4a38dc1c48fae8f4b0e3c1c18e348f433c3c9bb8e208ef70044722477783e601140d847298cfa4a5238cc349027204b469f46c18d82205473d46c18d823b0c1518e6e8d830a9c1588e648d731ff48a146698cd200f4426469581961a4646287df04391a3e0e794288d1b0dc439c468b8c26543a338c67105760b0478c46719f820adc79b466f820e4712336c6611139199e45086de8caf464ca63463da52e283231dc5c9146118e63758ea101e2152c572832b2186438c6ed4633822605ba13fc77b04fe1e32318c5c3092918be92a81f9039a0942313c87d28e90bae6b88f1b1f120bac6c7460fa64614122f8d1391106370a2cac91907a9086616e9299240a08642fd455d85ee24ba2a8d0490f35153e2a785511f6e0e0c78f455187220e1c786454f9f863c3c1c58fae8a73168c36691668a2b18448b544a3a0de31ca250c3a1259d110e331803b08851166060811c888b111409881391985111666c812f1b6910ce18a90a08853197c15f90448827052498544098b8616ca1f0c6130c510ee6302949104390e8e1068611279234621b3d277001e4c2a1b1c6eb01e214021b0c5b522190b860cd819113dd09de008922484db508c3134195832a287a133c6710cde4562113c6051f05068600980a282ef1814447415582ee00dc85c949c816702cc3ba40f98eea07fc059d4870f21022e30887770bca4264893822123e21e2a042cf5d06863f3a03cc0831a15017e2b094e280a72d548bd400b80f23274652400981660024003805f07e61084059805f0012001c1f982770702002c04280f90116055413687f910e217cc2f885ef0ab616942f08053085e08fc06082e10c861ae45dc8c5b144a131c2698bad08b211f43558bb1044e2ed2029c0b300be002400383f304ee0e04005808501f2022c0aa826d0fee20f485287f5104e014c85682670e3e10ac1c085a30b2e0edc3ba83490ab606841f081dd04aa239c2a6816525020d8c092836086c72d8c56e8b5b28c62d7a1b0c0ad0676037c65584d51945099e004800700be02cc1f990ad04ee014c1a482670ede1c9a133c0b300be002400383f3010a014c215869504cd017e13b83810016021407c808b02aa09b43fc8871114a014c2ad8c93192e017c33286bb18b6131c2698c8b044e4244647405f9926325c644866500bd09de0598009000e1b2418690fd0012001c059827700a62d5c19d8c9684ef0c344cf40b3810a014c004800704c6157c2ae85a10b4609dc364836101660eb4860869f1cbe0ed2059c3610702002c04280f90116055413687f910e2014c64b80b3191d0d86042876f076909de005808501160d24065832f148909d626a8c70844f19c4a594155810a014c004800702aa2f645f3841b06762cfc060833905c22f14324883882ab02145ec808500a600240038be706762cfc5e783f317b9022e17880850012001c5f282e300a62f9ca2d8274810b022c042800b00a600240038155148a0c242ad8c7f190631ec35d86830cb21a9444a885100be1b7c1d18c7082ab16842d182e304b242845be8c7b0cf2089c638803705061a7c0238b5115f22d4c099815484cf099c605833716cd099e19c833b1685096617a8c7e8343319419d8b4e81171024042c00b0012001c042808b060a0e9c62c81a105ea29120d0c5970b4a07fc06582570ab62e1c5848c9f195a1654631408b8196178404285ef04ae140c005855b18fe2df463884d514d215943b78c86810b19cc0048007019617bc2f086c906121c5c85084fd0ddd002e00582a105522f5400582ad05560aa4004800715ea315c1828c5918bd002e0058009000e157c5b9808504ce022c17182f521422fe40d08c09180640fc364867917e6195c5fa408b810a002c06585ef0ab61784045825924a6430c12b8501180a126c1628ae684b3002c0458c09010a099c5b980531816300c33184d500be228441a87a70341022e042800b00a6002400385a10b46089c38a869e810b002c5e282b517e9017e35d84d50dbd002e0298009000e0e042ad8085006e002c04591090d2e017c5f28277056a0adc12c937118c620cc1b087f716ce328c85280ad0252135406f43618ab64dc41c0866510661aec3fc88a50dbe135462e425984b22c3213bd10917ce09d619d8b3e80bf098c2af855d00bd022e005808b056a0ae462f408b97c20b0c5ea400b8116450c00480070116089c13a827715f22c24587830505ea42840058afe84ef09d400480070116089c04285a50b2e0b0462b83052142319c0ff8c6318ba0bd41b04275874e2be41608c5684b30cec56e42578bde156c2f0925321861264280422784c6157c2ae86c90cf2) (q (ReplayFast.packedGroup 6 0x249e76a94749223449c84c93c091d708349ee48ada00e0bcc798426d8c061df413648a98c46507c58f94fa8f5f172c3ba81ff19420f5a1a3c52f0c550b3e1a382cf0f5e0edc0ee8ad102ab22a484c919302a922a643e88cd1b851ebe1a388a9041a2a9410d87af15a122a61a38aa50efa0b8c106860515a20d6c41588cd2326449ca6383eb212e1e341ae86bf0cc222b240bc5e50bea13f2407c06123b91ebe3ae87ae90172f1c1d9446d841a446a1f4c6f50d7619b21b2c87b10fa20a484c8155a24e0552167c80b068e203c1db89ef22ea21f484c820d0c0a08840c5887b07021864568913910521dfc8f2879307d64df41f485890eae1bcc16783650bba205c236480f93de089c54b480b868e2a944f78b1715a10d1e1a38a1e8f5b092489744358dea19b21a3cab1086a2b0c47583468dcf1b84373444b81e649921a3c44b068d1bf62138a8107ae0dd403594cf0535112e3b285cb03a228fc213913715020f5c1b98375299e24021a3c3470b9618144bb8979154a28fc10a94fb15a2270c3ae917307a2234c2dd8883157618ac2a386b70a5e2b248c08c8d13ba112c37e45918dd616421a3c605154a28fc568877922e6233446888d3224e2034441878d0dae0d1c4e1945121a22aec2978ac90a7641a4378810129d2296a1a3cad1039a2a5c1a382490436414c2c8c70106aa3a8407883f3279d0d1e3ae94fd14b6040408983d905160d2c56486f9068e203c405880d0f5a45bc46888a90f2e16442eb851284df19cc13740f98b96426489380f892030a6c8a1800f299123ae5d78ad08e033a848698ae481f3088484b81890e7603e221aca1f156227bc38088eb225e469c12a8113234e040489b917510f621f442a913921322a5c5688ac90ef2227c37c84350f2d23ae4f791d1147d229643e945891270484941470193de1c04552480181d24782380c5bd253e2b42197c4ed065d1bf68b385e30bca4dd48a6868d0ca918ee069821c87cb1df49d842cb85960f922bec09d0c75055610694c70c22346489892cb23aa055228bd3eb11a5135e9dd84d70b024c0a26bd3bb2492135a1e2d0371e860bdc6d242ef854e33ea122c7791d6a44ca11dc06d0b4217ec28b94e082d71bf4a02407382d601cc38e81130e2a1c0c44d847708ea09148d3829b047629244e98a0314ba089c5294245853e08ec5268a4913a6280c52e83db258908ee2878917008e4e32039c24502d601cc11d872105de044c2a2816d063e1c24955851d235a226c2f1859b0ede4c7c0da879111250c7e026948485df058c0ab948705c335bc197821a847709140b58073022620642a282e106aa4da437d82ef04be434c750823b20c20cac0ab80ed275e3f6418f84a9262a06c408887010bc60f142be889310021e840ca83331b5d224e50889e115262a645489407152d08ee039816b048a0b849b486fb05de434c750825f06aa044c40c8545234e1c0418f81570eee011c195931527a64b3ca2f81110bc615f411d87c9951a278454c8dab153508ee40081950f9208ec1ed47c99c560cdc6d642ef86aa044c40c8545065e0c9c4c8815704c6469c44942e185de0b82282c2a71ed50bbe2a283490e4e1bf437d82dd0a0a055c48082ee8a0b0d243f8821a85c3044c2a282e102c61c9c37e86fb22860b7424b42e18a8a0b840ae89010e4e1bf465f82ef85364cf443b855914890b86089854502da1c4428e85e32532086c99f93430a0a4c9402882ef032a2844a0589e0832b0b840ca89c8883b14c49b542ef9a92394c1778e30848b044c2a288b5048a1c4449342458a8a044c03982450b5e1f242fa8819114a17dc56d81d90856090a122c5450226206447588a482d7044c40c85450492073411f82450bee1f240b588a5283e45b20b5c09726c605ac92e891080e7044c03985451032107445289270e2222d2493c171008605ba039c92700e6044c20f91a7049229344e98a5f1b5629721edca4d07b6274a449c701063d0cf64498e2a863f044c0b680ed1fb24c449d940738226107c8d38701049224ac212841d103215140398993063e0c74869816d09fe011c01593151c1604441f885e30afa08ec19e8a8d1532278450892c3152d0cf619e87a0847708ec408c3df07b2279211dca8d07ba2782039c113083e469c380892b084a1074497823b00e51c069c98811113501ce40c85450a1e24e40158bbf08ee1c040398157065124e60768715065124be08988190a8a4c5498680ed27260ca4380850e92571094089841f234e09242a2830507e64c3491393930b3e16c4384850f0eea1cec52489d31406236c52e4901822212e4442433d9202378c19e8f5a92030cc41998dd6883b10741248900924f0d542124901883e044c8d3894f128a25f448488f312024b1248dc5bd23d924064a7894507b623ca20ec01502261514311890102d605c418b841d0b4a16bc3e485e30bea12e4a044901916a044c2a289010e2205ba20ecbab0839240645a815904be098438488ed8a1e24b2475c23f175609142fb842b0f9216b464a48b58226151428e889b0bee51a2452c11300564c4463c8110913b179c20b48959b0e35f2442c00f003203f234fc05d0d0a4bca2cec59b0b3a1a7a43ccfa50676377a40cc43d103121d62f185e7019121461738fa0908f399c74882e51d4920ce21d843d0a3200a2417c36f2155) (ReplayFast.packedGroup 6 0x4b1a1bac5b9176d0a3e3b383751501084e39f83e884071f6c467951483931be429481071909065e0cb821a834b1d144644197832e0a3c4f881d1153225f4520898115a62acc20f86110ef2188c10681c9159e156c2e187650b66118c1019203228201149f181a5173a28c401589c51596084c08384b30cde08fc56285232616184ca18420395a62a643b281c9159e083431187790c2225ec4bf81d1049203e44e288cd23ca4df43c986870eae2b2c37886f304062b1437586130a7a4aac314823d0196409433683a284071d942e1855b041a30dc3eb882915c2080a147c9f103a2290431184270b961d941eb83d306e60a3c5f98900851f1d942ad88c083934adc56a8583160a22ea0cbca99148227c45538ad30c221de41ad91731566233446788d12132449c8b7885b212e1e340cb8a9906b62acc0e68bab20a618448b988cd224e425c3a28acf0e761de4468885b213208544c0897d03922b1414789c514c6486c0858acb0f022d8404e8abc851f0d6c55981cd17561d7406a85cb039a26044be924f228e01140c481a5044a25e42ec94ef1595072610a8c110b2227120cbc745159e1cec10a8ad30eba25ec4bf8249138a065c6088ac4832f1cfc3a18c370db20354104820b043a065c1c6839303920a3c1de4c11930225f414a85751596255455e4c0f9f720bc479848198052044c40c4c0d83460dac8434c0b909a2332604cd0b024e3792046c0d3011a08723c0d3631fa10b4607d86131c790a363c082d107d5072614681c887870d5407893e4839307241e14c058d5a300e21f8bf897c34f640b84bbf897a497a4abc2390b6520ce37384fa8abb20cc5df40e981d22f82056c0ad0ab91e0e70d8956885300cc214444389aa110a346c7830d1925c60a2897097ff053469c4bf98c1634720d5c5c503552fd62a08c8c8f8f10dc3e34bf38c96533a507c4b9141d213e306884e807b00f488b49998ec626625f6c5ab22fd239e1aa88e6931701d46ff47d18c22262a2eacd07075215d22bbc5d50fa106be0d7857697cf0da454049558df225525f2c54717a253aa5f0c54b21511bee37d82d7127d1da6310876928252f7629786f90c992d0e37c8b42868f220c1a34bd1897a341c2248547034a439a5e4c5bb27952f1686c8b72977b47248a04bb19762270a542c73b15092ec645c82ce96f3172c3a881ad17323a340fc8caf16f1085e0e88bb1283e170c8a08b8703fe085c04b809102ae05348cb90d905aa21d406484bd22952ed63b28b970b86259c3ba91b50d5e1c2438a907f0caa0b5c4d8c6d52892178c4d8915a976300a43108e94972f170c3a6945486c7152c1b14b8d8ea2170ca8592470af52e2e2ad911122552e1e04e86b724ae2bd226dc6dd01b615a497285d909b52e1635b8af4835706ac2bb48a58b86184ca1d931f264205f4a6a422d896e08b484c858511492e06a49905896ff170c3a8950284770854311823a934f1be44d34901839a172c4804b6ba8ea353c45c883110fa06242ed843f224e2daa418c0d528ea22e443e85d9106241325bbc5c30ea206b45bb8e8c96f34d643ba4b7797324d6a11dc76504752dd63fe8b738ab62ecc3098b71a0fe53025b5d0ed0af52d8e2a0951e96bf4a34a8e89dc9613151c5844b5b8ec6459c83f92149687149c5a192ec8117022c2fd4a7788a215ea133c75114ee099c24a4975849210ac4ba4b57884e2d563b285c30ab62b9a086c10d00e52d3e37c8d5b26f918962988624968f507c58f8d32968749443154b4180aa12a259fc0d927712cee0e682491c012c9e28d8028963b10fc84e4b0f889e15ea586cd071d6215d2584c6b727a129e62a48a78960f03c408584bd05aa41c24f1c60b13c50236046813a960b44e48bd461b8c3649a257fd14500e528be51783ae933f507c3b285cb12ce1dd435a86af0e421c5432a82d7133d2bd604e854d29d92bce375854b06aa2b9475087270d6e430a577c3f307f20f4a575c7630ec239a2573c8c107ad2b861ac8a4a95bb0bdc6ac4adb8bc21402518c1cd0c464a244bc8a310055140e2f085ef0a0512d63b285cb289910d62968465243214449dd84b508692b5e2b291fa95771d7490f4a8b8d560006978800094d314cc0409344911b1adc4ee48418d6e171c4ee479d81964f5a235c79d111a072423588408fc71f8c46b44e189c203ea11dc23b234d298e08994fc8b2b073431185cb04922e742ca821125a929463b294d2949f1d940e887ae949723041ea4a45839e02441004a3193264f8a517d1c7075923062d987fd297922de30588b7118233322cac1cd0b961d94454914129a22e3c2b081810b2920569be88151199289686c81d106d234ac1ea802b22860b5434e85eb082d27d6090913900a5278e8858c7293bf1e3c2b549d98202046a426d099232621324ebc53501aa2cc21bdd05906f527466f291611f0d02160428de481ef010ca5380f6934f041ca74499f864e0c7c19548698036072c43440bd8d0602f2449c8930fad202e36b880a909b449c426499585763c424c9c5f3047d26360cd92f68a7f044c29f4979a512045c015484da98e530c898428f851e21324b1c6eb0e4d25560838510847708ec2d9493f897e1b5249cc8d3110651d232bc657119924be91c9474925711c437f4587840e15a2259c61d09661be49be88cd0b0e23420f2c3df03c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4207ac2e301e930d62f38d50854b2b841528f10985b0b1c1598f6a9857170c2e390c2984f179482d4c258bce498a611c1cd048d090e12a824298431394875492b8b8e53b4894892a983f09447454c1b9c0e315a609c4b9270d1a166098685200a0a8c7a142ed9e8e0bb47d2441380d6104a60ccc192056121468f4c1988fe12046914c17982e3c8c1c28e26982f0e0c1c78e3e8d0b1a146094c0b981640ca590cb211e8633cc1638f3096432c8415d82bd1a452c8680282bf1a2d1a1615882a71e610bde342865f0d4a4c149c242999bf634f417b8dc8852f0a5c14c8019164130566e482ed1bbd10262ad840898273ddc77982bd1ed530468198f4105ee368a605cf9f05da3d02152c2a51a1530266048d8a97ff04bc6f241f183ee07c42d94be5803200440524bbda18e0f848614bb785c6481242cc62310b11f363e68ddf066237623e6c3330f99021e4ce86cf21c6021a53aca751a4204c4663437f881a1cdc1bf4b2b808e2caa072d07d07a90386070800301c92e7617490248e730e7c39c4b7d80122c925bacb75197a04a46634b75825a04cc69e4b6f8146029c2e593e296c3321c638856516f92cfe59f8d230582401259fc2c50586345a43cc879066a0ccc6fe4b1185e640da582cb0519e60b147a14b0585720adc6914ae19aca0adc1508cfc95bb2ffc7684ad5979e43f484f82151a252a0623e845c81bb120c06e4a75827204b46fc4119824a0462368c26320fe1b424aac15f1da1246603084130a76240a480c301255d230e11e8cd2914b1264863445980d6116206ec0350cba0374445d2f117d1201ea9a94668fa719e418a8c988f0300ec09b84d1214603923b3caa7051629723accac5159e110455e47298e9e29d234ac04326911a460838a1c8d0f265c4f4808113a5195e22a89968c734284a4a84fe877b01fc2df91ef22d20ef2166c2cd14bd183e32b882a8a7f302c41544b39342035451d43fb800a3b4213bc2f11ccd065e7688add1ccd014e54c819700a62b4c3bc819104ee0e8e56280db0d224b9213bc19700a60bec569877916de2b3c2e181dd05c6184c13b8a41049e081c1fd873b2642183c968427780a607740cb82fb03222b4c3bc8b6f159e1a5413b863905c60e8c39d8bcb0d0e1ca21d1c05315a61de45b78acf032e077417d81910c7215d455e85bf09660e8c55388a50a7e109c55947298a960b8c2b984ff0e3a07b496f46958e521a5471347298b860b8c61c8edf0af62b1439492e88d2b09a452e463985c6271412a80d31c2a18e46ac46878d2a232231cc27724690feea80889e85f736cc0cb428797ee23020d2c3fb0fa1014e56981971532014c56280db0ef21b7497288c3100e2974134834b05f503e65888b3880a727c40d28a41040e18440cb82e3084a2a645699163154e07443b280f90fca233402941a595a61de454c8287159e4adc0d285830b6e22ec55e91390f2e1bc429d86f915950a1e4f881cd130225f4143824924e10a1e4f881ab0b8a07340cb82e3084a271406982871ab2188c16892772a0d0a1e4f881ab0b8a065c171842515a62ecc14386870c72341c0f98b088d0f271406986230c2226044be8687118a1f7c88d92cb040a0a5455946878a7a12e49ba8bb31332184c2ad87790c220b8c464878d0e761b5c8ae8775283a4cec390907f28ee156231ccabd03562ecc4e280d30c2617142ad81cd0c4618444c0897d159618e488d821d259608140c48ab316b607fc9f180a28c731f5c42a89548c53060492e461baa021f4228ac0d301b626fa140c1ab17c9065e0cb851505022a622c5cacd20d22afa28ac197043627c45698a99040e162c28a8ace8b172a64569858b1566232c5ac8b5d11760e34464458b8fd62a9c308898112fa081c5da873b119223143ef8bbd040e08a412882210312085a1e0c38d07260f022bbc35501e249121fdc58d0fad0fd61fa83fb07a514563a2950123ad115622a89a5010626f222ac07f00fa2952228d237021e02921ded221148d0a3e1eb828f0ab62dd20cbc197043629041de8455158a2a64569877916de2b3c0c8861103ba14540ec8765251a2b2c2bb89c508a22acc10691310fae186c52e858b0afe0f7c8d4445183b21d942ad85c3111626044be912f084e469ca6a810b02a605341b9802b08a250e22bbc611024a035412a821d225e1f5c559841f041a2e9430d451595322b4c553875d0322080c233d16f0f4629721dec455158a2a641de89c5157a2b4c3bc897b12fe119c553853f1566469c08985148a7f0644308820d14ba0f7c736451595962d3c55e44678b7e06443bc8611258e07a41d1820904161f4c23484672132449c28a821d0f1a1cfc3a18b3e877b2af42df8a9903220774092807f01aa09541de821d083e1f6c897916903d22a9a22ac45515a512ce23184650a7e2b2a22aca990ef22dbc5678bb30b8626044be84550aea112435b85471c4a1d2425284bb210911563758a990ef22dbc5678bb30c2626044be8abd0b7e12cc4e280f10a963a8407486290a02115456584bb22fa11948b3857707462a9a2bbc5c30a96184c37580f10c52188c2ad891906aa15dc20f86388aef109c1eb44b3957a16fc54c8191130225f40ee812500fe09541de841f042a44bc14a8aa7159611941d1c61d03861d741d143e9a2d207a21deccdf0eb238521d1c1e90aee) (ReplayFast.packedGroup 6 0x340c43d887d10fe1cec39e87410312159435086b70bba426489391ef24022bec111918304fe01d406580b1099a12d455b896d0f8e122a0c5c1cd11521d948da939507a9033e0c589f3019e290c8e88a228317180c06792970efa0e044fc89cf1246083475391750b7a21ec43e9285105244e48939183027f198412e40cf86ca27cc2de8a23019e271c6a08ac70b7a3a9c1f5950d15a1033e1b289f3027e288c10685bd1306261c1aa81790efa180c30c83811d4e45d49f683eb250a2b4443d887d019600dc0c4818b1052449ca85878d158e1b5c33086d9019e13345e385dd0aae1d1c455863f0f321a0402c828d15520a441f1829b08562ff2146c1d90eca334c1ea425da3ca0a3412e87570eb64f7a1b2c3d31a720d942de93cb10f644e441586f5142626e41068ea707d622e45d881892a162a8237ac603027e0f4c69c83650b7a4f2c43e9127230621fc8b491ef10f644e4942877d07021d9442285891336286429b807f120e242c33091e50f26164c2c787570eb61aec52384890c7e159486645898b7a4a1439d820d1d4e0fac5d88189163a170c2bd950b0e42431c40543659392265c10688b906ca279494f85b50b7632ba1b2c9c9076e1d9410688f511e2180c2f8942d230621144f487dd0b7621ec1b283d110521cf43ad828d0cd90f4e3be86030c320e046ad85bd250a4f2c39d887b10fa44e4893882b230619841e98a13129a254475393ed07d62a940c485c32a16456c58585e30db213342ee85890aae1e5c3a386f111561ecc31f86f515450f4e301813f1ab616f49e5887d224e460c84c887b227220a41aa81790eca211445a81d90eca325436b83550efa20641e9879326fa1bc450e8545022605ac28e93690bea12fc35a84a30ca90f4e3b281d902f21df4106880b27da0e641e983d5047a2dfc3c98ca30e96430c1a0833509aa379a45ac1d90efa35849be87930de222d450e8ea71591356e3be8603139208346ad89e5225a17c494f8e9b0446460c2da85bb09a632ba6adc9c9076e1d9430185f1108a1f7443d83650aa6356a6b0c7650ab62c742e18751172e1adc38f8a4b17160e6c5c681729ab71df43018619227217743c9937d09621bc43d989ec9aab14bc5604d5395a2354697d8aa89a9b1bfc3934d498e2a143a69dc2e3084134e6171813e8be322ec2f888c48f630b8c3d84d338c0645d40028ed89a63179c8c34d1f8436106c55947b18f62001268ecd2f1032465a657cc8b13dd1d7e20d8ab4896f081c984887d213227543af84b68f5f106c50b475f8312199ea8582ce8c6b06241f5d48927950d7651a91e7142507160e887ae816b08343be8619045a5164942887b10fa0d940908829195e06640c7928707d6531c05a949d038a474a10fc5b50aa608343be86030c3247e4942887b10fa21fc1ae87411052177484c91270c6a1d7c1f580b5043e1e3423586669a27172c0d6878307651cae2da872a9a07172c67dc77519f31cec9424ced84c64ae44594ce98c064412669c1d916fd331e43e87dc96ff156c2e188c08a87457c2a185e316fd0d76106877d10f621f44149127298e0a348a4878d06ba19b2661c26504be0eca659c911059d2c763a886308e972c7416744a38e9648ca112c0cb01e208942518ac4986f081c75b4b1d841a3ada539c5c314e61a2a405c77d041a18148ba887b10fa20a484c912722624b2c68c878d0312032c39d880a8fbb45d49e585bb13d114ce2478b1d03cd050e1068c3701aa14cc3eb87dd10521f0c1f5814306664c5a2aac1ad0b8a33a48ae843f10622ab221bc4370aaa1772658c1ad0b8a33a48ae843f277e2ab256bc07f15ae291a657c5530c122122656c5370a6a2ada313c9110c4d29de2e08a769957244443e4b0f8b822c3a2eec77d041a17721bdd1a706f51e3e30684410b6e1d143c7856699531d940e883d4994b083c50b4b0b958e20ac55040e5992a2c2c0724ca38efe0faa149c3a70525327e0d18cf88f5716e40c987ab043932762dc819303cd326e0e3928e9127086c5118a43138e081c44987d08f5f29441ce87ae992f168428c4c93900213fa581cb0301fe292a648c207146d2d3e3bf8b4e991f020c55c4c8d99b23aac15f8e60991727ac2ea89e8991327943f589ce990f0e6c1e94c858c1a4462641c131026e32ca63dc1351a7531e64888aa098d728f437c8a4298cf12149d2842898c306fc2de920e8187047c84f80c30a31189630086249833306463045258a4a14c42938ab898c70514a4b4c61a0623484241902898bf318462f8c6298cb0b9c6d14b2783a6451221dc43b087a2c9a630cc611a79318e6f2812b1f9131866c581311b450dde009837698bf04dc0948df898bb2f6461982f116492df65be8c3298b70aa415690048a4b2af42928aca98af0f8c1be4ae1a94a399a152c2a515c23d7256fc14718ad27461838ade90f321e44e84c5780d608f49d44b3f967e3f2c7dc82c71a152c165828f111a160afc7e54bff847a515a53aca7517fe342a629c6730506003c028920117dd311e6238cde98a31a6c84a49378c82190c49b829a989f093c7684c09808e019459594af01450b7617182dc96eb2dd46044c4d8b625062625c15725dd204e2dd881297ff2ffc7e445d38906549c2e94c4982ba3b42623cd59024e36e23e6c06321f5125e3e68496988b011c9674c4182ae)) (q (ReplayFast.packedGroup 6 0x2b1c5cc8ad120a221f444390990f8a08740c4925500ea086c5ca94f3011a14bc29b81010b150a464c4898529f50a3603b89f3051a271c09d841b043601dc51180d322ea189c148887d131e0b3a146c07713e60a3456882918ea2156c09d8077144616f420d821b1312261410a862322ea21f443f891123de2b1c14a86130baa2ecc5668b5b05222afa146c077027627cc511841b0436033e0c9860322ea21f484c86ad224e24448df8ac7019e1e3209dc07701f702d455a407780ee04ec1468b790492106c5cc80fb04361d442e186030be2460c36b8d130f060d5c1fc82ea851b04ec89b807706a20be412a841b043644dc2e186230c060a348ba8d3310fa100489382d123061b5c3c183570f690d4609d913705f204ec20d821b226e01dc14685bd22ea21f443f891123de04ec89b821500ee188c40c929f0ea2156c4a78aa10baa2ecc3098295153e2d6c55182918a561194539428d93ca106c10d8779253e16ec2f892e5191504ee03b8751016a285c09d89bb0aaa279c2de8435016a01dc50b813b13761d442aa89e722ea21f489382550b86188c3018765163a0a3466988450e420e645298b8b123904ee03b80b51676279c2de8435016a01dc50b8b3b13ce45d443e912708420d543a886230c061d9458e828d19a6211438f839b0732294c3e08aab287614c455640cf8dae083a03bc0cf00ee0eec20d821b052204ec50f4291a26e16d414884690c06414443e912723061b5c44387c5213221ec89c87790b6a33a439d841b0436172c0e680d3043a062492a835107e20f441d9875505250d460e6841b0436034c10e818924aa01d489b85cb0c8e3a0408085230a6e02341a48351149a1d743cb86f10e4e1adc52a44698b6a44dc94f89b88777033c03b8779016a2ac44dd85b5279633a443e887f0e76449c8f783bb086b4a7c54e43bb8b6a172c3018765092a211435087090e3e2aac52985370102123c8ec848d08822abc2318353155901de06780b504aa0eec89b807705f30f4c4e440778836086c03b813b9386189c16740778836086c89b87790c06154c2da905119d221ec43e887f110e1cf484c8805224e45a43e291830db6001416483f320a64bfc0de85b10202488c03b8193043a079c06988450cad01de3bc8ce90c0618644cb88f111ea274c4f280d322360d443ae8ed7043a0be4104820b027621bc34480770cd10eee12a860313ce257c4ad8ab1142e10844dd88d7032645d4171873d1a9e21ec43e887f155a215484c86ad224e45a437589d5043a2fe48c18205019610fc27f853d0a8e2abc5558ad7265210d2067c0b50c06033c0e685cb04922e3c8a3924f29ce0e6c1d2846908360904a7e8a6304360fcc4b8814f1a3a22546a3942b12e625a41dd923088d325744b094fa819f02d40678a17139244dc1e9c5bd05234a7c50940cf816a033c20d821b052227bc1678cab22e90a4620d821b226e414443e891105220d762da9137253e2a82148c60320a221f489391830dae1ab484c85b5041e09b694f89e4841f064c5fc821d087e1e72067c60313ce2ac4210819322ea21f484c86ad224e08745fc918309aa10fc7508aac816b09b406782911486083c51180b5138e09440688b791aa502d61488a2304da290c06780b526ba06b45cc8aa9170e2b1c0e38813157d02d613682911486288c1078983130e033c5688d510b6a0edc0ee8381016909b606785cb0522288c4c28989041a46c44e3826d15a22e6445c8ac684db0a440678a230b9626244c291b1138e03445548983130e34e410fc20d13ae16d41f59285031e1cf410f40d1841a260c4c386030c321d949ae8ad10aa616d44eb8d030d421adc52f8abf111e14dc040887b10fa21fc59885dd213247bc06680d1044209b4741848d031e1af423487a88523180c148835d252e27e21aec0cf039a34e410d8291121a24240bc877d0c0653ec4cd835d07a6284c74d929f0a6e14d42da8a191436175450f43d38b961d949ae8a1f0b6a41449428d0310fe1a8435b91ef1406286438f80810a6e2c0c247848d03e615942318b8303e10d76484890d29f6266c2e581cd16f2539c9279147143e06a41d4839b0b6a062c509875d23d214dc29785351432287450d897920d10a4614891e7019e0f4c1288b79147e16d482883eb10f6062489c914110560d721e9c0cf0522479c69c821b07a60d7429f929f074a16ec5c38a3887a7180c30c81d10eca4d7451f85530b6a41441e9928507d6340c43d81890aca1adc2ee9255147212c4384871f00ea05348fd851d14790f4e2e581d10eca4504901919915f6062451c8ea1237628ea148c0cf039a083469c821b0b96097414880b106ca2ec40d68b9929ee2ddc746875103fe330c53b8b0f0d1e178c2f287550872126c8b3899915d60f442bf820d0efa0f8c301861908562e044598ced02021b543788797119a23444699099224e212440688830446460c86884cd27322a84a7489be86cb1adc2da90511a0621ec3aa91b68163172c10680b117323a34863853f137222e455040b1841a180c30c8bb10e56154c828928507d621ec43e887f0e7a1d040c485652272177484c912723de07fc4158223230609fc03a89b9129a2a7c05884cd0a6e1f1c2444291839a09245c78b79228e1cac31a425d8b960834301861911521d949ae8bb10aa616d4828928507d6) (ReplayFast.packedGroup 6 0x10ec98a443598b2314a212caed12310bee00282fa81bb0b1406e44218cb22fa220fc7850df5106e2e38a78838b0d240e24401828a1a521d8c00507610ed600283b4875f00141d743ad800a0eb21ffc00508490fde002841e879b00146b64041800a01021ddc00523190ece30084d6875323740d8423b83b208ea1d3c5a316b50e9632189b0874704d44d440b3870202ca1cec005165d0e6e0d58bd0873318045a14357800a28ba1a8c1d1168d0b46a0f859485271584434429185661a7a146c5a90a71099e124948084071d8c5f941db8c22446a0e2c2890f3d06962da85bd1395062e41480b482f31cac124820d039a18148fc887d2132336c110413b91d61d2a05ac77f2275029e43d887d22724264a8891e2811b482c4154005811a0014569408d800a04ec553808d14821fac510408d814e001405a8d1f05c6108409d8aa71442172c4be8981236227140698611039a0b8c1a69173119a234484c912712221f0c046821d212e2b14080810703121cec3238acb03fe0fc425c853d0766146c2d682928277001405a8d1f05c6029c3bc817914820b8c0bc8005084226040c58251027628842c38ac48277062c3b281d115de34ac2e5813b0752125438a81da8277152c9ae941f0b9648045c380970275062e0e8876506d20f542e5914124060ea40328b45092905e689b8420816b029c1f180b5085e069400281c4816b05e41f180a7000a073421080b508562a9c51089c503160c4429f418b8b9614fc1d281ff14ba1d9c65391b2816b073431181a5031608f451087650b961de405a83110e4a1c844268495119a0ea41ce937d2402292c1ea8acb2286050e2f79374816b27149ae87650b9629741a780b5157a02040a18ac50406292c2d9839b073a495c24a8afb16de03cca2542038b4217bc5a58521020e2b2a0c5d14124060ea41cd818a82f3029c1f1800502f210bc0d281c5954e07148b289fc838b08348b18a40834b07443b28c87038905e62e5881912fa46c205ac7650d6e171c8da839d074e292c61d8bcd057a30ba053c0a7000a2882053c005034a347c4f880b502f22b3c1338aa70ea2271412a89f10eca2c748da872114ba1154053834f19b105e610689f112f625fc308861d0aa622dc39e89d50fae1f6c3f091390bba219c4638bf9230609fc264866d0eb6479205ac1a5000a086c0bc89f11a3e0d541018acf0ea2170c1338aa70eca02d458e8b97236a2904127871f1716232c0b981891719099e68f882b08ce233a101c005034a347c10689f10436513c4ea8a410fae02d489c882b154d06963bc800505c627c42108203138a099c0d28a4084cf034c4c0897d226e2a9c0e1828d159e1d44133428d8f5601f452e420385c6108400289f1130225f43bc82031482093c103862d0ad22a9c562854b289e2b3c2e18b1d0c2606bc39087150c7224c4074907d1ac1080e4f882030e761d4445b8ace840726044be877904062b3c133c5c304ce091456242678c22036c97284db118a10fc3ef9508848b170c2ad82150c46184c5d98b5b0d1a1dd43578b72840727c43bc8193074627c40c99137154e1d743089173040623344339099224e03eea7f820e816b083400289f1016a03ec39d8751044b2ca456740fb8eca05e44f891b5157a03ec56785c3163a29745c58083044a2b1413385e303b21c2438f8b030f661492112c76503b20d54078943b257e08f464340fb832627544f187db158a219c6018ea0816b1d940ec835502f208344f886110ef2358456785b90326277c39d91b5157a089405a8acb102a4df456288cd180a3a8205ac5450c6501de37583c30aee152c2284005816a01dc0028a430ebe2ad4511821b01f6091414689c704a21f445bc909922422b42146c207051a2b440d68b99170e2b1c55f86dd01b64f74298884e851b4a8455442458b96288c695821b131226140e8876526ba2bbc5689051112608b443e81891222440c900861f158e025c0b2813b82ae05348cb8875177d03ee07d800500ee290c51189f30836086c301930910fa244425b8ac681f703ec002c13b0836086c002813b051a180c5d78291142644f41228a1f0dba2e6450d42918ef2180c9ae8a1f0b6a17c467491830e761b5c36e81db14350a3609d800500ee27e43bc8603052228fc2da8ce90e760a32148cb991d1a28ec21f84da851b27e430185b520a221f48938911230628ec36b81db253e28d20edc5cb03a20da43b28495226a0f5457786b50e120fdca2483cc807f13d401f400580ee180c002828d13f227240ed899a851b0a3420d821b000a01dc301829122ea21f484c891105a212dc3e889be85a3268451d80d3043a06240c986668523265c4e78c890c361f443b2873b213246d4663428d816a01dc0028603146e279c4dd81dba4724c22002c77900ee180c09d841b0436093c1468909121a27e44e48b01261216f4509887d19d20da43b291270e76460c36e800514360fcc577854b14f64dcc0ed81d516a21254400872102dd0a3603b813b049e0a3420d821b22ea21f448890990d5a180c89391830dae0a441678d33103610041ff826325320b4417ccbaf14750b462a584b7052a184c2ea8a3912b228f2148cc37041e28ea146cbaf139d04ee05a8d3b02761ebc10d413b80ee02d45d78a3680ef0a3409d841b00ee288c14889c70b96086c06981cd0c4e))) (q (q (ReplayFast.packedGroup 6 0x425c1f58d4101b21d2a0d3c5db03b504fe29b83bc81ff1afc84982d281b7353c06d883081f7066c30281bb22ad036e21f90c481b31cec0c4943b1525003600680790c0a036c09f81a70b7a45d443d887d10fe215489c909922d203fc0f492b711b6227c3bc8aa50e76176406c8aa301f629fc55040fb8aea2a7c37c850a81b3064484c81e9043a032c44f820904161d0c39f92b7154a449c3bc878d129e25444a68953042a044c2a28295154231e406c86d904360d540b680751bd20704a0880fa834f04fc03c800d01b6085430288f311ee27cc4f287790eba238c4f781a713da0a544f5929f22e617c48968585119e234c84b878d22de220c1e090d109a608720d3c13f13e61de447189ef001a279447b88f300f2036c31181a713d2070c65b89ea83872c242ba8449012602643a4841b1789069e4f9800d13ca1d743029230827f01e400687c881b7036c09f85bd22ea089c43f83e9153904fe4f989e506b6279a06dc9e115362a3458b8a8e80f711bc0d3921c801b076403c8623038600348d3912f0202044c0a6815100f645d443e909910f6215406d8acd06ea227c56885d90eca4dec52f8b7f25a62afa06dd17510fa426443d88550eca036c1cc86f906ea0b3c20484630a26176444f40db8eca06443028375159229645bf83df25a6323c48d407ba2ea21ec89c885515362a5437c946b073214ac5498a910df245d443d91390ef21e5c3aa8b090d6e171c3f18a96801b01e40e180db22ea21f484c887b2272181409f82270322257c4ad88db0ef2227c39f87430416082452983df117e246c2c981c100f61e5c00686f30dee224209fc0790386036c8ba887d224e21ec89c88290b7a18144a38a8f0ef233a43c6820d1d4e04fa0e1c0790c0a27844f981af234e44bc0808113029a27b437c83990c9a27ac29589e90ef2238c58489ee835f27cc4f3877f00f227841db88e302a904362a281af0b5e074c08641af822634bc57f41a78b8e476a07fca9b03d22aa207dd1bf0f25036e54d8227156901e607f807904aa44bc0d3917510fe45a406d8aa9138e0d7c52f40db81fe01e412a81a71b5644bc4dc80fb154a036c526807d069e119a07dd17510fe45a443d913911ae064c39d917b0eaa164c52391b5153d01e603c835501fe44dc0d3917510fe45a443d88550b7a188c40c81af0ab6170c9cf820f038636ac4c28a5f01f60f7456381eb0c4a01d455f854d0d6e4b242568acd08c6149c86a936d2495083e2e18751103244dc89c894f1552036c3bc8a7f1546044c3c986f10f66226c2f184c108ee540a0d7c5bd041e4a7c0d7420fa2ea21f4356887b15522a943bc819317f210fc7508aa114fe46ec5518841153d06be56881930faa297a0d3c0ff226e27940d3899713e61d740d789ef0ea24a7c2dd917b12724d9a0d7c5b501fe44dc13641a780f203fc47988f7041e03ec4f5913713ca27cc47b88f3253e32dc2dd89ed13d2044c2a291ad17ea1adc49580930a8503ee2e187510ab608543118b0728762ecc30981af01f6069c1d3847910b1083e07f913713ca27bc2da929f13e503fe10780ff048a2a742de929f1569091603c82450b861d448ba887d224e21ec89c85bd000a18143be93ed07d61e340c4950b0af62c2c36b80cb0c32134c266843d174a31d412a81690a9a448a122c005041a45d443e9127213221ec41486050c321df49f68ea70f1a1d2c5d884c709aa13341aa843d07ca494c63740ff841e09144b081d90eca32548ba887f23de188c1658ab10ab61d442e18b1d172e46d435086af0e121c7c5558a531716292c041836d01fe3a0c32a8537155e12fc3d989ba8597083c1228ab50eca45d443f916910fa1ab443d91390b7a01e430288d70326477c39d843f236a2aac8dd8aad1d4226eca7c8a46848b01e4106876522ea21f4893887b105216f4302877d27da34641f580cb0e761e340c491b50dae0ec49fa85888447133421e420f841e27944f389f30efa0834302808d1d3617c489685b50b7634643c6822313de1cec2699366841f27cc3b289e70efa083430285f1225a346442282210e761f740c4887b266e0ec209dc81911c103ee3a8855b0c262ecc1d3868d16e1033e213848a80f301e410d813b22ea21f4067875101f626144c48911048a2b1a07dd17510fa16f4488929f01b71d4489b8953129e091455040cf827645d443e821b1966086c09d917510fe45a42de8079226e036c55480cf059a271a06dc193043645d443e9099226e087406d835d0436064c8ba887d2132087406991bf224e1ab443d91390c0a44cc07d89b8827701e489b82150436181447988f713e627943ae877922e62334469912725ca425c4f5873b254a27bc14a9367246227b205ac34b28f901e610d80b522ea21ec40f80790276294c54e87a3156904ee8ba887d213221ec89c8605041a23ac09d82212a1a2c2a03cc21b016a45d443d8829000a188c0ec8765041e156c2e18b1d14961c841ac82cb14a60d2c3a88a530b861d948da8b8b00f22aaa107d17510fa449c35690990c0a04ec55a8ab1276e4b948c18aad0dae1ec41078254816b086c30289e713e602d4416927b29e9122e10a8005245511a6002864304f21ba44c84467a0964d1c23344518e761142233c5352689119639d818908a30d641d8443d8c22177217bc2a705ed0e6e21e839a8877) (ReplayFast.packedGroup 6 0x5dc4dc875d02a905de31182150c262ecc1d385cb039a109c14740fb816a00342e581cd0c46181489780fb0ab605044e089b90ef22b643ae89bf02ab48c44de8079031d05060e6927081f72a941678cb71591034609d89bb1562070c4ba40b5801a02d4124898d136d02d604685b5016200340e68bab020234a489785b50ef24adc4db8a95151a1be49be8cb714922344549880d0b2202d410d40b1a56e2a3a03dc0fb00f600340468ab51a5626240588115157e05dc9a380d0822b172c35b92c901360254015811509824872068c08d156a44dc0068d2b000a2afc29b814102a902c600685cb0c0a2b34068852f15a218ac3a881e5110e1f1405841558a6e2aa452f825d05162b1c955853d27263dd20a0c989039a040408b8115005606a492a943514bd034682888870f8a2b34297814101a22afa0a0c52f20a2221c3e2887d0d5a00342e581cd01621cec96c818924aa297c03a814081631adc2978605236a16b452f80b10282035403a9415158d034652f8081028101ee00685cb039a188c302807b0ab606b45bb87511d1a53dc5cc81e500f2495458787550ec20ed421c90a10bc61794734849b22ce266406882d70daa1bc43ca88d3110651d46aa862a81a302340068aad155e51d44408cb080f7034489b807b154a249c167407b8c0a04343bc9137001a073431185b520a24a7c43d887f110e25344a88aa3227247bc3e2815522f61e4c3aa858f0eae1d6c37886f300f64aac54f8aa10a6e3424220825d0e82212c2434155a26e254c69581cd0202045c08a802b03524954526807501360d3c9ed8a9e81a30234558800d011a25842da929f153a18140868aaf01a21d946069051110e1f1443e91270b9607343118155033201ec55581bb0e3e1c24529942704ba2ab20ddd441092906664b081cd0202045c08a802b035250dc92a41558eca258429181af0a6e14d42f085a10abe17bc5558aad28da283c290922d236a19ec11e8115169904360838bdc81f7003404680cd0c0a271c4dd9137137245cc47081cd11a6220c6af89c3035a2ddc3a88e8d1732079492a8b0f137e126c315852713322702066c5cb103246c2058c52f069e041c9b0408d801a0334046942b048a06b41dd408d82aa03ec066808d0162083400681cd0c4622e4086855b0b9201e40ed818f15420d6c563418f8a8e184c224857507361d244194155811a003405880cd039a1d9494691b50e76083445c8605161a45245608347118904365868a9281f7033404680b1041a00340d68d070d6e2c743a883b106b222e4563860f1541033608680fb041203ec046800d01621adc086820d0c0a18643be88b903762ec40c4818f0332154c2da9051250a340c43d887d10fe1cec3a0873d0eaa20a421b9099224e0ec423692cb0f1a09fc1ac80cd0dbe0fb41b288a104b611ac55440fb81620434106800d176216d435b87651a050236086800d011a270c07d89b903d21d440d689c707620d6430740fb821a0034058820d039a18143b2928d236a271c4e0873b108a1dfc9428b0d117615fca3989be811b043430285b501f626e404689c681f716d405886b7001a17243b28cfa8163003408680b101f605540f485c50c0a082c2dd817710f621f489c909922ae062410688b9161633e48ae420b953e0b2c54841e9936e26e41ad89c682ab03ec0f4876502aa083405888b9021a181429b8177215e083a0aac3b7001a158c0ee8155157d07a600680fb0b8a02c408683e3039a26dc4de87650b760fdc94283eb0e76062405981fe81f702c4086820b021a08345d8821f0e5602c407d81e91a822a4a0f4c0b101f62a4429b8765098e02c4086820d03d2083a10fc0b1021a26dc07d89c28163003405881e5835a1d447468b99218e0ed2058c0b10e560434302821f23f221ec89c8b0b1a82079210fc26d0162087a12ec34f14d1087e3958d41001a097456340d1981a07342e5914724061d940d48a3081631cac30291f910fa4264086887b227203440f2846d098e0b3c0588aa91306261c10f40b1821a00340e680b081a30034136825d01a109b6086800d04ba271a0bcc005089504360068b8f001a09240bc8b3b021a00a40e69363038609b473b907a85970d6c55f426da85609164a2835b130905e60bc800c841f0f8c1fb86050c5621f4893800d0b9607340ff8075041e091439d8d18848b50ec0598a92841f1814315887d21320834110887f23de00343958bb103362a449428d030aca250a104c20d0c0a06ec5d885b503360822105c20d0c0a1cac10480fb1761082654d808d151907ae132825f075d07a60c481bb8c0a08840dd8bb083cb271c41589b883b725244a941c3839a0924697862306a22c7c16841c191de3aba09fc00f00360ea206cc6231802264c9cf40798ec644fa006c13f00f200340e085bd032245d443f916903d226e40e188db0e76353c06c41c386ea2a920e0c13f13e6279403c835b13ce0854006899711ee23cc4c689ef0382353c4f5829513da14bc0e141c180f200344c689ef132e06240e081c39daa43420e0c5370a6a27a468389ea835f14dc2978aab29e22aba09fc00d04aa44bc03c813f032245d4113887f137645a40f28a52827f003412a912f035d0366550868b0aea10fc09f8a9e80f301e454d87c900f200344db8255225e2784547917510fa449c84c85bd0c0a)) (q (ReplayFast.packedGroup 6 0x30cc1728bd88b0f0564865458586d20eba2bfc4750a3d0ee61dc8efb1e160e1c77e457ba0663d041798fc88ad33b4473382f31d4903be3b2848b07ad005e00b80ee86a3005c1a84559802e52e22abc0172659045600b8114831f005c0c74555802e33b2072c01701c9154e00b86d08a87005c42c4281802e0a0229fc01717c114e600b8bb48a57005c5124521802e2baa282c017133d0e9e00b83a689b7005c40044d7802e1b9a266c01722cd0a3600b828c8993005c6a544c5802e39a2133c01704cd130600b8998896f005c8be44b5802e2fb2258c01729b50a5600b8294891f005c7ec448b802e41f2243c01721b111e600b914c88db005c8cb446b802e41fa233c0171165118e00b86548057005c0154451802e152c309855b235d112e15f8e648883110415e850488833bcc1588f30887b3d0c5888fca8873005c649443794e21c9a1edc81107b501a600b85ab0b4a01a486c908d00550e563fe83d480f701ec1ca838f0f950e5676383951cc904f621b88f9027910de7088e130706382203dc07b1c3d0f961278ee2814f0f9452e8a5b014e295220dc67526ad0f961f28a5c87db280c1ec8a1287d30ad41608cea87cb0b3c5c48a2a87bb27dc506911514150ef62e5877487770eec6ce838b1b250eee1c183911b2d0ee61dc8f9907063e421dcc39107163e2a1d9c31321410ea697c83f1210d0e6e1cd83a91fce0e3480e43a987360e4c1c290008737396c72183871c990e5e2b8861484cb3c9c7a983871e6905d63b2842a804f25f41cb88f30b7a251412f8027002a099448481b1001a0644490824f1c1238441c18174872f25f4a158909001a26143f5892081b31cec06c432784c6097c9c792df043504fe19385590435028636683a4805317949804025802e098c95c401d803a02440fc8017003204fa00fc1c71025005e4c48981002e20644928baf1219005e4c088e107520ecc4b58537073601fc1cb8017003e0284014825319c614f401243b3805210e442043a9801a24321cdc8f7072f00a43108b1f121a254c4c0800d124a081c8b1898886571fc4195821a865b0cb499f821a86ef12ec36384fa86eb1d3c13783b486db1534a1c436b8a6241521b2c60323ed0d7e9be885f24850d76297810d0b9e1734337858f24510d6e249849d0b650d564be800d12110d4613192cc868f262c69690f519e90cbe006805285a719243b484c480f701ec70942d187163992077c55b0c2603bc9e642cd915a3ee2165cd6f0e0e1562147c54b12c509fe17d89cc84db180c3bc85f10f11096e31e8a00831b184c0c6424d8e92259a0d4c1a90a1d09162b081d506d6292a10fc103020e27ea107c5cf0c59082e246824d091108261da8181075d080e2288d1883d3467425c852083b70ddc32241c3941628a450a81af1399068664681a119aa0b1473741bb89d60cba0d7c7a3104645ca0d4cca71511068664682b9056e33920cdc67317e106660d685c50ea205de1da81770761063e9fc92dc82ef0e7ca90414189f626d427e413d9cc60e14732413b87d62a1494240db85ea3f2206cc5bd19d1034653e9174816b006c0d040b1800a20ba046c3ef188a07e203dc3911c1101e6101829a801b00344c28078801b01ec05a800d011a172403c80b104be09846838b090d6e07cc360892c80f702d4046807b001a01e446f87ad14c602744a78973196e2c244b740b580f225dc828887d0d5a16d4302807904ca097c3bc886506ae2512058c08b12dd0236006807912d216ec04640a7833646ea046d29f285501ee046895d00f301ec00685cb011a02c40538ab513122a6c10a898d15a2022c563829500f22b32045c60516d501e62ad8989001a172c0e686230c0a14bc083862b10f6221c42a87c501162afc35b8079031e02d4563408b8c0a14bc315887b10aa21f4083855b011a2ad410a86231d3e4dec56385d90962184c04540b581aa04f403a83b2814f02c403d80b501a2036409d800d01f608542e581cd02820a5405386b716c5029e3bc80a70b764a7c67480db1541029e3028a9f156e1d74a3a80d5014d05562dd929e828310e44a9929f0b7622344b5413b801a0b3ca3a80d50a6a21ec43e83b92272449c0c4942d0e7604ec8b98aa48277109c52740d98ac616d400685cb039a263494f8a8d234e1d9437e40d1816a02c403d800d0c0a034406c80fb0c0a03640868779005200343028aa3253e45cc2f885bb11a61e3455c88830dae51d41408ac081b3043456440d18c0a04344c68a94816b02c403d800d0b9602340e686230c0a25845478779131a04345588aaf0ab602d454e929f0b762aac35b928d13ba2fd403c876123f902d62ad808d001a172c0e686230c0a1d9420488bd035e118c555862b0b7621fc4438ce923de1f1439d8a73155a097452940b180f600342e5808d039a181409d80b1156a271c54d8249038653f4531814114be03645548101159a2b441ec828b0336238c3a285d725b2215c9bd886d157e207404e839725a609a49f740b1827601ec00685cb011a073430280b50162034410a8a6313861de414a89bf01f626e43ae917b119a234c893888323064b9436b821b083e10744de86b716bd03ee0e6862316ad02c6046800d0b6a02c453192b7136d02d609d807b001a172c04681cd0c46181405a80d101f609244e089c30ef21be42ad8b49137e) (q (ReplayFast.packedGroup 6 0x1b5c1368e291fad09b6136871b1ef909b6186833106723ea43828faa842f11fc32e8780803f10ec002821728861cbc00f85cf061a118418c83f7042a106421383cd0e76001438a8771065e06a45028a0d190a27fa10bc4610b860c642e7843b079a007c00280270e92131410b86af03520cbc39d86d7141a09b450a8c8515890e2651189c907a6288219eca23143628846148a1c842f0764a6a842707ed007e38d801f07ed0716098812b1971049e0978126827b34fc09c8c7a803f069400f824f08c204f200fc43b079a118418c8005004e007c0e881c50a42172c5c3821714962fdc05341c584a2450200fc4610892173c23083230632071404e8ca71a92007a0e2c1a5071205b492b8c01038a2e1400f41c5838a0fa419e4449834a094409e443b834a11845b2401f94ba280c5158a4d14ae007c52a40a7834a029c50142d19d8e0b44759429f98260a7a071c03b0f4e159441f87bf01c610e61678ace878740541c18ff8874f3e9c5968fac82533aa46ae81291b790d8e50e8acd147a1fac551435b834a2e2416742e9a1864f5c2ff4225a88a0f520d2c005034a2a62108c67b15f651bc1ad41e18c12425a0e9c193199a41bc31d41a5800a2a6c0e9800d175e06920e9c005142106960028a32824f1c6469f81271b1901de03b854b03a64fbc078816d0aee0924336867f0db6097c31181a517ca430c05284b70c26019c1b184bb0387133420441a583a6173c07893ef0cda434c002832b00ee152c0b68577049219fc21f862308921274249849f0d1e1bc40f082d501d217842fe82110e76021c2ca81a5001a2acc11289f0834b070c0d291f910f621f489c86ad255a159c513421184be1b3c2c441e180ee152c0e993ef01e205b433684490126173c002832b0cfe1b6c12f802b08a608420e9c54b03c212bc0e982e91dfe2c4c61a42e983c212bc38e93d683a70784257854b04be075c0e9871d0871078603b83c3074e07848d3939283c30f0c381854b00ee0f0c1d3869b228605c412f86db07fe18e421d823702da049431184c70e122cfc37b82e918663f247e58d0b1f72174c2428a8b03c23f1c3668e3885d30ba437346f784be131c0038f9f1f4234147c985d3090a2a2c0f08f9d1c621b3627a867f1856187c36685888dcf37ec1998fa2887710ec7cd8fc521122e721d3c07707fe0f0c24b860f0e060e9a1e1c54b00ee0f0c36dc04d008e05b21e1c6fd05060dde339872680ef042c1bb85cf03da01dc1e1823d02a213e437d43c380ee0ddc27c85cf0cf2152c33491c2874f12bc9eb437786ee12bc2a58377022613fc0a486e704d619043218d4c86ef042c087825f0cda015401580770c26430c33f80f127de434c0028453065608468da86db0d9e133203bc25f0c461bdc00985610422074c37e837727de0d8c33680f10bea12ec869867f000a0cac7f680b11a5608f403b83c3074e0d6a1bbc6f700261bf410885610226152c31184af050613fc1bb86410ce605246a646fd8cf20a0c2e746f78216043c2a5825f0056136c02a84ff0e3a152c12f810f09b6042c0158055008e19b427f81ed0c4e00140b98147047a1bda37dc3ff0def3f146cf82e71f35114e1d58e0f210d114632e8483052104460028ac5159e2a64569878f1579005e30984530a8a12e408893750c4211ac228801727d1161e1578f5c82ef170c3a8817685c70b8c2c346f585c620921a8c2e32679086e1a8821a851f0a3c10d42cb85c60b2a0ccc2e3033115662ac821a82f305e410d436386c6086a0bbc2e302ed06ee0dd821a831f063c10d40cf85c6033a01fc2e3007d11a6234821a80ef01dc10d46ef85c6432a376c2e318a11bae1718936886b0b8c21a46e985c61fba373c2e313650a5e17182968dcb0b8c56a44e185c61382371c2e32469154e1718552883f107c10d45778aee086a1e1c3c3043514fe29f821a842f085c10d45398a72086a295c52b04351486290821a8a0b141410d46db95e6086a0f6c2e303d91b66380821a8dab0b8c44245918b22086a2a8c2e30aa11b4617192ba84330b8c10c46bd85c625c21b3c2e306cd1a7e1718b508d2b0b8c4b2468f91ce086a262c4c504351a36712821a8d130b8c887466f85c6516a336cea104350f1e17183c68cd30b8c64c466785c630e232bc2e328ed195617192988c9b2b9410d464585c6222231fc2e325c1123e247821a8c7b0b8c62c459985c6166231cc2e3266918d617192228c670b8c93b462d85c62f7a313c2e3266518961718bce8c3f0b8c5e5461d85c61e6a307c2e3197d1806171909a8be30b8c43942db85c60b6a2eec2e321011766372821a86430c8410d4315862a086a18cc31904350c46188821a86470c8c10d431d863a086a183c30704350c2e185821a86270c4c10d4317862e086a18dc31b043503ce079821a861b0c3410d43098612086a182c30504350bf617e821a86030c0410d42d785ae086a17fc2ff043503ae075821a85070b8c14142d985c60b622eac6e30435173e375821a8b9b0b8c37740fd85c603f216fc2e305bd0ca6194821a8b731bb410d45a98dd2086a13dc27b043509e613c821a864b0c9410d43ff85c60ffa073c0e7043503b6076821a85ab0b5410d420391962d645ae81891176080a2cac1d9278d03c6078821a839314a40e4858f0cdd162e804802a8b1313343ba42e5800e) (ReplayFast.packedGroup 6 0xeee9af813e877300d4228428fa7de0a3a138c26104e10ea62ea841e85d70bac1944325a5be0c920f5c1eb004d0e2e7a4853287070304372435f82121be41af437b8bca22721bbc4af0dfa13fa1b9d2df0e3a0cb21a8c38100a50c8e86983510c4e13fa18cc6f50c02190c57b430d88aa1a1a179cbd918fe0bcc6194265809e03d20e2c061004904a609481c51a6a04dc6da41c58262528a09ec4451d5236f40968ce2816b419c05a855c824f049c13e8265038a3312093c12702790c2e6928d0b05e633ca13bcea504ee3562169c67906ed0a860068a0284e302dc035802a84db121c20b426584ca1c6413e42658e32320a125c369075908ee0e887650b962b9a0cec765077902f6553800d142502b64e2800d133500e601f868a803f08ec00f80bd00062bf418583b9062e153c1988eef0666371c7318adf1e49007e0018afd003e032c01c83b9065202b4794824b1e5a2bf400f8f2b1e5e2d949f7819d0e4a09920cec6830cc2134c5fd88a1112e0cfc0ce86a31dde33bc23e939484972bf400f80cb00721c4419440ad80062bf400f80390772032c19480ad0e1a3cb2056c341067e371c8848eee8073000c57e8f2507e60fda001c003017a2bf411d801f1b120e0c1c88b6500723edc17f83b9015a37bc1c183911d7636ec7f740ad87220e0c00f8d8900723edc1c18391015a0af439083d2815b02b41a08ffb0e26400a01cc0390cca0ad4136824b02663aec1d38d1484db199415a8039024a092a001cafd04760e0c1c88b65062e0c2c2a783b9000609b41998def028e3aea136c6a9066637ba001cafd04760fdc57e84c7003e362418583b90d7e0c5c2a782b50cca0f8c36f80ff1142000c3f9894a84770ffc57e422184420e441c18c5484432fac1c38bd2817b0eec05e41b798d20e2c5eb419f824221ec3f4885b25d6160486a4185840e181495981a4811b415c3f29099030a1f9c8b7875d038e067c0d290570fca42640c2875d0fce45bc0e3820707822084046419f834a0f041ec808c830b081c3088220811b0f745158a4d0fd6297a020c3f7000a172c0e881a90eca0694112804124ea4504046804529060614460404184a24fbc08581d10eca2bbc00285cb035209440cf804115e20be20d4c3ef188a07fa020c1d1044a2bbc085819f03fe0ca402088c0833f058c0ab8328811b0ff41f883730e621d940e883f5044a2bbc2e58005004e49d48a0808d29a201940228571033e1d3401581a90bd20c3418b8a6d019106a62fd87fd0986118a0d0cbaf13e506165c88ba307062e7a085c01f04e200140c2810b0836170c1e6871508c20c640d482f8830b042c002826d003e09c420d85c305420f3438a846106320c341f282f88217042c00f82710e620014013826d098a106c15083cd0e2a173c23083190c46001401385c30e620fdc1bd8101030a4de4010801303060ea42a187fd08ea524c0a68877065e0f0a0c2c62303b22d52085c5d5003e09c43988005004e09b40db84c50836170c1508185079a1c542e78461063220ec0c093a30ae20684311837b03b208ec2fd810b05a50686002830d05f2093c0d8804503410c360e883d7050e0be2138c01f0b9e0c3419186d707ee0efc13843c3940a282c5068399140d0efe002832f1446288450d86030ef2460c45d88c5227229fc4419173143a284c603837300e651d44cd427184da1c542308319034a09c417cca0314ba28ac5d78a5e85ef1cdc3c34271877e09c416182bd1e2509c679982b91f75029623e80a484db007c1f883f6836f0ff43c340bd9ad60e1c6ba401f8e06007a01dc47f0076197417b401f836e007c2e7830d08c20c8c0d2826d1ace0ee478488b11e0200ec38d87151e0602f4782426d88c20c8c0db83c31ae6007c2e78f2d034a3ce41c38f5711623d34136830d000a1c6c38a8f511eaa09c4268832f05f60be456343c3866a09b21d3c1f304a90bde268841084e3085c78083351e9909b60db801f0b9e11841918319034a35a438d87150e063c5c78c8f1d0a9e22c478a803b017b134405e41b7834a11840db830d07720c642a78323077609b419a801f000a197c15c93850ff221c435085a90b9e009c2908775077a46d417b86a50b861f64340894105360e9a0dbc26d003e173c1868319034a22c40db871b0e0609c41e18383201e3e5419a8fbc87873ecc7f983351f1909c632f82710ff221c435586a508fe1a0c1e143a78e361c0c7bf8d7907d23dea0dbc005003e0f3413686a108c20c6428786a117ee30740db844884db007c2308319000a09b438a83a708760f345fb81b7089219c468d82b51a2111262e788b10b52175401380452286192c34e94432712070c9a8871b094910ee0d283d31e960e2c7f243a78e2a0e9c0d2843b07160c647ee830d1f5a0cd4381904088771c5418683191f6a3e3c19a87031ff90f4e1c183911ffd0e9e38a801f0b9e0c341918319034a22c41e983831f6a3e3c1d38705066a3ff21e9cfc1201a366c7cb83e920261c146b143a79fee36547f883e91f690a860138520836f009c03781b70ffa230439684c4836f006c007856d0b9606da136c715063206941368fb507063f02136c1a504da3da41c18f7084db09b400f85a90b9e0c340d282a107a60fa41988f8f07160e9a1f4c137007219ac12543d3861a0c8c6c1833f0e0636a2136c7150632))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc1fc82eb07e20014013801d0c46489c2d98903094e01b40ff8181009600aa00ec3f707e20ffc0028027034a00dc07680e701e20074625814703fe060431482f90aba14e414380730f820bec292836314764844563401d804e00748a38181091d00de128803704020f345b740df87fe001401385ab0306037c0e681d1039e52a42ac848f05f2094407b891c81bf060c002802721e6144c03d81d7091d01ee0d2825500f5029e0bf85fa806f06941288bc317220e445d1402d806e00140168773290e521402881ff03a2076c1f883ff03f20734128800f17de06f43b790d321760c4418e810b034a1c7ca1c944b024e029c08081110e560ba48fc887d224e01cc907837480e70fb47b68a12805b06dc00294850026004400790d307fe0c4418e810b060a521c35a80270ee61db4016824f0c461c7c38494390d5e01cc0b68b3708f6255a016c76f000a434ca428051217606dc092802d07fe0c74182810b034a037c7098e8f1aae3b1475f8ec7015e038a06fc0df032a387a06fc3931a86383470e8e17015e135406f87bb106a433a0dbc255000a521402890d307fe0c740858305290e06943b7871f28720c341fb846119ae339c67083e31679049e0b6812708e9028622281b7014100de002803700a252120dbc3a5127e0a4c0dc40a1a90651c405081b4806f0fdc1ff83e30ede0c4418e810b060a0014a4381a5036e0e6c3d080af295a1ffc40190b7106a429401b8221199e393c71b802f0266433c06f8e49098e134c4528e4a84430694085839b060a1e8418e81b7015e0c440029487098608841c390cf21a63902110c90f005e04cc06f84c709a6135448a88a51cad00de0d283050f420c740db80af02160e6c00287b9006e0e4c1c290d31fe900de0d2831d036e00dc085839b060a1e840578311000a521c110890f1f86404409980df098e134c4528914844300140d2838d21a63f8a0dbc4ab1209007e11081b68007093c168801f000639d2289c1a5049e01ea0dbc1b7188514361458a1281c7135407144fd867637ea00fc391070e007a261c4c307260e147db44c39c760e1c71a44ab8956365c1c28d9c89570e4c1c68d92894f030405b82ea818b0314847449d84be098c09f4475938a266c4e380ad175e2682230ccbb196a0e4c66043ad808e2d0206bc51501ad09d613a83ad0785114e392871d1821035e4cd80d7143511461598e5c85db0bb481d4449a4aa16c41de44458bc620da221c3af078510ce66a82c71cdd0a861508a5c87ab32b453543759486092c51f433385620b1c6754275982e402a139cd0b0b0e3ee2137c2570775096642d851284af1b3c361813e84971d140f0424780c200aa02fc5cb0eca0dd40e89255283e0da41258ca9008e19a4032852a800f001c2ad805f000a199c18e810b04ae19fc2af85a30b2e533202fc2590ede001c25780070ab616842cb826f095a494c12f856100be091c2ac80950891017e12c80070cfe157c2ad87530756017c137c259000e126c2d2826f075641dc003855b08a2494a137c0070ac24374003855b24a6152424d85a520ee112202fc00b0ab6494c2f785e108660c4c280400780be001c1d582598b4646d2004cb2504b230ca003c05f0b4a001c83b85970b42129c137800518662e9c0b48254800f09bc02f8005000e1f4c6194007801219f4334826f00be002433e800508fa31c46198c7f062635fc3318b25000e135422186bf107a228c36f426f80be0014139826f000e09d412f8e5108c109d602f8349001509be02f834904de002a139c0090b2e16843b784aa801309cc00484450b42165c543831309560564a92427380be09cc0028c3284e7002402f800516c209cc13a815f174d09d612f85610b42165c25384a50c7a091a139c05f000a097c2ad85a10b2e270c13984a718ee39440988b5284e7156c4e1826f069a001c02f800504be16842cb832104f20ccc2618b531ca212aa137c44517c5091e049848e8013017c00585970b42127402f80090fa6002e0028b7c8013017c22280050ab6091c561826f166600240058725187d09be13a8b24848f017c0028b6083f70324015405f8b2e017c02385a304de0a1202fc3d504e6017c23a81fb02160c1400384530b2e1684255867328dd07ee2cb85a109561dbc139805f03f6091a1eac5970b421a24255405f8b2e1684255876f04e6169483b805f048f156c5b08c1b13dd017e2cb85a1095619cc1398285001e06942cb85a1094e12ac2f985a30b4a41dc127825502a6091c02f84fd07b62d141ea44fd8ab606545bd405f87e2017a261c70b0d622cda24ec4ab0e46129a229cb1517722eb426a845288eb16842cb8475150e0c4c31684aa88eb01342d08597291e16842cb9487094a056c2229525063a4f14003825f1ca230cc18e846186662d4a22ac007164a0b9c61944538ab62c545d68bc116da02bc07144458a8e1112228c549089309545d344458bde16842f0859709f613f425384a50c7a0c8221dcbd717aa17ea20fcc0f1b3108261fe820903022bf41e1401f803e3c8220dcf9f18ca3f22208c2c70a190ff61da83f58f220f0a1f9cc151bf50fa681b8d25058e401a1f2c6c90cf217321eec6550cae340416c43d9824a03d21e9c4f12a490f36021804b03f10f0e54d8a99142200345d78a3281df518407743c183d616221dfd48b0649) (ReplayFast.packedGroup 6 0x29e001861f003a0c9436486750b9a19bc95f404b8006094413b401d800626d430f8ae905ca06e405381db0c9e19d42e6804b0ed61dc49b2801d02fa00ac26d80b701ae075c8788647084e073498c849682fb000c30f82e515d21cec0be8181072a1a4c207843114ba180c00689ff2232283200ec64f0c9600720edc64f0c9619d40dc85cd09f2012c87b904902fe00ac3b58771003b4e6c00e41b98d8a1b841cb8550814f000c4da861f0cea173427382e509f22ba438a804b03b6118c23c872f0e92029c0dc41db84c223b20ebc2510361074e0018ece836f000c1fd41b58ede002a0d8c003108d069e0e787cd03fd035e3a8873b01ae06d4001825108ea034c6ac9525098e10e40d38a410c362b4a0d3d0510b6a21f46749099034d035e00181b12a4a1d443b5873b01ae14540068475164a2b3c5628ad303c2074c36e88c513e2137442981cd157a1364a788aca81af000ca9280d708ea288450d86dd0a6a369c38d8da2836306c43a8873b036b28845118a1f0ef233420d8c4c70ea21cec006843915a6078445d88c522721f7c23a80d3001a2b4c9658ab3226e45cc05e41978006065a0d5c00315fa110a01cc003007205ec0bb813f00160686307872682ef000c0bd82e08073000c291803908a60b8201cc725007100fe00185688073000c09f80bb0dc60ff200dc0031d15002e00186b703d6002c13583fd04120624025871f0eda1dcc3908b19027e0bcc05d802b0f9a0c2c00d93f103720b2c30e80cd00720c6400b85fd14ba28ac116825a8073000c1d7813f08063cf200dc0030d5e1ad405d855304d60ff402581eb041200ac01f83c315fa006c20580390c3900fe05d83af0c3a1a2c309803f08160f72005c00b00061ad400982830d1201441d883690341002e35a817705061a240058051076105de00180138e420b82005c6b503d61abc141868900260144181817703561c840d0837f0016102c1b884630da617ec38f84af09fe18520d5c0030e420caa0d0c7210341069600195288343000c2cc832a8117022c67b81a105de33c20d0c2bf12510656761844b19b9063625b8baa830b06c40c681b88307010c05b824682a3093c03b8254822300cc633410b8946118a07fc4ed009e18fa07dc42f079e1cc463e837881db0dbc015408581da23f404240ed91fe23ea070c0e102e1038e6d288511f9502be0018ea480833b4475282f51ab1007638a8703276a135a00bc2cd05822652002c3b507ea000e1fb804100060ffc05780e3002e0074002824f01da3b8c18290d307de311448b87710ed62c8c2ef85e50bce156c5bf939f07960f2420c404187fe042c05780e3002e007400283f707c6093c0da82f91dc60c7418290d301f5000e1ff80af01c6005c00e80ff07ee042c0028513000643cc02040ff87ee00148698305063a042c0d283e3049e03fc0da81111d8a355c7478b3d1d7d044631883da81ff0f8c00290d3060a0c7408590bb01f7093c07f8e0d01f6350a07fc195034903ee70e8b3d1c2d03b652e8a0301f628aa057c0ed015d03ee0c289d281db069400b80e305f20f7c4e789c9034209fa057c3ff05fe0c5c08580e3002e007439293ef04a63b141fb824f07c6355c7618e8f1d82196405784d301fd038e00b801d07ee0ffc08580e303b21d9489791a7044a09540a98151021e10da071c005065e0e22046d3b70f25022e67b82bd066501061fc8328802f005c002832f01c5005e1ff801d0082038c1ff810b07ee0014013801d002e11d402985cb01f60d8c310808d01da022c2ad81111475023631085cb000a014c23a83ff02160fdc01381a5040e2e2445c8bb10ab605540468ac70223184c0d58bb3052a14f4a0e84c10bf2121c25a93a081f7001402983ff034a03ec0888a3502ab2ebc55441118c0a14bc315887d224e21ec89c81210222248c48f8a4301161d743ca88c90426460a088c207193503ee002805301da07d41ad40ed800a014c0d280ed01f5005e07181a506a2038c1ff86110222081c1fb8005004e00740d28b89030605541b18baf15a22aa455f8017038e204c56341838b964fbc002809d15ea16bc2d085a708e64c6496989db14bd05565d78aa90c6e2afa088c0e307fe042c0028027003a06945208a350c22263451f8a4302220d8c3ae9231196e28e41408a3a822315f40aa8a3880f301ac2e5807881f7069451c83750a6e21749b540ed947e0dd43a288c5110621ac95193970a5e10fc4ee8a3c81c7288c00e80e313f20ffc0208a130ef244cc467916f0eba06948278a02808301040ce40e394461de451083ff07ee0014071824114c6164450e8ad91435038e51183f701c602f405683f7042a288c5108005004e06948b988cd11a6449c441824b143e288c301810d28ea287414a8a1a81c71de4510819d0e7633a42da80fb143d038631a872681bf01743fd87ce8143463c2e8820e80f7272400689f080e70a843b3800d0a1900de01b820d192100de65289f8805b198c26a86df214e038200dc0190036194416f401f8032006c9a5837c8007000c0d2401d805a1ad40028027034a1dbc3b9876d0e121c5439086b70d5e0fdc1ff846b003a2d9400f926708c6086c050804b05d500761fb86af0d6e1c8438a87090e3e1db43b9876f005a1ad4002802707f20fc459b82eb01be0074879851300f6414c0a39226803b)) (q (ReplayFast.packedGroup 6 0x4092095c08900022692088c00315be2ffc19540df80061c947e680df01c30cd47d140df8006038406f8f7881c3000c01780470e4a3f340008c7f1902019459591c10b920cec6fd802503961ae206fc0030686409456e8dfa8113000c06f802f01c2022417e8fa28113000c04440e1800205ea044c089068237ea06fc003011200d46fd40898006022469280df03d63f3206fc72100060fa4044c02f01121bc400080b700c2011c0518c630a764bba044c003005e000463f8c8101be000c017808900060004023934900c2028c2e48c7f19023f34195802503961ae47bc82a9200d037e41c8c0918010226000817b05fa022202cc3391f9900be00180591f9a00bc00180dd9da236ec81240899ef201ae19f8fa280bb013c319405980060d24170802f03ae000c8128adf1da100be0018dfb005e00d619d8fcc805f000c0178dfb000205ec001830101bd00be0018f4505c20cb4017803180060172017c00304c637ec6d386f1000240cc0958509006234940179037007640b40249007057a02d44d5402f800600c46928dfb194200ba018c0031bf640cc6d380310cbe1a0c15f8485100d00ce0dc902c805f0d0c7bc401384d60c1a000c0030002004c01a8d25005e40b40198059206612040358fcd168a12a404481491b4e134455b40898006004c019806b1f9a29c481d829b0c9200bc02c8b45206e40b481981251bf6142401d8da7068224047d1406b80b200cc0098b45069210da02cc003005e40b401a8d250e3e40dc392870f1f9a40ec06e8dfb02a63b42019c003005e40b401a8d25002601ac6fd80330e3e40dc392870f01c23f32019c003006a004c03580331f9a40cc6fd8071005e349402c87092076226c284816714b101660018d25205a40cc240903709520b1452a4033800600d4692802f205a40cc240801300d637ec03887210e2212a481d889b0a122ae2017c003006a34940098001024a00bc0be903700b24fbc1d9814902c23d146fd903300660afc32f805b090a02243db88710d4e1a0436a829a80b305f40098059036a10da02cc003006a05f47e6802f00260004092805900d601c40378dfb03b6000c69290371f9a0b14640903303723d1409f81a1022106e6863925311ca2eea0dac00312aa00ba0bec013168a000c3908fcd0e1240ec009806b09f9059e00182c1200d037e1a08fa2805f000c01a801301be00bc81b8721221205b206fc00300021534863805d8e4a0b82017c0030d42004c0178dfb27221c9c9f784af0d3e0cb2017c003006a349481984851b4e00bc00981250202016c0b693ef095e3d1419682bf0cbe1bb4044888b207500d6001801300020494032803502c605649f7814f15da2d140b3829b194e194c6d38dfb207640dc81986410a1219a419685f105b644bc01d902d08ba02740be4035800600d40b28ed0806b00d40098065168a1c9a01acaed0027000c7bc80131a4a00d40dc8fcc806b000c7bc80131a4a053c6fd8711068640ea009c00300260aac1598fcd00631c8481b40138006000401a805d08fa037c81690c7002640dc24290330e4a255417040138006000486380310025037e00181250772120481b871f206500d60018035006600bc8168f451b4e2f8c1d98fa306623f3202ec00300ba049404487b710e206d481b83b903c60a4406f902d1e8a196c02a903d09423faa0dac721000606d47e641dd80063b420edc33b0e1e40ea0dcc3371bf6053476841b58e120ce481d40e181ba40ea000c0030a9606e4326800101c23f3409f81a10e1206d40a38ed0836b000c27e903a81c3000c6248001800603840ed8d2503723d142a59033024a0b843888721207640dc3418485057e197c0be86a703ba0002070c00303723d140ed8d2501c20b843909037057e0a82070c0030372076c326854b036a3f3409f80e1028e37ec0d08709067640ea0dac00303b634940dc8f450a9640cc38881490e4240ec9558dfb206e142415f8a6f001a281a070c0030c9a152c09f81b501c1076e00181db02c63b420edc0030372310417041b983ea076c0dc41f5800601dc263812503ea3494257902d27ae09ac0be903703ba0fa46a241f58006011c2a58c4106ed076e00180770cda076c0fa903726e2184ca7b817c83eb000c03b81db27de3f34078832b0cda152c350872703ea37ec19b8aed1ef107d603080c1024605f42be8bbc83b7000c9f78fcd01e2369c2a59033024a349495f802f03d6076c81b8727090a4e447bc80df076e10c481241db80061c2488481da83d7000c15582c51ef2442481b41b9800606e436c41dba076075e19c8f788373152c191417d8006313a053c3e30c71012e0019340803b000c30f801d064a1b2433a85cd18ba24ec38d804b08fa0f9c40b81b90006187c00e83250d920b74001861f003a0c9436486750b9a03043bd80a7257e035a025c0030c3e007419286c90e3619d42e68c5d1276012c1f3881702fa06e62b8821882fb000c025801d0c3e1c549aa841f014e104452a40a78006187c00e83250e3605f433781ed02de07cc9a7404b800606e4053817d003a187c38a9355083e104402541b98006187c00e83250d921c6c33a85cd18ba24ec2b98571102e0862025c61f003a1cec0c480a70096297400688a7141105f6001861f003a0e9c13b40a78006187c00e83250d92029c04e934f05b9) (q (ReplayFast.packedGroup 6 0x5415080b902ee05fc2368017061505de09f8177081609d20bbc13f0bda17cc2f383dc81eb08541ee40e9803602e41324023895e006c01180b9009e03d4390802302b20f2415040238e3a05dc00d401581d21c7412f826301d200540118261003617dc17784ed0e421c441e382e30a3a0bb4045893282ef1c9461240e987ee13dc193401d849e00fa00dc01b095e00742a584eb02ed007600d84af003a03a40bd87210e3a0dcc32a850105421784309826904861bac0cb808a84d30a8491b85f10115090e150871d095e1c841cd83f506e61c440bd8125098e035c22f847d04860f0c134800105fe196434186a311322184a588299029e1a7c045424385421c840bd8243013a0f22121c2a106e6098c38e838d0e420e6c388817b04860a1c16c82cb032e0a5c045419782c6065a165c76506d2122c52542878c920a8400c829b0795090e13182dd176e13349a7827506d20dc414b926d08c503a61c882e1076e138a00ec01b184e1c7400e40d78b8e462200ec01b184e12bc1928645081a007200dc4f509ee0a1c06b80e9095e090c0ae85dd00350a4e130939f09162302121c5dd027d035e25784f7009e0b2c27b8039050e013c84180d70ae603d401c8021016e0fe412182750ea2101421140d789ee0a1c01c872f0cf6035c3a9428789ee0a1c1b782f302f60a1c149836f8ab6001c861429389ee0bcc0ae8292850f13dc27284f50bf60c0c3338385050e0c0c3338385009e0dbc841838688831a8499882a0887b145c9be4439944600345694437813a0372216c91705410d7e23c84948007000c12cc4a901b908263b584cd0cfe082207cc35f0bb604241af8b3901f2175c3f4858f04b1107e25c927301b9106e28782a088331c6c00142439846090a20bd0e301bd037655e8a1901ba28e45d78abe86b30d6452842f9a262346423294c685430a8417c4415848e0774240832e8823120c1b143ff8086011c17043e787ce0bd438f827705c21534863832f156e120c0ee816500810f9e17084c709a60ffc98d80da8727286c0068ac481b7036c000428782ba0a1a176c39307ce1424176440f8396068c0ff43ff89aa0bd4197401d84ea00740d5427f841e0524158827e87fb2c4c0db400380063062042c0030109005e00180168083000c02043fb800611521fcc003183d038e00180e287ef000c24e42098006082213ac00304e909be001826e85e7000c17943f58006114a1f9c003083509ce001827287e3000c3fa42578006095a02fc00300bd0fb600186848533000c14c42ed80060bb21f4c00314e90c2e001830a87cf000c605437b80060dea136c00304d90dce001837287b7000c61643cf800615ea1e6c0030c990f2e00184408793000c59043c5800610f2193c003064d0b3600182cc8597000c16543bf80062b820ddc0030375063e001818e8777000c62d43b98006317a1dbc00318b90ed60018b3e8767000c58243af80062dd21d3c003188d0e9600189128747000c282439b80060f121cbc003077d0cae001832a8167000c05942e180060b821cac00312790e4e00183f28723000c49d438d800610b21c3c00313450e160018b1886ff000c9aa437d80060eea1bcc00326390c96001832486eb000c6bb436f80062f6a1b1c0031b490d6e0018f76867f000c81143378006368219ac0031bed0cce001901e8663000c7ce432f80063f1a196c0031ee50ca600190288647000c817431d80063f3a18cc0031a4d0c5e00190388623000c6fe430d8006409a182c0031da50bfe0018f4685f7000c79f42ef80060cb2175c0031ccd0ba60018cf285cb000c798413f800604fa16fc0031c710b6e0018c3285a3000c81042c580063b22152c00317490a4e0018ba68523000c57c428780062ea2141c00308290a060018c6c84ff000c691427780063f2a12dc0032009094e0018f5c8497000c788424780063f22120c0031b4508b60018cbc844b000c6904221800639f2109c0031ed5083e0018cfc841b000c66f41f580063af20f5c0031b1507760018d0a83b7000c6fa41d7800634f20dcc003082d06d60018e908343000c682417d800636e20b3c0031f7105260018d168263000c6f2412b85ea000206dc00301b6368a004c003001104460018d9e81c3000c6d282f51f95037e001887881bb2af40068a188187003456540ad80063b32044c003064a13c409f406b9422003454c40598006125a01dc003054900ce00190351eea0ce47e4400180060004768402f8ef25092000c02f000202b4128402f800600bc81d870f006500d6001804d01e618d409f4033800600cc7e69033026e369c0988dfb0272349476888c3204900ce001802f0e2240ea017c033000205ec001803301be40cc044802f0de20004393863d04d634942578da728960e8c81640338006037c81980e11b4e00d4019813701ba3f32019c003006a00bc0008c7f190200cc692804700763de459591c110721724604939e8077000c01d4033800601d40198f7900770164001802f05fa01aa019c003006a03846d380df01121bc400091091072300434e80c303b200cc37c89ae8067000c06f9033206e022401786f1000232044d5803b06a600ca01ac003005e37ec1a08fa305fa00d2070c003005e0c4c7e6830701c1037e00187251f9a075c00180df1a4a1c947e6812b025a37ec0ee80010222) (ReplayFast.packedGroup 6 0x460c1c9873b0dae14f400a803909fe529c368401b80f603fc1aa816308ea02f43ae81cd001a006ca7a80d3003a044455986bd244d006e07f80bd22e623443e1807b06aa058c23a800d08fa2974039834f010209741c9853d0972173c9ba829f1ebe33fc38892370035058e026826681ff03fc52085bb146a4a7c52040ff81fe1fac553415d9596030c55185bb187a28f203dc07b0872057202dc61125ca1e341c986d700ee016a03dc15d017a01ec0d782a081f31be407c415d82ba279405f87eb13e505760ae8aa714821fac569415da2ea21ec090815d175e415c554415d8b7a28d494f8a4282b705b423a41498bde0dbc27d4035895203740a4815b006a343a0adc47f090a34320a4c4a9029203720a7c33705f60bc41974137846604da0a4cfd71a2212047ea4137846a08dc2334133943614d4510412b866e04ac197412384ee04ac1b140fd826e10c207dc083054102ce09180dd179221ec09080b3159a288c084811a8167048c099854501ba2f2443f9169009a02cc2e585c301f62b42059c0dd179221ec0909057155226142a2887f22d201342dd80b315a2263454d80fb13b21514026822902d603f409c9201145a05b209cc1d10eca07cc8a1805f285d03f69018a4529ce05bc29f84db0dd203f207dc229049e27cc63081bf25fa3272059c0dd179221ec09090571552081c059917113e502ce2ad87650c42013411480dd0b7607440f284090ed20f0c23b9241031245040ff80b3053608ec525814d01f6100c02c413786d210ba099ca230247037407fcbaf0c061de421e8a1d0b760f448fc859310f604842c6914f046211d43788101067601342a292ab143614c41234045839a539c82f9147008a155a071c213050e0a3c13b40e184f20b8205bc5c901b902a612f86730d5e12c202ec3b30541016e170813f00ba0c2c05d805b0ddd017603a801c80b7055c01f404da7de1c743908725009a017402d800302c6069202dc71127de016c858801d02c6053c1828221068605f202dd3ef009a1c7402d405da7de1c7402684af00b7065c00e403d802a205a01acfd309063f5a00ec035003a00f43928002807b1c8400e40358542007425787210791007600e8035007a13dc0269524807b00f401a824306da037201ec035007a1c54001403d806a0f4c00e403580b6017400e803d04d6058406e80350a8e02a4a92801c80bb00d4054801d09da549202dc0a9069a11d201ec0a908ea0d3409f801d0076183c18e8035015203fc197824b01760c2c1c282f30002549427086e309de0e0c16f813100b601740b083c5076600f4210405d82b600d400e80a92a4a0c2c09f80bb0dc60b7c2638001049603fc19782cd071e4ffc3fb883d088e1dbc1d24035815211d400e83e900ba549431980350a760d9a02ec01d015211d41f480b701ba017436883ce80bb02a402e8475003a0fa405b81390da20c2a02ec47507d2007402e8414817f01ec4e740a9809a0076070801d0002057405480bf01ba038c9eb83e70e3e104419b40e3817e0374054801d0002057406d841509020bd419b40bf815204dca1c40a9803a12bc170401d803a0c94054814914ce052406e801d0266038c0b080bf0906048a0a4c0a9026f153407041338e2e02a638a80a8824708b417381a0817f0cdc17383308153007419286790266000c92990c70b820fec1f880e102da2394054912902e6173405f86c70ade46d205fc0bf046a048a099c0150005007609980e10e360072099c0e10cde1c5c0b640e188ea06d419580e108ea0ebc09b853d08b20522070c20f05c20cac000847503620ebc09b871f0292038422c8541026505260a48001036204dc38f82a105660382107c475036b1c6c09b413381ba431c0b0848302660cda0d8c13702ba1c6c00041678a8e03720b0c1dd04d209da0aec1dd05ea08b20a4c20f04a604cc1ba401d82da19bc00e4137826e0524123813503d5052609c8133048104de0ee8225026e08b20a2c1450e4209fc16382af06b505160a483db0e42096a094c16f025211d207ec3fd036101360b0814502ae0a8407e83b50026051c02c8161028a055c15080fd076a057434b826b01ce0c7c18180130ce601341fb87730eda1c2459b829282c3051407e82a102ae056a0aecb1302b7056c0ae81dd0576092a0aec2c1056a0ba20adc14905ca0adc0b34145854203f4057814516260bac15a81f4828b03f405782a102ba08340ad81450e4e074c1568aed0441051607e815d041a0a843848305028a004c65083be828b05140be83410369057607e80af05420b040fa40fd82ba05640b0820d05420a5c9f78721036e000c05d804f002a03f214bcb1305d60aec0fa428f87760d6a143c2c30562094a109c25b02ce0ab4109426989060cba01dc03b05410996123827708fe0cba121c7150831086618c832309060c5a0ccc54d01b905fe593858a82ef0c5427f40f588de0372074c0150b9d02e6530828f08b102d69f7899a8147011c8a186b90c820c0c142402387c60df200ec7270c6a0caa00dc0a300c202d2008c6c905ba19bc00880210ab9005e9a982bf08a1005600d85e70be617b42fc8023002a13dc37084af04320c9200ac0230036005461282e10a8e199c33f805508be0b840cc815100810056011801b0bda17cc2f384af027e005407a801c802b008c257801b01d2)))) (q (q (ReplayFast.packedGroup 6 0x4264a12821d052a01cc25984d30a8a02b2005c01b00a200e40068053146e1d942ad8007147a248452081d129e203742dd93cb10fa449c521802f285a1b5c39d819d001614e2029c039001a01145198a41044e273c1f180510ab6001c51e8621003610bc11d40518072003451f8039001a0114519898d1481011600680391482011405f917510fa449c84c887b0b7a093c30c801b00a228dc3be92cb00ae016a028c01b00a606f401c800d00a228fc58e87511482011405f917510fe45a42de8007147a0da42c283b10312079c03a801d075202a2029c039001a014451f855b1482011405f917510fa426443d85bd049e18640038a3d0c42006c2e18053146e04ec3be92cb00b701cca1282a50445014e3b283691495014600680391482011405f917510fe45a42de8921000e28f400d856311ae064c39d83eb0eca28dc1b4858507624d349a780510056122c521856129e203741e8859301f63272022c5cb001a00e45208045147e16d43028007147a006c828887b10fa20a43568053146e10bc1ac94c680a7017c1b48ca906ae0eac4b3819d033610d41d44045a6ba006a01cc04515a601144be801b00f6074403b805b00a64d7456785b700720372029c04500a5016e0228053003601ec2e58765008a25f40e880770c42081c00689f510c6023439d819d0e3e1abc35a870900d6016c64b408d803601dc022897d00f6074401c80dd26ba2b3c305800d0c0e15ac5628189097214f48a3925526ea04e2022cbaf003601ec0e88077130a023454d803900f6006c0468a9b26ba0114828887b024202cc23a81030235023600d876500f6074403b8207001a0d84022928d01ba02cc2dd82511d0a490203dc01b00f625f44f88ad306a22a641018ab3289e2b3c3a88b1d0a721c54005407b975e47444f94077800e2b2c5d78acc80d72b9c07e8a4a80b717d425f810a801b003400d8351078644dc559805b2132464c89382f880b700340038acb00360d441e191370eca016c21c877906aa188c4218809119a478c04685830b1e1bc4035807b00ee0e4c95583530202045c2cd809d0692030c164862521160c041a283e1115e0a241508afb0289030e00d876502f609142e78559115e2ef4177409d86a6166c25c9375255644dc03d84750eca045c31182a1053609141a780e304e6155c38a83fe80f7044c3d9804d082d01de26380dd08ea0f5422080d5163a09043ac845b065101ae06e800d0a46151429e847508822c743ac848901020a8202dc00d000e2b2c00d835107860d540ec80398a822fd43b285c70d6e0d7c0a188bc800f006c283803908ea041c0358007023e003421c84270df22acca8b88cd11a2449c42d851101ba18443b28844800f00e423a810700b610e437c831100b601ac21c803908ea003400d842715661dfc0e48393020e1be4a8b88d110b6144406e8547119a464c89d85cf0d5a42640ec86230a0e1c44384826f075a001c03b82550b924f1c413832b01964b2a03bc5470b9e0d54006823f02fe17dc03b405b807211d4083825100b61c3c6de852f148203e4569406b80d600e423a810703b501ae01c8507023e10e437c806b061901de3468c35159e10fc5fc94bb13e101ae9c880390a0e047c8dc801a80b700e423a81070a0e370437c806b18d5015e2638d1922621cec0c4943b22821d2c05f40398072015c006805b0166290a02dc0570c0a00e406e936f10f6215437c850b0bae10f202bcad3013a2b4c026801b00ae2b1403b8351079a1de41e1805b019e22ec0c58ab280af2b4c01c80dd00362d3c5598351226e0f0a01cc6110072011403d843915a626145218207021231844f9805711b22b1a03dc01b0072011403d835107861adc58e409d81f2290203dc7790df200345d78b49124201cc02b857501b202fa022cacf15a200345d78a3e807300e435b85c70ef21be400d84950e7601143c94073872628ea022c8cd224e078201cc43915a6290c828810910f6048408d401b808a01cc01c800d0c0a006c23a810d148501160398039001a24843028045003601ec52191730eba32dc91888d314760374441805720a228fa01cc073008a006c03d897d14822b4c55d88d1101a0a844d38475019a00e2039c01b040e0424039847501a6071c11587ed11aa027455d8ad2813b081c00d8109038e08ac03d863725f6067c07c80dd059e02745848ac680e7006c07c806b820a2b4a00dc01b01ba01ac56580c3159a2ebc51e406b80f601ac114843100e6034e0aa8aa680e708a4150828b00e501ae03d82a1008a0a2c035843100e711bc2a086b7170a53b41288ca71cfd01ae03d846f0a822fd42e483550d6e2104a768115009200842b082090a85011605e8a348037006c21c8ad31552290c2dd918a803711f403d815d01fe003400d85b7159e079401cc35100d5006e00d842b01fe02f403d835502c600e40e6800d08fa45cc1a888cd11a20f0c35687c31a56011403981e50c5e417c5678189047a31cc1c9853d09724c4c2ac4073801a0d441e1861100f60d540b1800d08fa07943178acf031231cc8ef8393087e173c45740458856085403d835502c611d40e6800d08fa01cc52e85cb03ca034c022823e81a711f411e825d072614f425c85cf115e146c2d68afa80e710ac6958183008607a407b403988fa0074308877922e6233489392e50f16) (ReplayFast.packedGroup 6 0x61c181836f04be02343889449012a133406485b30396014a04ad449099a14642d981cd1635018e01284e909ea13cc309806b0656018c9b88727133a0ee2031c32b0cfe0154061806280d719fc02a80c3020a01341958063824e267401ec07701d100e633f8055030e05ac04a402580aa19fc1b7825f0072018c0c3806b06260bf401285e30bce0dec3098379073e0da40618d2b06064e7c05880c9007a014c62681a6816336ec0fe81cd0739009603582fd00c634ac33f8055030e009401c830306de097c8e5802b012a073c9d3821503720e841cf857903fe030c029406b80c634ac02a86fd00d6025407582d50655025633f8055030e097c01581cf0402014c70080c280d7015437e80631a5619fc0c3802500720c0c1b7825f274e0854610832b05ae0b54015806b09d2137a035c30304be01ac26687cc80d701ac11e812680d7073410a89ad03fd018e0128063029901a608a801280c7018c012803906260c5417e80550cfe045403480c30c2650743928183031501a6388944904be059c61280ad03721c841b8836908c605f4106859d025e04d46008d3480c7009401c80550236027c04d806300c201a4189831505fa309414181b906d204548b64069804a015404f80610032097c034830f025101a608a818c804b02d40268025019e04a2012c02501e2015405a86fd009a0cac16a81030072097c08780690056185c0584069804a02d406e8164804b00e407880b5009a040c02a86fd065601a416b8c25060619fc1b7825f020a061c6958095004a03440369107017e01ac26484630e6a0e52034c0550cfe097c061861302d2061c69581ad038a01a40ff416982d2043c30b824f016208e406e855482d3018405240b5820602d2076c0550cfe061c0e7906a816b03c402a804d021a056c37e8c25016a0542063c5d9099902d607880390606015433f836f04be041469580910186063c015803d0c26031c203403d84da50cc076403983aa19fc12f846b016a00e4181805506de076c37e806b007a0c4c07587270d32035c0b48543017e027c2ac93a729cd076e0b380b58bf2179402a867f04be030c15080b5052a0754040818304fa1d442bc8725029902d633f8055018602d40eac0f1020600f205acb99023500b600081d7066a1aec0164007800e02d20e9c007099504ce00381328393001c34841c7800e085a0e0c007067906fe0038388837b001c10f41b5800e24220d8c007142506960038a1e8343001c4e4419b800e288a0ccc0071215065e00389068327001c4fc418580ee02a40924181830206120c8d3a70159060e2968182831704540564187816e1714061414d822a04a2029c05300ae00aa04ac1050129051e828887d0d5a229c3038189016e440c90093a7020904e60e7814681ab19e43344095812a0532021c523008604e4033c0071439010e29180430306047c033851e80cb1c842968529030e062c189830116ce2da47028dd51bc2196435f86df11421fcc44b842903c6332c6ee826100ca329c14e80d52285062e29780070df228a20c3c3130e42380c6e982a1057a37ca0c1c537159505f601c80be82f713ac54041739ce63b9c1538e868167167c2d780b282e3001c51040d5816e03543fe416d805e02fa0b4c0450f9a02fa09ec007143504a61508013827a004c0b487090381004e009820d027a088415782ab1d45004e009816d02524734732416f81762cd20b6c013025204f473d4129827a04a473c82b51cb904a615482a31cc1004e09e812900262e4c5cd82a9174104a63b98168802705a40098047290e0c0c0b6816f02d6071438f812882df05a4052876d0f9905b603b816882d7068c0e581fc827b05a465081690d2e20e40b4871f0279035602181d10916027c06a413d827a042a0b4c169015d00b6003802c82d307d416181d282cb03c40268103049e043a0b1c53100ed057e035813a81d3059c39380e904b100f6613803d0b9d006e2e18b1d0ea21a8400d415d8126016c233415980ca047a0abc7cd0b66047c046414380ee050a0aac10704b1054e2e59200829b03c4087414b800e285a0a4c67b0185051e02285b2828b01dc35788e8828702a407a80b2827700e4059413981ea147a092c02f01ea02fa090c0f50a35047e092814a813f049404f411d824a047208dc12503bd04560928254822704940bd410f82e611d2086c16f08e9042e0b88474812b025423a4093812611d2083c19908e9016e02d8474820b10dc23a40f181e211d2081c54b08e903fe0a9847481fb057c23a40fb82d211d207cc14708e903de0b2847481cf056423a40dd821e11d206cc11308e90356073847481a7055c23a4091812211d2068c24908e9025e04b8474819f053423a404d809a11d203accc904b1005e03a80168023098c00840cd8bc20522065c3e50611030e23e845e817f12b406e40b3894a0372054c54101b9027624c80dc8137126c06e4099889a037204ac54901b9024e04c80dc811b124c06e407b8922037203bc6b701b901ce22780dc80d71acc06e405f893e037202dc09301b9015e04a80dc80a7026c06e40518b820372022c47301b900e623880dc805f171c06e4027804e118a00dc5bf071500361818244801707540c34007800e003401c8a3d148224840228a3300a2014c51b800b049e02fc8ba85bd01a2064443e82050bb6)) (q (ReplayFast.packedGroup 6 0x6740588edf1c1d015600482d08087002400b80310e4e00542e7404188ee046200bc015062600c4004803f0542010408a80430802005c20987a51071010e00a803f00820454189803100860a7403182a08087005401f8041022a1c4400480ad05420c6c1898031002e05cc021850900c90106020801505420c4c0188055194e0f2202ac01505420c4c01883ec80831c4400a80eb01e61d94020862300aa01a46dd823b01de15841384069801200fca13805e80ab00c40ce81d1002a03ac079905f228e018448c80b1164e0392020c1d10e22005418d8009007e2b8c0c8804120be1094a138043037a0192020c01505420c4c0188ae30d81005601f81130062002400a804104b2015405b8057054204ec14d80e280ab015401f8115015d01561a6803e808300fc1a68009002a0994018c721001200fc01886230d6a01dc150808100d2172c02a82470a6e060c4be84c103ba0b6c38a9237008101561a7803e806300fc9d38128801300fc150816701021c941a781dd007e00c400480f30e4a0a840b3871f00a901ae035814a82172f9c0a5410387c64e2a07dc3e314c9007e1f1801e806f0f8c01b40f187c609ba005c00b029503b6126814a81d30ea40a540e787c611a206ec3e313a1021e1f1808681af0e8c0a540c9a26e052a063c4b1029503161ce814a817b0f8c87140bb87c6191205cc487029502d68d3814a81630f8c3de409f87c6418204ec215029502660dc814a8113100c0a5408587c610ba027c4270295004e49a8012806300fc0b38009009e16e415080810a7a00c41a78725065600f40ee40318012013c2dc80310012013c150827b0ce600fc0b38725075e01560ac80e2809f013c02a405fa74e05c4033835d0871013e00485cf0e4a0cac38f804f1a6214f401f93a7022a017c3b287630ec2086c2158c23007a02e4216405f807e04542e580090b9e1c94195804f0a0614f49d3862300be0304883811c80bf002401f8115274e188c0e681670b9e1c9438f82e100be0a141ff83ae80bf172c01f8179077a0eac92a81a7023d01063e6811e80131c9400e805f008e00fc1a680410012021435e853d039204c2042c71b0655002602f80d5007e017c08a86950a7a00f49d381cd03ee0024051870f0109017e044869500bd010604c871b0081026601f83d9017613c40db403f8206013401f405b84ca044419f82d1038e0cca01fc05b007e01ec00a84ff2896026406a801c80b700fc02d804d00f7173c03d403980720a8204dc00702ed01f616b814a80b7013401f801509fe026c38a832500fa055405981ed0c8a1954337814100b60414010861303660274127810c813b15542018274813700fc00a944b00fa0dda01fc0f1007e034c00e403f813a026c078809f021618f438a803e813f03c435e801c813b03c4073801c813703c400a804d0542026c1a580348137013404d407b80f613fa04dc0d302510266025814f08fe0dfa04ac02f02bd024e16a814a80fb024c04c825880f7001c170406b890e07ea031c20d032a0aec219404f809e0a82030d12f0295014609f840306f9013e003804f0136027439283b2809f001c02a804f01fa03ec02f404f800e0144027872500bf1c6c170405585421c940094017802e0832028c0550e4a001c0dd805080ab19dc0bd405185c204fc027816e808b1d440a4403d81820036030811c800f434c01e82fd062a003492980070cfe0154540805129ee1d4403b8711088a0f0201ec00d24a6001c33f805515020144181836f16f21d449ae82a1273e00f49d381cd008a1db4071403d801a494c33f80551502001c0d68751020a01dc2244007801a0a840d080070072494c3a8867f00aa2a04028830306de00f43b281d9008900f615080bd035e066a003c00703420454099807d015a4e0c1064039849e004a006c03902a20034012c04d02510036006812900720452006c039022a0bf418a8039007a0094181800d00aa19fc06b836f04be046c04f809b0f9a309c26687112891003616280550cfe035c1b7800d074d01163ba807b0b650036181825f02ea441c215842f03b2292c00685b30742155c0a28774807b0c4c0a640398606015433f836f04be061c031803d008a026c082805700be07cc0d181ef007215640ab84bd018e140202fc25f00aa018c01e804500ae017c082809b0cfe061c181836f012a0c8418985590e4e072c0ab914700d60a3204ac03d008a017c04d80630cfe01540c3825f0dfa140461284bb097a014c64f83a10781011633f80551732030a01ec0630cfe01540c3830306de097c37e80b1007a030c0d680ed03f2103c0ff85590056073406293a7009a0caa01ec0b100aa1bf433f8187004a0c0c1b7825f02ce00f43888709012a02fc19585af008a03c4610820100d704dc9d3403d82ce015437e80630cfe061c01e83130e42140425e806a8163015437e867f030e075405a80c302ce309c18980b1007902d60d681f903fe07349d340b18bf2015437e80630cfe061c012830306de097c36582f726ca1e1c64f85790e66030c0b381390ab2309a04ac307133a049a035c25f017e0114207802a80c719fc02a85e509d213cc30980c300c60bf403587110cfe01540c3944904be1c8426680bf02fa16bc23181ff07de1ce2035c06305fa00942f284e909ea13cc309806b0cfe015406185e70bc6) (q (ReplayFast.packedGroup 6 0x45cc0d8800923ca002e2c78441011e0672004c00502e204f420e887b2272066c8b981b100120002003c00502e204f400680010322073407a922d000e4cbc43d9139016e066c00591730361001e07a81710c4206d42da81a5000e01cc0e1400d83160002005c00503a203d43108077000e04943b2849500921024394821080131d9431181d900c2042c05a804f16aa045403c83d6800300040124003802a019a000c005000205c4004800b01a603e409e800d016a093c0cd8153000606243bc91bb15b2069403380e900410036002800b027a034c0b8801100260034298818480170134007800b033606c43bc80170326004c61885230202056a00bc00f002303440df400f80020024008804d0032003c19381710192031c3578b1d034a00143b2813d049e051c39d83bc80230014000813d0016013400481710542066c008824f016a03640808016802307442e580d70352004417040178732019a008c7150765002e06780010022001409e80cf009a0c9c00481710002034404881f3020a025c05c85310026002c0158093072e01ac2fa80c48023093c05a81be801b001400f4009809a004400e80f701a6033c1ff800905c20cac32a863d0e4e048c00686690c8204844134011800a05c4026801d01ee034c00480d5064a1c0c09e8011002d00860e885cb0eca156c5bb80ed172e1da40134003809a041403b8043000500662d480e0801f01f42ea832a800f00bc0a1400380ee0552000c04d00020074069800305c202ec1924003809a000400e80d301ee033c31e800306561c0c06f40038176029c39340018006000406881a1054200140b8813d0c1a16f48fc887f23de1a8403b8163010610e4246858f06c9000602680030e2a1c7c384800f049e008401180070e2a1c7c38480010052001438a8001009a1c7c38480330032133c5628603252e2b1a011c02305c212fc07c851c805300140268a41147600cc267853100320414003803a8043001409e8171032600dc0338109033e08ba00cc323065a0ce4197400f809a000c38f80210e121c5434b86b50ee61db400780fb0501003e002829b00e201bc2f58019001e450c150826116fe0a4c30a85ef0be62cdc16d80dd05220b0415b843a80431a5c41c914302b5007e09e80178a4e019a001c04d003e005c00180290835005e0268003003e034c170832502060084193801718ae1ddc13a40298c96450a00fc003009a0172001c01f000e000c003804d01ee034c0148031005a1c9c2ea802f008e013407b825f01a6033c059802d0e4e4e34082803902ba0d7c73b402d809a1c0c016832a8063011c12f86410c96005c142402d8d9e1bfc07a8086805300a402380d301ee001c026805b010a0344142804705a60e5c0528019013d00a612f804d002e192c028401f800e03dc08380fd01fe1c6c3878219009a00b419d8160802f005c02680f701a6033c1958325098a001409e8007033602543818b4f0afe019a00bc04d01ce005c36784630d36013407182a0802f001400b80cf01a603dc02687270206032c055801f0702013401480310cbe074c0f5833b03ad00c6125800506760ce46e78dcb1a6e371486081c704ea06ac4588dcc805301341c082a1006200a478e40318572197c0e98d9080530b0c15c8f38803f0a84014801f1fb63d5415a9018805337446f582b51be1007e19d8276802f0a8402683b4802b1be40e040138336064c0b880a10361003600282e108fe04ac33f8a80801300141f9804b0196036a002c00d002a002403d8711002600542e78009007e0a840c8818b002e020400f9237023e203c002401f80120892002c1cd002a173c006800900f6026c1778c2509fe00fc01e9237023e08fc61181f304ea00140448045003d005e004803f0026064400a85cf0062062c0e68623001a01ec150809b05de309420f80b7005202fc01e823f002e308a014c0150012003403d809b0b9e13fc01885ad0b4202344608346802f02dc00a85cf001a002403d809b05de00c405f81f304ea0014044876b017a2b6c0f84013802a0024006807b013600c401f801305424e9c00b8b1b037a36c46df82bd1b6d005e00a85cf001a002403d809b05de00fc955835301820102009c009007e004ca1381710a5e019a009c0150012003403d82a10b9e00c404d84ff007e004c3d2841f07c2045c41c801708ae047c0454017802a0024006807b0542173c04d84ff0062030c024808a802700542e7800d001201ec04d82ef018200c401f8183007a0474036816c801b0054014803f00aa060c01a80eb002e173c1fb80f3029a003402b80530542072c009805f02fd015601a80090062005c3d280518542450c07140358062005c00a80350087001c02e4035805200c4004803f04b214dc0b84029801200c400b8015007e064402a802900ba001c13e8035025a01d411e80ac805300240188017002a173c021805501d603cc1fb803f032212dc0c58063009e00a412b805104ea07cc20d939122ed00a602a8009007e00540c885cf002e062c07580f307ee12dc031804f013a001c1838029013201641cf883b0301016600a8009007e06442e78017031603ac07983f7096e451c004803f002a06442e78017031603ac07983f7096e015418380cd0b96028c11e805880c7172c0218017002a00c400480f11cee001c06680a31952) (ReplayFast.packedGroup 3 0xa04f40018067033600040e4839902e1000e002819b0ef2002c00380030152000400481a100fe04f40b8841d10fe45a48f7887b227216ec0cc8197001a47943c985930b1e1d5c3ad86f315060dac10583df034a006c1e1400d800a066c0058001001204540b8813d00c224bc0c9400b837e00260028007000602a409e8171033600044978193001200140038003015204f40b8841d10fe47bc43e912710f644e42dd819b000220ac8f2800b0361001e00281330001000e002819b00060014006819b027a00040b88191000e10742dd887b10fa21fc89c912723de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33819 : (runProg 6 (evenMask 217) (s33819,get4 s33819 0) p33819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h32 h56 h62 h64 h78 h84 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s33819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,Z7728,(R u1 Z3 1)⟩,⟨(R Z616 u92 92),(R (R Z5077 u78 78) u84 84),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1501,(R Z6372 u31 31),Z1501,Z1501⟩,⟨(R u45 Z2331 45),Z7158,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z160,Z3761,Z160,Z160⟩,⟨(R Z931 u84 84),(R (R Z5467 u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1850,(R Z6588 u30 30),Z1850,Z1850⟩,⟨Z2575,(R Z7313 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z300,(R Z4142 u78 78),Z300,Z300⟩,⟨Z1124,Z6004,Z1124,Z1124⟩,⟨Z1993,Z6800,Z1993,Z1993⟩,⟨(R u120 Z2867 120),Z7416,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z6206,Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R Z6962 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3125 45),Z7561,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z7770 u30 30) u31 31),(R u65 Z28 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6426,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7190,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z189,Z3813,Z189,Z189⟩,⟨Z990,(R (R Z5664 u32 32) u96 96),Z990,Z990⟩,⟨Z1882,Z6640,Z1882,Z1882⟩,⟨Z2628,(R Z7332 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4214 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1140,Z6056,Z1140,Z1140⟩,⟨Z2048,(R Z6850 u30 30),Z2048,Z2048⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z7434 u92 92),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨Z485,(R (R Z4774 u32 32) u96 96),Z485,Z485⟩,⟨Z1342,(R (R Z6254 u16 16) u92 92),Z1342,Z1342⟩,⟨(R u107 Z2232 107),(R Z7002 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,(R Z7600 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7846,(R u1 Z45 1)⟩,⟨Z773,(R (R (R Z5272 u32 32) u96 96) u112 112),Z773,Z773⟩,⟨Z1742,(R Z6494 u92 92),Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z7241,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1006,(R (R Z5761 u32 32) u96 96),Z1006,Z1006⟩,⟨(R u109 Z1931 109),Z6729,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4330 u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1164 23),Z6112,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u120 Z2081 120),Z6898,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u62 Z2963 62),(R Z7455 u30 30),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4861 u32 32) u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1383 u31 31),(R Z6286 u16 16),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2270 107),(R Z7065 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3392,(R Z7647 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5382 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z6552 u92 92),Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R Z7295 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z271,(R (R Z4012 u32 32) u96 96),Z271,Z271⟩,⟨(R Z1094 u87 87),Z5962,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1973,(R Z6772 u16 16),Z1973,Z1973⟩,⟨(R u120 Z2763 120),(R Z7383 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z395,(R (R Z4516 u32 32) u96 96),Z395,Z395⟩,⟨Z1275,Z6152,Z1275,Z1275⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7506,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z579,(R (R Z4981 u32 32) u96 96),Z579,Z579⟩,⟨(R Z1437 u60 60),Z6330,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2314 109),Z7104,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,(R (R Z7688 u30 30) u92 92),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R (R Z7739 u30 30) u92 92),(R u1 Z9 1)⟩,⟨(R u45 Z625 45),(R (R Z5082 u78 78) u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1507,Z6386,Z1507,Z1507⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7173 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z164,Z3765,Z164,Z164⟩,⟨Z936,Z5481,Z936,Z936⟩,⟨Z1859,(R Z6602 u31 31),Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R Z7318 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1128,Z6014,Z1128,Z1128⟩,⟨Z2006,(R Z6819 u92 92),Z2006,Z2006⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7420,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z459,(R (R (R Z4588 u32 32) u96 96) u127 127),Z459,Z459⟩,⟨Z1315,Z6220,Z1315,Z1315⟩,⟨(R u43 Z2217 43),(R Z6972 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7574,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7776 u30 30),(R u65 Z32 65)⟩,⟨Z724,(R (R (R Z5186 u78 78) u112 112) u127 127),Z724,Z724⟩,⟨(R (R Z1619 u87 87) u96 96),Z6440,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7200,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3830,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z994,(R (R (R Z5671 u32 32) u96 96) u127 127),Z994,Z994⟩,⟨Z1886,Z6678,Z1886,Z1886⟩,⟨(R Z2652 u60 60),(R Z7337 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z356,Z4232,Z356,Z356⟩,⟨Z1144,(R Z6070 u31 31),Z1144,Z1144⟩,⟨Z2053,(R Z6857 u31 31),Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z7439,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,(R Z4791 u84 84),Z499,Z499⟩,⟨Z1352,(R (R Z6260 u16 16) u30 30),Z1352,Z1352⟩,⟨(R u107 Z2236 107),Z7028,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z808,(R (R (R Z5342 u32 32) u84 84) u96 96),Z808,Z808⟩,⟨Z1768,Z6506,Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R Z7250 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1042,(R (R Z5768 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1949,Z6742,Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R (R (R Z7362 u16 16) u30 30) u31 31),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z382,(R (R Z4432 u32 32) u96 96),Z382,Z382⟩,⟨Z1201,Z6120,Z1201,Z1201⟩,⟨Z2088,(R Z6908 u30 30),Z2088,Z2088⟩,⟨(R u124 Z2975 124),(R Z7459 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1400,Z6298,Z1400,Z1400⟩,⟨(R u107 Z2277 107),(R Z7073 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3412,(R Z7654 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z894,(R Z5391 u84 84),Z894,Z894⟩,⟨(R u43 Z1793 43),(R Z6564 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2531 49),(R (R Z7299 u16 16) u31 31),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z4056,Z277,Z277⟩,⟨Z1099,Z5976,Z1099,Z1099⟩,⟨Z1980,(R Z6777 u16 16),Z1980,Z1980⟩,⟨(R u120 Z2773 120),(R Z7390 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z399,(R (R Z4554 u32 32) u96 96),Z399,Z399⟩,⟨Z1281,Z6160,Z1281,Z1281⟩,⟨Z2177,Z6934,Z2177,Z2177⟩,⟨(R u107 Z3045 107),Z7517,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5012 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1489 u30 30) u31 31),Z6340,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u109 Z2319 109),Z7112,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R Z7695 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R Z7752 u92 92),(R u65 Z20 65)⟩,⟨(R u109 Z657 109),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1514,Z6404,Z1514,Z1514⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7177 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z172,Z3774,Z172,Z172⟩,⟨Z956,(R (R Z5608 u32 32) u96 96),Z956,Z956⟩,⟨Z1866,(R Z6612 u31 31),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,(R Z4166 u78 78),Z333,Z333⟩,⟨Z1132,Z6032,Z1132,Z1132⟩,⟨Z2021,Z6824,Z2021,Z2021⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7425 u30 30),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z471,Z4624,Z471,Z471⟩,⟨Z1322,(R Z6236 u16 16),Z1322,Z1322⟩,⟨(R u43 Z2223 43),Z6979,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7586,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7782 u30 30),(R u1 Z37 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z5212 u32 32) u96 96),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z6456 u92 92),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2491 49),(R Z7218 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z998,(R (R Z5711 u32 32) u96 96),Z998,Z998⟩,⟨Z1890,Z6702,Z1890,Z1890⟩,⟨(R u120 Z2660 120),(R Z7341 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,(R Z4284 u84 84),Z363,Z363⟩,⟨(R u23 Z1149 23),Z6084,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2060,Z6871,Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4803 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1356 u92 92),(R Z6270 u16 16),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2240 107),(R Z7053 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,(R Z7634 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z5357 u84 84),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1772,Z6522,Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z7259 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z258,Z3884,Z258,Z258⟩,⟨(R u23 Z1057 23),(R (R (R Z5778 u32 32) u96 96) u127 127),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1956,Z6758,Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z387,(R (R Z4475 u32 32) u96 96),Z387,Z387⟩,⟨Z1213,(R Z6132 u92 92),Z1213,Z1213⟩,⟨Z2102,(R Z6919 u16 16),Z2102,Z2102⟩,⟨(R u124 Z2988 124),Z7476,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4939 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1408 u92 92),Z6306,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2301 45),Z7077,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3432,(R Z7658 u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z906,(R (R Z5402 u84 84) u127 127),Z906,Z906⟩,⟨(R u107 Z1818 107),(R Z6574 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),(R Z7303 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,(R (R Z4081 u32 32) u96 96),Z289,Z289⟩,⟨Z1107,Z5984,Z1107,Z1107⟩,⟨Z1985,(R Z6783 u92 92),Z1985,Z1985⟩,⟨Z2787,(R Z7401 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z404,(R (R Z4560 u32 32) u96 96),Z404,Z404⟩,⟨Z1287,Z6174,Z1287,Z1287⟩,⟨Z2200,Z6942,Z2200,Z2200⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7526 u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z596,(R (R (R Z5016 u32 32) u96 96) u112 112),Z596,Z596⟩,⟨Z1493,Z6356,Z1493,Z1493⟩,⟨(R u109 Z2323 109),(R Z7132 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,Z7713,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R Z7760 u92 92),(R u65 Z24 65)⟩,⟨(R u109 Z664 109),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,(R Z6416 u30 30),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z180,Z3799,Z180,Z180⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5612 u32 32) u96 96) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1875,(R Z6620 u31 31),Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R Z7327 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4190 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1136,Z6044,Z1136,Z1136⟩,⟨Z2043,(R Z6842 u92 92),Z2043,Z2043⟩,⟨(R u120 Z2879 120),Z7429,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z477,(R Z4753 u78 78),Z477,Z477⟩,⟨Z1338,(R Z6244 u16 16),Z1338,Z1338⟩,⟨(R u107 Z2227 107),(R (R Z6992 u30 30) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3317,(R Z7595 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7788 u30 30),(R u1 Z41 1)⟩,⟨Z755,(R (R Z5268 u32 32) u96 96),Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6469,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),(R Z7229 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1002,(R (R Z5754 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u109 Z1918 109),Z6719,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z7348 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z372,(R (R Z4296 u84 84) u112 112),Z372,Z372⟩,⟨(R u23 Z1155 23),Z6096,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2072 u56 56),Z6887,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2942,(R Z7450 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4839 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1362,(R Z6278 u16 16),Z1362,Z1362⟩,⟨(R u43 Z2246 43),(R (R Z7059 u16 16) u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3372,(R (R Z7643 u30 30) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5375 u32 32) u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R (R Z6536 u30 30) u92 92),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z7281,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z265,Z3984,Z265,Z265⟩,⟨(R Z1089 u87 87),(R Z5918 u30 30),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1967,(R Z6767 u16 16),Z1967,Z1967⟩,⟨(R u62 Z2742 62),(R Z7377 u16 16),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z391,(R Z4512 u127 127),Z391,Z391⟩,⟨Z1254,(R Z6140 u31 31),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6923 u16 16) u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3015 43),(R Z7492 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4946 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1415,(R Z6314 u30 30),Z1415,Z1415⟩,⟨(R u45 Z2310 45),(R Z7086 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3452,Z7678,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,⟨Z927,(R (R Z5454 u32 32) u96 96),Z927,Z927⟩,⟨(R u107 Z1830 107),(R Z6580 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),(R Z7308 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z4088,Z296,Z296⟩,⟨(R Z1116 u30 30),(R Z5994 u30 30),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1989,Z6794,Z1989,Z1989⟩,⟨(R u23 Z2807 23),Z7411,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4568 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1302,Z6190,Z1302,Z1302⟩,⟨Z2204,Z6956,Z2204,Z2204⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7535 u30 30),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1497,(R Z6366 u30 30),Z1497,Z1497⟩,⟨(R u109 Z2327 109),(R Z7139 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3496,Z7720,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7730,(R u1 Z4 1)⟩,⟨(R Z617 u92 92),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1503,Z6374,Z1503,Z1503⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7163,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z161,Z3762,Z161,Z161⟩,⟨(R Z932 u84 84),(R (R (R Z5468 u32 32) u96 96) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1853,(R Z6590 u30 30),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z7314 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4144 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1125,Z6006,Z1125,Z1125⟩,⟨Z1994,Z6801,Z1994,Z1994⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7417,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4585 u32 32) u96 96) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,Z6210,Z1309,Z1309⟩,⟨(R u43 Z2213 43),Z6966,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3150 109),Z7567,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R (R Z7771 u30 30) u31 31),(R u65 Z29 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R (R Z5156 u32 32) u78 78) u96 96) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6430,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7191,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3816,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z991,(R (R Z5665 u32 32) u96 96),Z991,Z991⟩,⟨Z1883,Z6642,Z1883,Z1883⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7333 u16 16) u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4215 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1141,(R Z6064 u92 92),Z1141,Z1141⟩,⟨Z2049,(R Z6851 u30 30),Z2049,Z2049⟩,⟨(R u120 Z2885 120),(R Z7435 u30 30),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z488,(R Z4788 u84 84),Z488,Z488⟩,⟨Z1343,(R (R Z6256 u16 16) u92 92),Z1343,Z1343⟩,⟨(R u107 Z2233 107),(R Z7003 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3324,(R Z7601 u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z774,(R (R (R Z5276 u32 32) u96 96) u127 127),Z774,Z774⟩,⟨Z1754,(R Z6496 u92 92),Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z7244,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1007,(R (R Z5762 u32 32) u96 96),Z1007,Z1007⟩,⟨(R u109 Z1936 109),(R Z6732 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2708 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4332 u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1167 23),Z6114,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2082,(R Z6901 u16 16),Z2082,Z2082⟩,⟨(R u62 Z2964 62),(R Z7456 u30 30),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4862 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1385 u31 31),(R Z6288 u16 16),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7066 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3395,(R Z7650 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5383 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R Z6554 u92 92),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z7296 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z272,Z4020,Z272,Z272⟩,⟨Z1095,(R Z5968 u16 16),Z1095,Z1095⟩,⟨Z1975,(R Z6773 u16 16),Z1975,Z1975⟩,⟨(R u120 Z2764 120),(R Z7385 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z396,Z4520,Z396,Z396⟩,⟨Z1276,Z6154,Z1276,Z1276⟩,⟨Z2155,(R Z6929 u16 16),Z2155,Z2155⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7507,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z581,Z4982,Z581,Z581⟩,⟨Z1466,Z6332,Z1466,Z1466⟩,⟨(R u109 Z2315 109),(R Z7108 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z7690 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,(R (R Z7743 u31 31) u92 92),(R u1 Z12 1)⟩,⟨(R u45 Z627 45),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1509,Z6390,Z1509,Z1509⟩,⟨(R u45 Z2336 45),(R Z7174 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z165,Z3767,Z165,Z165⟩,⟨(R u23 Z941 23),Z5482,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1861,(R Z6606 u31 31),Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R Z7320 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,(R (R (R Z4151 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1129,Z6016,Z1129,Z1129⟩,⟨Z2017,(R Z6820 u30 30),Z2017,Z2017⟩,⟨(R u120 Z2872 120),Z7421,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z460,Z4592,Z460,Z460⟩,⟨Z1316,Z6222,Z1316,Z1316⟩,⟨(R u43 Z2218 43),(R Z6973 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7578 u92 92),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7777 u30 30),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R (R (R Z5198 u32 32) u84 84) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z6442,(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7205 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨Z995,(R (R Z5708 u32 32) u96 96),Z995,Z995⟩,⟨Z1887,Z6690,Z1887,Z1887⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7338 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z357,(R Z4268 u84 84),Z357,Z357⟩,⟨Z1145,(R Z6072 u31 31),Z1145,Z1145⟩,⟨Z2054,Z6863,Z2054,Z2054⟩,⟨(R u49 Z2911 49),Z7440,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z500,(R Z4792 u84 84),Z500,Z500⟩,⟨Z1353,(R (R Z6264 u16 16) u31 31),Z1353,Z1353⟩,⟨(R u107 Z2237 107),(R Z7037 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3328,Z7624,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5352 u84 84),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1769,Z6510,Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R Z7251 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u23 Z1044 23),(R (R (R Z5769 u32 32) u96 96) u112 112),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1950,Z6745,Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z383,Z4472,Z383,Z383⟩,⟨(R u23 Z1202 23),Z6122,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u120 Z2091 120),Z6915,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u124 Z2976 124),(R Z7463 u31 31),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4915 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1403,Z6300,Z1403,Z1403⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7074 u31 31),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3417,(R Z7655 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z895,(R (R Z5392 u84 84) u112 112),Z895,Z895⟩,⟨(R u43 Z1804 43),(R (R Z6570 u30 30) u31 31),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2532 49),(R Z7300 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,(R Z4059 u84 84),Z283,Z283⟩,⟨Z1101,Z5978,Z1101,Z1101⟩,⟨Z1981,Z6779,Z1981,Z1981⟩,⟨(R u120 Z2776 120),(R Z7393 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z401,(R (R Z4556 u32 32) u96 96),Z401,Z401⟩,⟨Z1283,Z6162,Z1283,Z1283⟩,⟨Z2178,Z6935,Z2178,Z2178⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7522 u30 30) u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5013 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1490 u30 30) u31 31),Z6344,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u109 Z2320 109),Z7113,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R Z7701 u30 30),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7754 u92 92),(R u65 Z21 65)⟩,⟨(R u109 Z659 109),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1515,Z6406,Z1515,Z1515⟩,⟨(R u109 Z2360 109),(R (R Z7178 u16 16) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z174,Z3793,Z174,Z174⟩,⟨Z960,(R (R Z5609 u32 32) u96 96),Z960,Z960⟩,⟨Z1867,(R Z6614 u31 31),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z7324 u16 16) u31 31),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z335,(R Z4168 u78 78),Z335,Z335⟩,⟨Z1133,Z6036,Z1133,Z1133⟩,⟨Z2022,Z6833,Z2022,Z2022⟩,⟨(R u120 Z2876 120),(R Z7426 u31 31),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z472,(R Z4648 u127 127),Z472,Z472⟩,⟨Z1323,(R Z6238 u16 16),Z1323,Z1323⟩,⟨(R u43 Z2224 43),(R Z6982 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7588 u30 30) u92 92),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7783 u30 30),(R u1 Z38 1)⟩,⟨Z751,(R (R Z5237 u32 32) u96 96),Z751,Z751⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6458 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2493 49),Z7225,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z999,(R (R (R Z5712 u32 32) u96 96) u112 112),Z999,Z999⟩,⟨(R u45 Z1892 45),Z6713,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R (R Z7343 u16 16) u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z365,(R Z4286 u84 84),Z365,Z365⟩,⟨(R u23 Z1151 23),Z6086,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2062,Z6872,Z2062,Z2062⟩,⟨(R u113 Z2930 113),(R (R Z7445 u31 31) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4808 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1357 u92 92),(R Z6272 u16 16),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2241 107),(R Z7055 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,Z7636,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R (R Z5363 u32 32) u84 84) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1774,Z6526,Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R Z7261 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1067,(R (R (R (R Z5782 u32 32) u96 96) u112 112) u127 127),Z1067,Z1067⟩,⟨Z1959,Z6762,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z388,(R (R Z4476 u32 32) u96 96),Z388,Z388⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z6134 u30 30),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2997 u126 126),Z7477,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1409 u92 92),Z6308,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2305 45),Z7078,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3433,Z7667,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3721,Z139,Z139⟩,⟨Z907,(R (R Z5433 u32 32) u96 96),Z907,Z907⟩,⟨(R u107 Z1819 107),(R Z6576 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R Z7304 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,(R (R Z4082 u32 32) u96 96),Z292,Z292⟩,⟨Z1108,Z5986,Z1108,Z1108⟩,⟨Z1986,(R Z6784 u30 30),Z1986,Z1986⟩,⟨(R u23 Z2802 23),(R Z7402 u30 30),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z405,(R (R Z4562 u32 32) u96 96),Z405,Z405⟩,⟨Z1292,Z6178,Z1292,Z1292⟩,⟨Z2201,Z6943,Z2201,Z2201⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7532 u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z602,(R (R (R Z5020 u32 32) u96 96) u127 127),Z602,Z602⟩,⟨Z1494,Z6358,Z1494,Z1494⟩,⟨(R u109 Z2324 109),(R Z7133 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3491,Z7715,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R Z7761 u92 92),(R u65 Z25 65)⟩,⟨Z676,(R (R (R Z5149 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨Z1550,(R Z6418 u31 31),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1876,(R Z6622 u31 31),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z7328 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z348,(R Z4192 u84 84),Z348,Z348⟩,⟨Z1137,Z6048,Z1137,Z1137⟩,⟨Z2044,(R Z6843 u92 92),Z2044,Z2044⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7430,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z478,(R (R (R Z4758 u32 32) u78 78) u96 96),Z478,Z478⟩,⟨Z1339,(R Z6246 u16 16),Z1339,Z1339⟩,⟨(R u107 Z2228 107),(R Z6996 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R (R Z7597 u30 30) u31 31),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R Z7791 u30 30),(R u1 Z42 1)⟩,⟨Z756,(R (R Z5269 u32 32) u96 96),Z756,Z756⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6474,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2500 49),Z7236,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1003,(R (R Z5755 u32 32) u96 96),Z1003,Z1003⟩,⟨(R u109 Z1924 109),(R Z6721 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z7351 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4310 u84 84) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1158 23),Z6102,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2076,Z6889,Z2076,Z2076⟩,⟨Z2946,(R Z7451 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4849 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1364,(R Z6280 u16 16),Z1364,Z1364⟩,⟨(R u43 Z2247 43),(R (R Z7060 u16 16) u31 31),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3375,(R (R Z7644 u31 31) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5376 u32 32) u84 84) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R (R Z6540 u31 31) u92 92),Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z7288,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z4004,Z267,Z267⟩,⟨(R Z1090 u87 87),Z5956,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1968,(R Z6768 u16 16),Z1968,Z1968⟩,⟨(R u62 Z2743 62),(R Z7378 u16 16),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z392,(R (R Z4513 u32 32) u96 96),Z392,Z392⟩,⟨Z1255,Z6142,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3016 43),(R Z7502 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4951 u84 84) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1416,(R Z6316 u30 30),Z1416,Z1416⟩,⟨(R u45 Z2311 45),Z7091,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3454,Z7679,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z155,Z3758,Z155,Z155⟩,⟨Z928,(R (R Z5464 u32 32) u96 96),Z928,Z928⟩,⟨Z1833,(R Z6582 u30 30),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4100,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1121 u30 30),(R Z5996 u30 30),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1990,(R Z6796 u92 92),Z1990,Z1990⟩,⟨(R u120 Z2816 120),Z7412,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z429,(R (R (R Z4569 u32 32) u96 96) u112 112),Z429,Z429⟩,⟨Z1304,(R Z6194 u92 92),Z1304,Z1304⟩,⟨Z2205,Z6959,Z2205,Z2205⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7549,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z613,(R Z5066 u78 78),Z613,Z613⟩,⟨Z1498,(R Z6368 u30 30),Z1498,Z1498⟩,⟨(R u109 Z2328 109),(R Z7141 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,Z7721,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7736 u30 30) u92 92),(R u1 Z5 1)⟩,⟨Z618,(R (R Z5080 u78 78) u84 84),Z618,Z618⟩,⟨Z1505,Z6382,Z1505,Z1505⟩,⟨(R u45 Z2333 45),Z7164,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z162,Z3763,Z162,Z162⟩,⟨(R Z933 u84 84),(R (R (R Z5472 u32 32) u96 96) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1856,(R Z6592 u30 30),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z7315 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,(R Z4148 u78 78),Z309,Z309⟩,⟨Z1126,Z6010,Z1126,Z1126⟩,⟨Z1995,(R Z6809 u30 30),Z1995,Z1995⟩,⟨(R u120 Z2869 120),Z7418,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4586 u32 32) u96 96) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1310,Z6214,Z1310,Z1310⟩,⟨(R u43 Z2214 43),Z6967,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3151 109),(R Z7568 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R (R Z7772 u30 30) u31 31),(R u65 Z30 65)⟩,⟨(R Z696 u30 30),(R Z5166 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6434,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R Z2456 u64 64),(R Z7192 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3817,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z992,(R (R Z5666 u32 32) u96 96),Z992,Z992⟩,⟨Z1884,Z6658,Z1884,Z1884⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7334 u16 16) u30 30),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z353,(R (R Z4216 u32 32) u96 96),Z353,Z353⟩,⟨Z1142,(R Z6066 u30 30),Z1142,Z1142⟩,⟨Z2050,(R Z6852 u30 30),Z2050,Z2050⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z7436 u31 31),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨Z489,(R (R (R Z4789 u32 32) u84 84) u96 96),Z489,Z489⟩,⟨Z1350,(R (R Z6257 u16 16) u30 30),Z1350,Z1350⟩,⟨(R u107 Z2234 107),(R Z7004 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3325,(R Z7602 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z775,(R (R (R Z5317 u32 32) u84 84) u96 96),Z775,Z775⟩,⟨Z1755,(R Z6498 u30 30),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z7246,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1008,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1008,Z1008⟩,⟨Z1939,Z6736,Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z380,(R (R Z4430 u32 32) u96 96),Z380,Z380⟩,⟨(R (R u23 Z1169 23) u31 31),Z6116,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨(R u120 Z2085 120),Z6906,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u62 Z2965 62),(R Z7457 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1397,Z6294,Z1397,Z1397⟩,⟨(R u107 Z2272 107),Z7068,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3399,(R (R Z7652 u30 30) u31 31),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5385 u84 84) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6558 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z273,(R Z4048 u127 127),Z273,Z273⟩,⟨Z1096,Z5972,Z1096,Z1096⟩,⟨Z1976,(R Z6774 u16 16),Z1976,Z1976⟩,⟨Z2770,(R Z7388 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z397,Z4532,Z397,Z397⟩,⟨Z1278,Z6156,Z1278,Z1278⟩,⟨Z2175,(R Z6930 u16 16),Z2175,Z2175⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7508,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4992 u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1487 u30 30) u31 31),Z6334,(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u109 Z2316 109),(R Z7109 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R Z7692 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R Z7749 u92 92),(R u1 Z18 1)⟩,⟨(R u45 Z628 45),(R (R (R Z5087 u78 78) u84 84) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1510,Z6394,Z1510,Z1510⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7175 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z166,Z3769,Z166,Z166⟩,⟨(R u23 Z953 23),(R (R Z5588 u32 32) u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1862,(R Z6608 u31 31),Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R Z7321 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z330,(R (R (R Z4152 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1130,Z6018,Z1130,Z1130⟩,⟨Z2018,Z6822,Z2018,Z2018⟩,⟨(R u120 Z2873 120),Z7423,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z463,Z4596,Z463,Z463⟩,⟨Z1317,Z6226,Z1317,Z1317⟩,⟨(R u43 Z2221 43),Z6976,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7581,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7778 u30 30),Z35⟩,⟨(R (R Z747 u16 16) u31 31),(R Z5200 u84 84),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1621 u96 96) u127 127),Z6450,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7216,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z996,(R (R Z5709 u32 32) u96 96),Z996,Z996⟩,⟨Z1888,Z6694,Z1888,Z1888⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7339 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z359,(R (R (R Z4274 u32 32) u84 84) u96 96),Z359,Z359⟩,⟨Z1146,Z6076,Z1146,Z1146⟩,⟨Z2056,Z6869,Z2056,Z2056⟩,⟨(R u113 Z2921 113),Z7441,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,(R (R Z4794 u84 84) u112 112),Z501,Z501⟩,⟨(R Z1354 u92 92),(R Z6266 u16 16),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2238 107),(R Z7043 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3337,Z7625,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R (R Z5353 u32 32) u84 84) u96 96),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1770,Z6514,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z7253 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z249,Z3882,Z249,Z249⟩,⟨(R u23 Z1045 23),(R (R (R Z5773 u32 32) u96 96) u127 127),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1953,(R Z6748 u16 16),Z1953,Z1953⟩,⟨(R u113 Z2719 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z384,(R (R Z4473 u32 32) u96 96),Z384,Z384⟩,⟨(R u23 Z1204 23),Z6124,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u120 Z2094 120),(R Z6917 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u124 Z2986 124),Z7471,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4916 u78 78) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1404,Z6302,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z7075,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3418,(R Z7656 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z904,(R (R Z5396 u84 84) u127 127),Z904,Z904⟩,⟨Z1807,(R (R Z6572 u30 30) u31 31),Z1807,Z1807⟩,⟨(R u113 Z2549 113),(R Z7301 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z4076,Z285,Z285⟩,⟨Z1102,Z5980,Z1102,Z1102⟩,⟨Z1982,Z6781,Z1982,Z1982⟩,⟨Z2779,Z7399,Z2779,Z2779⟩⟩,⟨⟨Z402,(R (R Z4557 u32 32) u96 96),Z402,Z402⟩,⟨Z1284,(R Z6170 u16 16),Z1284,Z1284⟩,⟨Z2197,(R Z6936 u92 92),Z2197,Z2197⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7523 u31 31) u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5014 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1491 u30 30),Z6350,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2321 109),Z7114,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R Z7703 u30 30),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7756 u92 92),(R u65 Z22 65)⟩,⟨(R u109 Z660 109),(R (R Z5133 u78 78) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1516,(R Z6410 u92 92),Z1516,Z1516⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z7179 u16 16) u30 30),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z176,Z3794,Z176,Z176⟩,⟨Z982,(R (R Z5610 u32 32) u96 96),Z982,Z982⟩,⟨Z1870,(R Z6616 u31 31),Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z7325 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,(R (R Z4172 u78 78) u112 112),Z341,Z341⟩,⟨Z1134,(R Z6038 u16 16),Z1134,Z1134⟩,⟨Z2032,Z6837,Z2032,Z2032⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7427,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z475,(R Z4735 u84 84),Z475,Z475⟩,⟨Z1327,(R Z6240 u16 16),Z1327,Z1327⟩,⟨(R u43 Z2225 43),Z6987,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3236 u31 31) u64 64),(R Z7590 u92 92),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7784 u30 30),(R u1 Z39 1)⟩,⟨Z752,(R (R Z5248 u32 32) u96 96),Z752,Z752⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6460 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),Z7227,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1000,(R (R (R Z5716 u32 32) u96 96) u127 127),Z1000,Z1000⟩,⟨(R u45 Z1904 45),Z6714,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7344 u16 16) u30 30),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z366,(R Z4292 u84 84),Z366,Z366⟩,⟨(R u23 Z1152 23),Z6088,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2064,(R Z6885 u16 16),Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z7447 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4812 u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1359 u92 92),(R Z6274 u16 16),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2243 43),(R Z7056 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3357,Z7638,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z5373 u32 32) u84 84) u96 96),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1775,Z6528,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R Z7263 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,⟨Z1076,(R Z5890 u16 16),Z1076,Z1076⟩,⟨Z1962,(R Z6764 u16 16),Z1962,Z1962⟩,⟨Z2731,(R (R Z7368 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨Z389,Z4480,Z389,Z389⟩,⟨(R u120 Z1243 120),(R Z6136 u30 30),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6921 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2999,Z7480,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R Z4943 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1410 u92 92),(R Z6310 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2308 45),Z7079,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3434,Z7668,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z908,Z5435,Z908,Z908⟩,⟨(R u107 Z1827 107),(R Z6577 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z7305 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4083 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1111,(R Z5990 u92 92),Z1111,Z1111⟩,⟨Z1987,Z6787,Z1987,Z1987⟩,⟨Z2804,Z7405,Z2804,Z2804⟩⟩,⟨⟨Z406,(R (R Z4564 u32 32) u96 96),Z406,Z406⟩,⟨Z1293,Z6182,Z1293,Z1293⟩,⟨Z2202,Z6944,Z2202,Z2202⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7533 u30 30),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z606,Z5030,Z606,Z606⟩,⟨Z1495,(R Z6362 u92 92),Z1495,Z1495⟩,⟨(R u109 Z2325 109),(R (R Z7137 u30 30) u31 31),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3493,Z7716,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R Z7764 u92 92),(R u65 Z26 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5150 u32 32) u78 78) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6420 u31 31),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3810,Z185,Z185⟩,⟨(R Z986 u84 84),(R (R Z5653 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1878,Z6630,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z7329 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4212,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1138,Z6050,Z1138,Z1138⟩,⟨Z2046,(R Z6846 u92 92),Z2046,Z2046⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7431,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z483,(R Z4768 u84 84),Z483,Z483⟩,⟨Z1340,(R Z6248 u16 16),Z1340,Z1340⟩,⟨(R u107 Z2229 107),(R Z6999 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3321,(R Z7598 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7792 u30 30),(R u1 Z43 1)⟩,⟨Z758,(R (R Z5270 u32 32) u96 96),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6476,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2502 49),(R Z7238 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1004,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R Z6722 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2687 49),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4312 u84 84) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1160 23),(R Z6108 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u120 Z2078 120),(R Z6892 u30 30),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u62 Z2952 62),(R (R Z7453 u30 30) u31 31),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z512,(R (R Z4859 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1381 u31 31),(R Z6282 u16 16),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2249 43),(R Z7062 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3378,(R Z7645 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z6542 u92 92),Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R Z7293 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z268,Z4008,Z268,Z268⟩,⟨(R Z1091 u87 87),Z5958,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,(R (R Z6769 u16 16) u92 92),Z1969,Z1969⟩,⟨(R u62 Z2754 62),(R Z7379 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z393,(R (R Z4514 u32 32) u96 96),Z393,Z393⟩,⟨Z1267,Z6148,Z1267,Z1267⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6926 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7503 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z565,(R (R Z4956 u32 32) u96 96),Z565,Z565⟩,⟨Z1421,(R Z6318 u31 31),Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z7092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,Z7680,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,⟨Z929,(R (R Z5465 u32 32) u96 96),Z929,Z929⟩,⟨Z1837,(R Z6584 u30 30),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4120 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1122,(R Z6000 u31 31),Z1122,Z1122⟩,⟨Z1991,(R Z6797 u30 30),Z1991,Z1991⟩,⟨(R u120 Z2819 120),(R Z7413 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4570 u32 32) u96 96) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1305,(R Z6198 u30 30),Z1305,Z1305⟩,⟨Z2206,Z6960,Z2206,Z2206⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7552,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z5068 u78 78) u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1499,(R Z6369 u31 31),Z1499,Z1499⟩,⟨Z2329,(R Z7142 u30 30),Z2329,Z2329⟩,⟨Z3517,Z7724,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R (R Z7737 u30 30) u92 92),(R u1 Z8 1)⟩,⟨(R u45 Z622 45),(R (R Z5081 u78 78) u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1506,Z6384,Z1506,Z1506⟩,⟨(R u45 Z2334 45),Z7167,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3764,Z163,Z163⟩,⟨Z934,Z5473,Z934,Z934⟩,⟨Z1858,(R Z6594 u30 30),Z1858,Z1858⟩,⟨(R u49 Z2586 49),(R Z7317 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1127,Z6012,Z1127,Z1127⟩,⟨Z1996,Z6812,Z1996,Z1996⟩,⟨(R u120 Z2870 120),Z7419,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z455,(R (R (R Z4587 u32 32) u96 96) u127 127),Z455,Z455⟩,⟨Z1311,Z6218,Z1311,Z1311⟩,⟨(R u43 Z2216 43),Z6971,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7569 u30 30),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R (R Z7773 u30 30) u31 31),(R u65 Z31 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z5182 u78 78) u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1610,Z6438,Z1610,Z1610⟩,⟨(R Z2457 u16 16),(R Z7193 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z192 u84 84),Z3823,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z993,(R (R (R Z5667 u32 32) u96 96) u112 112),Z993,Z993⟩,⟨Z1885,Z6676,Z1885,Z1885⟩,⟨(R Z2651 u56 56),(R Z7336 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z354,Z4220,Z354,Z354⟩,⟨Z1143,(R Z6068 u30 30),Z1143,Z1143⟩,⟨Z2051,(R Z6853 u30 30),Z2051,Z2051⟩,⟨(R u120 Z2889 120),Z7438,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z495,(R Z4790 u84 84),Z495,Z495⟩,⟨Z1351,(R (R Z6258 u16 16) u30 30),Z1351,Z1351⟩,⟨(R u107 Z2235 107),(R Z7005 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3326,Z7613,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,(R Z5321 u84 84),Z776,Z776⟩,⟨Z1756,(R Z6502 u31 31),Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1009,(R (R (R Z5767 u32 32) u96 96) u127 127),Z1009,Z1009⟩,⟨Z1943,(R Z6739 u30 30),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z381,(R (R Z4431 u32 32) u96 96),Z381,Z381⟩,⟨(R (R u23 Z1173 23) u31 31),Z6118,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨(R u120 Z2087 120),(R Z6907 u92 92),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2970 u60 60),(R Z7458 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4867 u32 32) u96 96) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1398,Z6296,Z1398,Z1398⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7071,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3401,(R Z7653 u30 30),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z883,(R Z5390 u84 84),Z883,Z883⟩,⟨(R u43 Z1792 43),(R Z6562 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,(R Z4052 u78 78),Z276,Z276⟩,⟨Z1098,Z5974,Z1098,Z1098⟩,⟨Z1979,(R Z6775 u16 16),Z1979,Z1979⟩,⟨(R u120 Z2772 120),(R Z7389 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z398,(R Z4552 u127 127),Z398,Z398⟩,⟨Z1279,Z6158,Z1279,Z1279⟩,⟨Z2176,Z6933,Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R Z7512 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5002 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1488 u30 30) u31 31),Z6338,(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u109 Z2317 109),Z7111,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,(R Z7693 u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7751 u92 92),(R u65 Z19 65)⟩,⟨(R u45 Z634 45),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1513,Z6402,Z1513,Z1513⟩,⟨(R u45 Z2338 45),(R Z7176 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z167,Z3773,Z167,Z167⟩,⟨(R u23 Z954 23),(R (R Z5598 u32 32) u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1863,(R Z6610 u31 31),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,(R Z4156 u78 78),Z331,Z331⟩,⟨Z1131,Z6022,Z1131,Z1131⟩,⟨Z2020,Z6823,Z2020,Z2020⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7424 u92 92),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z466,(R Z4620 u127 127),Z466,Z466⟩,⟨Z1321,(R Z6234 u16 16),Z1321,Z1321⟩,⟨(R u43 Z2222 43),Z6978,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3232 u64 64),Z7583,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7779 u30 30),(R u1 Z36 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z5201 u84 84),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R Z6454 u92 92),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2490 49),(R Z7217 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z997,(R (R Z5710 u32 32) u96 96),Z997,Z997⟩,⟨Z1889,Z6696,Z1889,Z1889⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7340 u16 16),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z360,(R (R (R Z4276 u32 32) u84 84) u96 96),Z360,Z360⟩,⟨Z1147,Z6080,Z1147,Z1147⟩,⟨Z2058,Z6870,Z2058,Z2058⟩,⟨(R u113 Z2924 113),Z7442,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z505,(R (R Z4798 u84 84) u127 127),Z505,Z505⟩,⟨(R Z1355 u92 92),(R Z6268 u16 16),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2239 107),(R Z7044 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,(R Z7633 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5355 u84 84),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1771,Z6518,Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R Z7255 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,Z3883,Z256,Z256⟩,⟨(R u23 Z1056 23),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1955,(R Z6754 u92 92),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z385,(R (R Z4474 u32 32) u96 96),Z385,Z385⟩,⟨(R u23 Z1207 23),(R Z6130 u92 92),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R Z2097 u112 112),(R Z6918 u16 16),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z2987 124),Z7474,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4927 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1407 u92 92),Z6304,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2300 45),Z7076,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3420,(R Z7657 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z905,(R (R Z5398 u84 84) u112 112),Z905,Z905⟩,⟨(R u107 Z1815 107),(R Z6573 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),(R Z7302 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z4080,Z286,Z286⟩,⟨Z1105,Z5982,Z1105,Z1105⟩,⟨Z1984,Z6782,Z1984,Z1984⟩,⟨(R Z2785 u126 126),Z7400,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z403,(R (R Z4558 u32 32) u96 96),Z403,Z403⟩,⟨Z1286,(R Z6172 u16 16),Z1286,Z1286⟩,⟨Z2198,(R Z6937 u30 30),Z2198,Z2198⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7525 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z593,(R (R Z5015 u32 32) u96 96),Z593,Z593⟩,⟨(R Z1492 u31 31),Z6352,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u109 Z2322 109),Z7126,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R Z7710 u31 31),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z7757 u92 92),(R u65 Z23 65)⟩,⟨(R u109 Z663 109),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1517,(R Z6414 u30 30),Z1517,Z1517⟩,⟨Z2382,(R Z7181 u16 16),Z2382,Z2382⟩⟩,⟨⟨Z178,Z3795,Z178,Z178⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5611 u32 32) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1873,(R Z6618 u31 31),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z7326 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,(R (R Z4188 u78 78) u127 127),Z344,Z344⟩,⟨Z1135,(R Z6040 u16 16),Z1135,Z1135⟩,⟨Z2035,(R (R Z6839 u30 30) u92 92),Z2035,Z2035⟩,⟨(R u120 Z2878 120),Z7428,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z476,(R (R Z4741 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1333 u30 30),(R Z6242 u16 16),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2226 107),Z6990,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3237 u31 31),(R Z7592 u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7787 u30 30),(R u1 Z40 1)⟩,⟨Z753,(R (R Z5258 u32 32) u96 96),Z753,Z753⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6464 u31 31),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),(R Z7228 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1001,(R (R Z5753 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1913,(R Z6715 u16 16),Z1913,Z1913⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7346 u16 16),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z369,(R (R Z4294 u84 84) u112 112),Z369,Z369⟩,⟨(R u23 Z1154 23),Z6092,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2067,Z6886,Z2067,Z2067⟩,⟨(R u113 Z2937 113),(R Z7448 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z509,(R (R Z4828 u32 32) u96 96),Z509,Z509⟩,⟨Z1360,(R Z6276 u16 16),Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R (R Z7058 u16 16) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3359,Z7641,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3682,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5374 u32 32) u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1776,(R (R Z6534 u30 30) u92 92),Z1776,Z1776⟩,⟨Z2522,Z7276,Z2522,Z2522⟩⟩,⟨⟨Z263,(R Z3980 u78 78),Z263,Z263⟩,⟨Z1077,Z5903,Z1077,Z1077⟩,⟨Z1965,(R Z6766 u16 16),Z1965,Z1965⟩,⟨Z2734,(R (R Z7374 u16 16) u31 31),Z2734,Z2734⟩⟩,⟨⟨Z390,Z4492,Z390,Z390⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z6138 u31 31),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6922 u16 16) u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3011 43),Z7486,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4944 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1411 u92 92),(R Z6312 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2309 45),(R Z7085 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3451,Z7673,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z147,Z3735,Z147,Z147⟩,⟨Z926,(R (R Z5444 u32 32) u96 96),Z926,Z926⟩,⟨(R u107 Z1828 107),(R Z6578 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),(R Z7307 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4084 u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R Z5992 u92 92),Z1114,Z1114⟩,⟨Z1988,Z6788,Z1988,Z1988⟩,⟨(R u23 Z2805 23),Z7406,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4566 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,Z6186,Z1301,Z1301⟩,⟨Z2203,(R Z6950 u30 30),Z2203,Z2203⟩,⟨Z3105,(R Z7534 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z609,(R (R Z5057 u78 78) u84 84),Z609,Z609⟩,⟨Z1496,(R Z6364 u92 92),Z1496,Z1496⟩,⟨(R u109 Z2326 109),(R Z7138 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,Z7718,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z7769 u30 30) u31 31),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6422,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3811,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z988 u87 87),(R (R Z5663 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1879,Z6638,Z1879,Z1879⟩,⟨Z2626,(R Z7330 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4213 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1139,Z6052,Z1139,Z1139⟩,⟨Z2047,(R Z6849 u30 30),Z2047,Z2047⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7432,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z484,Z4769,Z484,Z484⟩,⟨Z1341,(R Z6252 u16 16),Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R (R Z7001 u30 30) u31 31),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R Z7599 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7810 u31 31),(R u1 Z44 1)⟩,⟨Z772,(R (R Z5271 u32 32) u96 96),Z772,Z772⟩,⟨Z1731,Z6478,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z7239 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3875,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1005,(R (R (R Z5760 u32 32) u96 96) u127 127),Z1005,Z1005⟩,⟨(R u109 Z1930 109),Z6725,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4323,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1161 23),Z6110,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2079,Z6895,Z2079,Z2079⟩,⟨(R u62 Z2953 62),(R Z7454 u30 30),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4860 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1382 u31 31),(R Z6284 u16 16),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2251 43),(R Z7063 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3380,(R Z7646 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z5381 u32 32) u84 84) u96 96) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R Z6550 u92 92),Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R Z7294 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z270,(R (R Z4010 u32 32) u96 96),Z270,Z270⟩,⟨Z1093,Z5960,Z1093,Z1093⟩,⟨Z1970,(R (R Z6770 u16 16) u30 30),Z1970,Z1970⟩,⟨(R Z2757 u56 56),(R Z7381 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z394,(R (R Z4515 u32 32) u96 96),Z394,Z394⟩,⟨Z1270,Z6150,Z1270,Z1270⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6927 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3019 43),(R Z7504 u31 31),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z568,Z4960,Z568,Z568⟩,⟨Z1427,(R Z6320 u31 31),Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R Z7098 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,⟨(R Z930 u84 84),(R (R Z5466 u32 32) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1849,(R Z6586 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R (R Z7312 u16 16) u31 31),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4124 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1123,Z6002,Z1123,Z1123⟩,⟨Z1992,(R Z6798 u31 31),Z1992,Z1992⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7414 u30 30),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1306,(R Z6202 u31 31),Z1306,Z1306⟩,⟨(R u43 Z2210 43),(R Z6961 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3121 45),Z7554,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z5076 u78 78) u84 84),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1500,(R Z6370 u31 31),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z7152,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3521,Z7725,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33819 ok33819)
