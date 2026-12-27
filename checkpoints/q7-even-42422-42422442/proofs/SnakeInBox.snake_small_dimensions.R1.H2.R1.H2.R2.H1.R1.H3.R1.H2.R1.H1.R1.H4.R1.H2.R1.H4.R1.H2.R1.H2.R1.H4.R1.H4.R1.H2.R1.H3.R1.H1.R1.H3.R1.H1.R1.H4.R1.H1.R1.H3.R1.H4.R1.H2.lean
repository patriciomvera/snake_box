import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s29985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 94569274605596) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485861384) (lf 1062965522482430002) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257833) (lf 130854635290686) (lf 15638257833) (lf 15638257833))) (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 8855301933377975222302) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965257) (lf 90169080578056) (lf 7583965257) (lf 7583965257)) (lf 62129856946257)) (node (node (lf 7748434236364146507923) (lf 954870334661230632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 1008922876307046484) (lf 16443138197) (lf 16443138197)) (node (lf 14564368585) (lf 1071944681774759950) (lf 14564368585) (lf 14564368585)) (lf 135256306679992)) (node (node (lf 1302683) (lf 927825091356753944) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 1004399483054063624) (lf 1581247) (lf 1581247)) (node (lf 1013431976714698912) (lf 8560226089090658467876) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522841))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 89464347826477860678582280) (lf 139649520484380) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262138234951729288) (lf 129756533588076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603)) (node (node (lf 11476787339) (lf 1135014318682636312) (lf 11476787339) (lf 11476787339)) (node (lf 16040583345) (lf 9298167906335885885470) (lf 16040583345) (lf 16040583345)) (node (lf 1080987069898670280) (lf 1044938476770623496) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507191877809)) (node (node (lf 14295441557) (lf 131954482970736) (lf 14295441557) (lf 14295441557)) (node (lf 3825623079) (lf 7822347334334842257472) (lf 3825623079) (lf 3825623079)) (node (lf 614427) (lf 114359142055956) (lf 614427) (lf 614427)) (lf 2056435)) (node (node (lf 88521357582479) (lf 7084306412609045069848) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047669808) (lf 950363984509779982) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 96768432144426) (lf 1892515) (lf 1892515)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222793) (lf 1080977167783411740) (lf 101716705222793) (lf 101716705222793)) (node (lf 12249052440094292082700) (lf 1099008065611399276) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 132507057823917)) (node (node (lf 1171471) (lf 116561319460892) (lf 1171471) (lf 1171471)) (node (lf 1071961176731336846) (lf 8265006128515753967656) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9002984002601856041108) (lf 7231790286609372577804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007157)) (node (node (lf 10330573011789929414664) (lf 1144019869408149568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526441) (lf 8855392028460266979400) (lf 12953526441) (lf 12953526441)) (node (lf 794717) (lf 12349341752) (lf 794717) (lf 794717)) (lf 14093884496544902398014)) (node (node (lf 1008911880453079192) (lf 7600923333064909127704) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663171) (lf 14966816928) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 107763951239216) (lf 15906709733) (lf 15906709733)) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 7822176178857304195102) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 78074452492296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735787)) (node (node (lf 5435940873) (lf 927848736225869854) (lf 5435940873) (lf 5435940873)) (node (lf 132504104607917) (lf 900825490133680192) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 12617613324) (lf 2023635) (lf 2023635)) (lf 139104664461525)) (node (node (lf 119307817394313) (lf 1135030264486920288) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004373065121946) (lf 9298167936022699835476) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 778271) (lf 6494001601647080685604) (lf 778271) (lf 778271)) (lf 3547567)) (node (node (lf 11342749829) (lf 8855446045267516456984) (lf 11342749829) (lf 11342749829)) (node (lf 15503794375) (lf 950360687585460262) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 107764488110136) (lf 16040927463) (lf 16040927463)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3539279) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 954855485616750620) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 116011094704184) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 8707908152260916215888) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793297612932) (lf 734173610880778264) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707655931444491223180) (lf 8855337962174994251806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 925777) (lf 8560036922513145774088) (lf 925777) (lf 925777)) (lf 62129856716849)) (node (node (lf 46731190509587) (lf 1135014319756378152) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416491669) (lf 1080987067414872160) (lf 12416491669) (lf 12416491669)) (node (lf 1843417) (lf 96766553096206) (lf 1843417) (lf 1843417)) (lf 134155989614776)) (node (node (lf 10478164980977407000588) (lf 1134990677302804504) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 950367282642059272) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 7674638259462424887334) (lf 876647) (lf 876647)) (lf 3473693))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1008911876090232860) (lf 92919941079177) (lf 92919941079177)) (node (lf 647243) (lf 1728700) (lf 647243) (lf 647243)) (lf 16040943819)) (node (node (lf 1155085) (lf 92369915805724) (lf 1155085) (lf 1155085)) (node (lf 16040419495) (lf 9372080983420424912926) (lf 16040419495) (lf 16040419495)) (node (lf 1728707) (lf 107761266884616) (lf 1728707) (lf 1728707)) (lf 132506789224625)) (node (node (lf 2080579607) (lf 139651064365182) (lf 2080579607) (lf 2080579607)) (node (lf 7986421799) (lf 9371873836529263165504) (lf 7986421799) (lf 7986421799)) (node (lf 1810635) (lf 1071946882005975076) (lf 1810635) (lf 1810635)) (lf 1711436586065756268)) (node (node (lf 8191210140627843104918) (lf 8855193843688383250456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171361) (lf 950357387842568212) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 129753781469226) (lf 1990851) (lf 1990851)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 1080980466318344220) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249124504285802430476) (lf 15973736558) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1080994218402152620)) (node (node (lf 10671480971) (lf 131952334995484) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446953) (lf 8855337967672552390696) (lf 62126769446953) (lf 62126769446953)) (node (lf 729111) (lf 1062937482385784844) (lf 729111) (lf 729111)) (lf 1675403390463279188)) (node (node (lf 10330573028832560971784) (lf 1135017070347386952) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515689) (lf 9371954905720602493000) (lf 1515689) (lf 1515689)) (node (lf 8389369941) (lf 1540256) (lf 8389369941) (lf 8389369941)) (lf 1148555360443678942)) (node (node (lf 352291) (lf 9371810764144247308312) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 950357388916310052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 114361021104176) (lf 16443613413) (lf 16443613413)) (lf 3277107))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 1925291) (lf 9371702681051725103134) (lf 1925291) (lf 1925291)) (node (lf 1712209) (lf 747685508200841224) (lf 1712209) (lf 1712209)) (lf 16175194343)) (node (node (lf 5436219405) (lf 1008913529518686238) (lf 5436219405) (lf 5436219405)) (node (lf 1378164161560985618) (lf 1080969475228827712) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023623) (lf 8707745985290935238668) (lf 2023623) (lf 2023623)) (lf 1040503)) (node (node (lf 7969714099905612644488) (lf 1135039058432458864) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559213) (lf 9372081013107238862932) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 8560036937906308562980) (lf 1826975) (lf 1826975)) (lf 3440913)) (node (node (lf 8412490009117514285188) (lf 9372026936926361485336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 1098994318696153126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 12752224318) (lf 16040911015) (lf 16040911015)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 1144006672784883740) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 1062965522885083192) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 129756331606096) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 107213927677976) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 8855364983772758523934) (lf 11879669927) (lf 11879669927)) (node (lf 7584096337) (lf 7010555456314998652936) (lf 7584096337) (lf 7584096337)) (lf 62129454063665)) (node (node (lf 83418980732527781374738436) (lf 109962706092067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443220117) (lf 1144046258291196016) (lf 16443220117) (lf 16443220117)) (node (lf 1777817) (lf 114358739402766) (lf 1777817) (lf 1777817)) (lf 8523833451)) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 14161084424) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 101166210285606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 927851479636181020) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053955576127045770) (lf 14161576004) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 68727060930667)) (node (node (lf 106501) (lf 105557411520540) (lf 106501) (lf 106501)) (node (lf 12819161231) (lf 954857690277511208) (lf 12819161231) (lf 12819161231)) (node (lf 64327135043605) (lf 129751499767816) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919390896)) (node (node (lf 10671562903) (lf 927848738507571264) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544570589206) (lf 9371900858127027437632) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056403) (lf 11141382182) (lf 2056403) (lf 2056403)) (lf 1139548161054703836)) (node (node (lf 106113677910169) (lf 900814493675225112) (lf 106113677910169) (lf 106113677910169)) (node (lf 869299194305118368) (lf 950367283447365652) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 8560118009296671146032) (lf 7852597349) (lf 7852597349)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 1135030259721961500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929465358) (lf 6789032397843495747592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1957999)) (node (node (lf 113810124955783) (lf 138551552344092) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686313) (lf 9298113868637915480104) (lf 11879686313) (lf 11879686313)) (node (lf 581655) (lf 91268860657676) (lf 581655) (lf 581655)) (lf 2007283)) (node (node (lf 101715631349911) (lf 1135020368882270286) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526425) (lf 9298113889528636407886) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 1071964474192019524) (lf 8389369885) (lf 8389369885)) (lf 9408965512754617893054)) (node (node (lf 1400995) (lf 7822347312344609701912) (lf 1400995) (lf 1400995)) (node (lf 954873085387358340) (lf 950367284521107492) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 8781713125362212110384) (lf 16443547813) (lf 16443547813)) (lf 3178809))) (node (node (node (lf 4899151881) (lf 3506557) (lf 4899151881) (lf 4899151881)) (node (lf 103915460059301) (lf 1008900885134966814) (lf 103915460059301) (lf 103915460059301)) (node (lf 663631) (lf 936836692550746120) (lf 663631) (lf 663631)) (lf 17114718443)) (node (node (lf 1225023082331226124) (lf 1135014319085289502) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12685090995) (lf 1080973873275338824) (lf 12685090995) (lf 12685090995)) (node (lf 1777753) (lf 114358605185036) (lf 1777753) (lf 1777753)) (lf 17114783987)) (node (node (lf 7969822190145161560200) (lf 1144046259834699888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091053) (lf 9372081028500401651824) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 7674638258362913259556) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178773)) (node (node (lf 15503532199) (lf 864777994168942620) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874309) (lf 1044957720908464176) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 15570796648) (lf 1908841) (lf 1908841)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 116559775957020) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 116011228954686) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960523) (lf 130857453863016) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 954870333587488792) (lf 10403029131) (lf 10403029131)) (node (lf 12819243175) (lf 8855392005370522796062) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353737) (lf 96766150443016) (lf 132506252353737) (lf 132506252353737)) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 123156845821987) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675520901268) (lf 8265042170506912530496) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 680011) (lf 1071944682177413140) (lf 680011) (lf 680011)) (lf 2072827)) (node (node (lf 10551960982613777367054) (lf 8855148807692109463576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 950349690858405902) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 107763280150566) (lf 1876131) (lf 1876131)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289445) (lf 1135017065582231580) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436383245) (lf 1071984268823871592) (lf 5436383245) (lf 5436383245)) (lf 139104396091627)) (node (node (lf 94567463469188) (lf 109962102112284) (lf 94567463469188) (lf 94567463469188)) (node (lf 855780697633505422) (lf 1144008874627416104) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134704470204565) (lf 7010402336126691033100) (lf 134704470204565) (lf 134704470204565)) (lf 111830139851395719213236274)) (node (node (lf 711652314142883974) (lf 1080969474624847936) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543129) (lf 9298239982621621616704) (lf 4362543129) (lf 4362543129)) (node (lf 2056347) (lf 103365905481776) (lf 2056347) (lf 2056347)) (lf 9335178535360133824700)) (node (node (lf 105563922088088) (lf 1080958478770372632) (lf 105563922088088) (lf 105563922088088)) (node (lf 1597507) (lf 1098994317488193556) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1071960077219250224) (lf 7315693605) (lf 7315693605)) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 1342130965958639626) (lf 1144052852273938460) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858267791) (lf 76974940848136) (lf 114912858267791) (lf 114912858267791)) (lf 69826438324303)) (node (node (lf 1006739465) (lf 107213927727134) (lf 1006739465) (lf 1006739465)) (node (lf 16174686377) (lf 9371954888128416448552) (lf 16174686377) (lf 16174686377)) (node (lf 1777863) (lf 8707655913298387664908) (lf 1777863) (lf 1777863)) (lf 2072821)) (node (node (lf 119307817394325) (lf 1080980471888609364) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819259547) (lf 9371954909019137376334) (lf 12819259547) (lf 12819259547)) (node (lf 138553499295956) (lf 1071986464424575084) (lf 138553499295956) (lf 138553499295956)) (lf 3285391)) (node (node (lf 1315106069458231330) (lf 8265096191712208519192) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1630279) (lf 1071972720797663268) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 12617924658) (lf 7449944167) (lf 7449944167)) (lf 3440961))) (node (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125901) (lf 7379562407478526738462) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 6493992579054663139336) (lf 62128917192783) (lf 62128917192783)) (lf 17114718415)) (node (node (lf 3422724115) (lf 107213927809064) (lf 3422724115) (lf 3422724115)) (node (lf 12685041829) (lf 1008919577772163150) (lf 12685041829) (lf 12685041829)) (node (lf 6510288969) (lf 134149814779916) (lf 6510288969) (lf 6510288969)) (lf 16443580601)) (node (node (lf 1946378251) (lf 756688302966538264) (lf 1946378251) (lf 1946378251)) (node (lf 4362592287) (lf 116009215262728) (lf 4362592287) (lf 4362592287)) (node (lf 123709622460577) (lf 101166076067876) (lf 123709622460577) (lf 123709622460577)) (lf 3408153)) (node (node (lf 26940786663461) (lf 1008893184392282140) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 116011094655026) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 107764890763326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 864783491727163420) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 1071972721737187378) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 114362363281476) (lf 16175145189) (lf 16175145189))) (node (node (lf 756688309476966532) (lf 13086515228) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 9298023791147809767454) (lf 130303739076749) (lf 130303739076749)) (node (lf 663625) (lf 6494001586253917896712) (lf 663625) (lf 663625)) (lf 62129856946225)) (node (node (lf 1220629) (lf 1008913530189774888) (lf 1220629) (lf 1220629)) (node (lf 12685090981) (lf 1080980470345105492) (lf 12685090981) (lf 12685090981)) (node (lf 1777877) (lf 10738581518) (lf 1777877) (lf 1777877)) (lf 135256306548920)) (node (node (lf 1269907) (lf 954846689523630104) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 950357387037261832) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976446263456) (lf 114360215797796) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375389))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 900825483422728220) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 130856045215854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091)) (node (node (lf 13624270987) (lf 1144003925751349272) (lf 13624270987) (lf 13624270987)) (node (lf 16040468623) (lf 9371954882630858309662) (lf 16040468623) (lf 16040468623)) (node (lf 131956429430984) (lf 12617580552) (lf 131956429430984) (lf 131956429430984)) (lf 132507057856721)) (node (node (lf 14295408773) (lf 138550009159804) (lf 14295408773) (lf 14295408773)) (node (lf 4228325415) (lf 8265069192104676802624) (lf 4228325415) (lf 4228325415)) (node (lf 1007643) (lf 130851816718356) (lf 1007643) (lf 1007643)) (lf 2056427)) (node (node (lf 105014166282391) (lf 7379454317788934766616) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926222979120) (lf 14161133582) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 12617859114) (lf 1990891) (lf 1990891)) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 128105521225897) (lf 1135020364117164060) (lf 128105521225897) (lf 128105521225897)) (node (lf 12249124497688330010636) (lf 15839420524) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 139104396091565)) (node (node (lf 2080497675) (lf 123156241842204) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176328683662) (lf 8855301938875533361192) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329415253)) (node (node (lf 10330573028832560988180) (lf 1144021520621748288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 9298113886230101524552) (lf 12953526425) (lf 12953526425)) (node (lf 8389402717) (lf 104466222415934) (lf 8389402717) (lf 8389402717)) (lf 14093884496544365527102)) (node (node (lf 123158188531864) (lf 8265006119719660945432) (lf 123158188531864) (lf 123158188531864)) (node (lf 1613893) (lf 1826976) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8560226095687728234544) (lf 16443580645) (lf 16443580645)) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 8264898036627138740254) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 7231790284410349322248) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192090831)) (node (node (lf 5436219407) (lf 954852741804097566) (lf 5436219407) (lf 5436219407)) (node (lf 132504104607913) (lf 927847087897952320) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 7674701295563557027852) (lf 1728663) (lf 1728663)) (lf 16980549861)) (node (node (lf 119309428072601) (lf 1144037461594194016) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126003272882405530) (lf 9371954912317672259668) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1843423) (lf 6789149506826970382372) (lf 1843423) (lf 1843423)) (lf 3293449)) (node (node (lf 15369314469) (lf 9298167903037351002136) (lf 15369314469) (lf 15369314469)) (node (lf 13490512007) (lf 116011094556710) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 8781587028970692018232) (lf 16577798375) (lf 16577798375)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1008898681950502940) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 950363987328352312) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145129) (lf 8781695128555888640080) (lf 16175145129) (lf 16175145129))) (node (node (lf 900812294652502150) (lf 878288798956634136) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707709976289488486540) (lf 9298059819944828796958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 91268592222216) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695761)) (node (node (lf 46731190542357) (lf 1144021519011135528) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443187365) (lf 1135030262943416416) (lf 16443187365) (lf 16443187365)) (node (lf 15101272217) (lf 12617629710) (lf 15101272217) (lf 15101272217)) (lf 2056315)) (node (node (lf 1279072873654468628) (lf 1143997876691763224) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200686117023) (lf 1044951121154342920) (lf 140200686117023) (lf 140200686117023)) (node (lf 942183) (lf 8560081975002093977638) (lf 942183) (lf 942183)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 1080969471201902620) (lf 128104447402149) (lf 128104447402149)) (node (lf 614411) (lf 1540191) (lf 614411) (lf 614411)) (lf 16040943787)) (node (node (lf 1946263563) (lf 107213658325020) (lf 1946263563) (lf 1946263563)) (node (lf 12819193999) (lf 864785697729937448) (lf 12819193999) (lf 12819193999)) (node (lf 1990867) (lf 8781587002582412951560) (lf 1990867) (lf 1990867)) (lf 1085498367919587536)) (node (node (lf 204823) (lf 900825489529700416) (lf 204823) (lf 204823)) (node (lf 4228276263) (lf 8265096213702441074752) (lf 4228276263) (lf 4228276263)) (node (lf 2056413) (lf 11007164452) (lf 2056413) (lf 2056413)) (lf 1711436586065756252)) (node (node (lf 8191210140627843104910) (lf 9297915701458217795608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288670369) (lf 950360686377500692) (lf 106115288670369) (lf 106115288670369)) (node (lf 1597603) (lf 130853293113386) (lf 1597603) (lf 1597603)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123428) (lf 1135023662652096540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 5239505895649074839560) (lf 1695823) (lf 1695823)) (lf 1135039063399415980)) (node (node (lf 113810124955787) (lf 131948912074780) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703081) (lf 7822347321140702724136) (lf 7583703081) (lf 7583703081)) (node (lf 974931) (lf 1071944681640542220) (lf 974931) (lf 974931)) (lf 1675407238955302996)) (node (node (lf 88520954929301) (lf 1144024269602144328) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515673) (lf 9372081006510169096264) (lf 1515673) (lf 1515673)) (node (lf 6241820701) (lf 1044939577892864062) (lf 6241820701) (lf 6241820701)) (lf 1148555360443547838)) (node (node (lf 417827) (lf 8855337958876459368472) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 950360687451242532) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 8707908134668730171440) (lf 15906676933) (lf 15906676933)) (lf 3359031))) (node (node (node (lf 1677795335) (lf 3416479) (lf 1677795335) (lf 1677795335)) (node (lf 97318390292645) (lf 864785697058848798) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 792721504474628104) (lf 5436465225) (lf 5436465225)) (lf 140203907735759)) (node (node (lf 5436219401) (lf 1080953531370700830) (lf 5436219401) (lf 5436219401)) (node (lf 1466515) (lf 1135012670757371968) (lf 1466515) (lf 1466515)) (node (lf 1630359) (lf 107761535320076) (lf 1630359) (lf 1630359)) (lf 2023667)) (node (node (lf 7969822190145161576596) (lf 1135039055815114819) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980123837) (lf 9298240000213807661152) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 91270471270436) (lf 1843297) (lf 1843297)) (lf 3457297)) (node (node (lf 1368103) (lf 9372080980121890029592) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 14161330214) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 13154877508) (lf 16577781927) (lf 16577781927)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 105564659515420) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 1071972722139840568) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 130855843250256) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 878307490654584856) (lf 2885787659) (lf 2885787659)) (node (lf 12819243179) (lf 9298086841542593069086) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573321) (lf 7231916385199915925512) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488510992464)) (node (node (lf 10182981044251920580612) (lf 113262785298510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 1144052855360962684) (lf 16443023509) (lf 16443023509)) (node (lf 761931) (lf 129751902421006) (lf 761931) (lf 761931)) (lf 17114833147)) (node (node (lf 10551960965571011592206) (lf 7600770210677578252312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 116011094343692) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 936852087726800934) (lf 1892581) (lf 1892581)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 954873077803057180) (lf 128105521160359) (lf 128105521160359)) (node (lf 5033730061) (lf 1062965524495695952) (lf 5033730061) (lf 5033730061)) (lf 68727060930661)) (node (node (lf 237581) (lf 105564055535644) (lf 237581) (lf 237581)) (node (lf 16040583335) (lf 1008900885806055464) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632900) (lf 134149546344456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367650955440)) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544167936022) (lf 8855446067257749012544) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1728667) (lf 103365502828586) (lf 1728667) (lf 1728667)) (lf 1139548161054703804)) (node (node (lf 123705863954585) (lf 927836091439497240) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194305052832) (lf 1044951121959649300) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258181) (lf 101166881374256) (lf 7047258181) (lf 7047258181)) (lf 3195179))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 1144037459110920220) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 846753704886501384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826572574827)) (node (node (lf 13892706439) (lf 139651063988252) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 9371900844932887904296) (lf 12953460909) (lf 12953460909)) (node (lf 974871) (lf 846773496364531724) (lf 974871) (lf 974871)) (lf 139104664576213)) (node (node (lf 101715094462601) (lf 1144027568137027662) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 9371900865823608832078) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 13154648132) (lf 15101305045) (lf 15101305045)) (lf 3162371)) (node (node (lf 1466531) (lf 8855364980474223640600) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 1044951123033391140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 129754184122416) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 4899282953) (lf 3539325) (lf 4899282953) (lf 4899282953)) (node (lf 95119232770189) (lf 1080958479173025822) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 1044923083607834632) (lf 53331750412361) (lf 53331750412361)) (lf 16040943823)) (node (node (lf 1225023082331226120) (lf 1144003926154002462) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12416606373) (lf 1135017068803883080) (lf 12416606373) (lf 12416606373)) (node (lf 6510288981) (lf 127552744914956) (lf 6510288981) (lf 6510288981)) (lf 17114783975)) (node (node (lf 1269787) (lf 1144052854756982908) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 630578720192692232) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 8560081973902582349860) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227925)) (node (node (lf 15503515783) (lf 900806791724777500) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 14161412144) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 15839232108) (lf 62129453998121) (lf 62129453998121)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 123156845821980) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769540) (lf 116011631607876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 130857722298476) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 1008913529116033048) (lf 11476770955) (lf 11476770955)) (node (lf 11879637135) (lf 9298113863140357341214) (lf 11879637135) (lf 11879637135)) (node (lf 123159329751240) (lf 846777894142672904) (lf 123159329751240) (lf 123159329751240)) (lf 132507192107241)) (node (node (lf 14295408787) (lf 123156846370912) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476094877844) (lf 8855337980866691924032) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1007699) (lf 93468420816916) (lf 1007699) (lf 1007699)) (lf 17114816755)) (node (node (lf 88521357615255) (lf 9297870665461944008728) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441187619047669808) (lf 950357387439915022) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 8560226090190170095654) (lf 1925351) (lf 1925351)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 1144024264971190300) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529741) (lf 1099005866588143720) (lf 7315529741) (lf 7315529741)) (lf 132507057873069)) (node (node (lf 11543879818) (lf 109964249595932) (lf 11543879818) (lf 11543879818)) (node (lf 1071961176731369638) (lf 7379562412976084877352) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9003002018649834406084) (lf 7674485122781442850828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662515)) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 9372026958916594040896) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956932425629850) (lf 936845490254381104) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1139544861982818492)) (node (node (lf 123156108132504) (lf 1135001674298916888) (lf 123156108132504) (lf 123156108132504)) (node (lf 565315) (lf 14161182740) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 12617908272) (lf 7852564549) (lf 7852564549)) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3228021) (lf 10134560903) (lf 10134560903)) (node (lf 1342130965958639626) (lf 774711505487986718) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405666967695) (lf 720654014831771656) (lf 131405666967695) (lf 131405666967695)) (lf 69826438291535)) (node (node (lf 3288457229) (lf 864780749256523806) (lf 3288457229) (lf 3288457229)) (node (lf 16174817457) (lf 9298239969427482083368) (lf 16174817457) (lf 16174817457)) (node (lf 2023641) (lf 96766418878476) (lf 2023641) (lf 2023641)) (lf 16443547861)) (node (node (lf 101715094446217) (lf 1144030866671910996) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295240175770) (lf 9372026966613175435342) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794719) (lf 1099008062188847212) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 10773348921001831055364) (lf 8855392002071987912728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302198343) (lf 1098994318561935396) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 936852088934760504) (lf 7047274535) (lf 7047274535)) (lf 3473729))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 7600923336363444011038) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 6789140484234552836104) (lf 6510223439) (lf 6510223439)) (lf 9372026984762366017742)) (node (node (lf 3422773267) (lf 864783498371137576) (lf 3422773267) (lf 3422773267)) (node (lf 16443220147) (lf 1080977171810222158) (lf 16443220147) (lf 16443220147)) (node (lf 6510288921) (lf 792721504877281294) (lf 6510288921) (lf 6510288921)) (lf 16443449529)) (node (node (lf 2080595979) (lf 94568200765464) (lf 2080595979) (lf 2080595979)) (node (lf 8523358271) (lf 950349690455752712) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764496) (lf 936852087592583204) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424537)) (node (node (lf 31338833174565) (lf 1080950779503951900) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 950363986925699122) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 8560226103384309628990) (lf 16175145191) (lf 16175145191)) (lf 3440973))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 900812289282998300) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 1098994319501459506) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 129755526299716) (lf 15638241481) (lf 15638241481))) (node (node (lf 900803497552822404) (lf 138551552344099) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 9371810767442782191646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7584096337) (lf 6789149491433807593480) (lf 7584096337) (lf 7584096337)) (lf 62129856913489)) (node (node (lf 15944596496403) (lf 1134999473395925027) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685090965) (lf 1135023665873649748) (lf 12685090965) (lf 12685090965)) (node (lf 14564368537) (lf 7010555459613533536270) (lf 14564368537) (lf 14564368537)) (lf 1108019664322756792)) (node (node (lf 1269899) (lf 1008889885857382424) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 950360685572194312) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 127554355527716) (lf 876645) (lf 876645)) (lf 3391773))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 927847081589604380) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443753096) (lf 134154580099188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726059)) (node (node (lf 13624500363) (lf 1144021517937393688) (lf 13624500363) (lf 13624500363)) (node (lf 12819194023) (lf 9298239963929923944478) (lf 12819194023) (lf 12819194023)) (node (lf 696403) (lf 104462731952136) (lf 696403) (lf 696403)) (lf 132507057856689)) (node (node (lf 954846693886673028) (lf 138551552737404) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228325399) (lf 8855365002464456196160) (lf 4228325399) (lf 4228325399)) (node (lf 104576584825608356753915930) (lf 747687708834709540) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 105014166282383) (lf 7822176175558769311768) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421857) (lf 950349691261059092) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925315) (lf 107763548586026) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 1144027563506122780) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124504285802479628) (lf 1099009165123027054) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 139104127590573)) (node (node (lf 2080497671) (lf 123158389325852) (lf 2080497671) (lf 2080497671)) (node (lf 1450033) (lf 9298023796645367906344) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 882793497290637324) (lf 729159) (lf 729159)) (lf 68727329300565)) (node (node (lf 84628054252196339615170568) (lf 954873085252239432) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581241) (lf 9371900862525073948744) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 114361827065936) (lf 6510321693) (lf 6510321693)) (lf 14093884494345342271550)) (node (node (lf 303139) (lf 8855301930079440338968) (lf 303139) (lf 303139)) (node (lf 5704851525) (lf 950350791846445092) (lf 5704851525) (lf 5704851525)) (node (lf 15638241477) (lf 8707800048277673082928) (lf 15638241477) (lf 15638241477)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 8855193846986918133790) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125265038) (lf 8559955857719852957704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194347)) (node (node (lf 3288440841) (lf 954870333990141982) (lf 3288440841) (lf 3288440841)) (node (lf 1080969475564863656) (lf 954868685662224448) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023647) (lf 104463000387596) (lf 2023647) (lf 2023647)) (lf 16980549845)) (node (node (lf 119309428007049) (lf 1144037463741677664) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372394033306) (lf 9298239993616737894484) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827023) (lf 846768000416923684) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 11611185285) (lf 9371954879332323426328) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 950367284655325222) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 127555697705016) (lf 15638257863) (lf 15638257863)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 1080956277062172700) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013061) (lf 950367285863284792) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789159081) (lf 127557308317776) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900812294652502148) (lf 878294296514854936) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709974640019669132) (lf 9371846796239801221150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 6789194527430081380360) (lf 6510223433) (lf 6510223433)) (lf 62129722695729)) (node (node (lf 46730922074117) (lf 105564660326464) (lf 46730922074117) (lf 46730922074117)) (node (lf 12684927125) (lf 1144037462198173792) (lf 12684927125) (lf 12684927125)) (node (lf 1777865) (lf 107761669537806) (lf 1777865) (lf 1777865)) (lf 8523849851)) (node (node (lf 1279072873654468620) (lf 6198817661073102192664) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564831) (lf 1044957718224109576) (lf 1564831) (lf 1564831)) (node (lf 942187) (lf 96768163708966) (lf 942187) (lf 942187)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 1135012667535654940) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772278987) (lf 1827004) (lf 15772278987) (lf 15772278987)) (lf 9224444023324234301610)) (node (node (lf 106507) (lf 11544059932) (lf 106507) (lf 106507)) (node (lf 16040583339) (lf 900814494748966952) (lf 16040583339) (lf 16040583339)) (node (lf 1728659) (lf 114358336749576) (lf 1728659) (lf 1728659)) (lf 1085498367919587504)) (node (node (lf 253975) (lf 900827140743299136) (lf 253975) (lf 253975)) (node (lf 11437512784544570687510) (lf 8855392024062220468288) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810587) (lf 103365234393126) (lf 1810587) (lf 1810587)) (lf 1711436586065690716)) (node (node (lf 8191210140627843072142) (lf 9371702677753190219800) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7121298999747529801888) (lf 116011094409236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8929278100447367282850) (lf 134151828045866) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 1144030862041055260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465414) (lf 720652915320127496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135037413930598572)) (node (node (lf 13892706443) (lf 131954482479132) (lf 13892706443) (lf 13892706443)) (node (lf 7583834161) (lf 8265096200508301541416) (lf 7583834161) (lf 7583834161)) (node (lf 778263) (lf 10738565132) (lf 778263) (lf 778263)) (lf 16980549875)) (node (node (lf 101715094462613) (lf 954876383787122766) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 8265096221399022469198) (lf 106115288604825) (lf 106115288604825)) (node (lf 1024093) (lf 12751994942) (lf 1024093) (lf 1024093)) (lf 1148555359906676926)) (node (node (lf 1351843) (lf 9298059816646293913624) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 116011094540324) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 8781695110963702595632) (lf 15906676901) (lf 15906676901)) (lf 3424567))) (node (node (node (lf 22541666164743) (lf 3441021) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318390292621) (lf 900814494077878302) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 103364831543304) (lf 6510223439) (lf 6510223439)) (lf 17114734831)) (node (node (lf 1225005487863463944) (lf 1080971123556745246) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1990835) (lf 1144019870012129344) (lf 1990835) (lf 1990835)) (node (lf 2023575) (lf 8707800028486463782924) (lf 2023575) (lf 2023575)) (lf 2089207)) (node (node (lf 7969822186296669536392) (lf 1135039060579942512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548461) (lf 9372026976508780085344) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 6789194542823244169252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490065)) (node (node (lf 10847144904496058220550) (lf 756691601501437980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 14161362986) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1044949475376562256) (lf 15503777959) (lf 15503777959)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 109962706092060) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1098994319904112696) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8781713156148537688168) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 900827138058944536) (lf 2885804043) (lf 2885804043)) (node (lf 11879669903) (lf 9371873817837565493278) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595529) (lf 7674638242969750470664) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510795824)) (node (node (lf 10182981046451145187332) (lf 116559776604244) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 846777896962130068) (lf 7600959383852160712768) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1007709) (lf 130851414065166) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 10551960982613777399830) (lf 7822131139562495524888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 950373879980359692) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1044938478783889446) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 1008916274136809500) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315480589) (lf 14161674320) (lf 7315480589) (lf 7315480589)) (lf 7584194661)) (node (node (lf 94567463469188) (lf 105557613084700) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040386703) (lf 1080958479844114472) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 720654015100207116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085497268139327664)) (node (node (lf 10671546515) (lf 1008911880586788928) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1071950180540858410) (lf 2056395) (lf 2056395)) (lf 1139548161054572732)) (node (node (lf 123708011454623) (lf 954857689203769368) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194036617376) (lf 1062965520469164052) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258149) (lf 936852088397889584) (lf 7047258149) (lf 7047258149)) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (node (lf 163830118498314) (lf 1135039055815114780) (lf 163830118498314) (lf 163830118498314)) (node (lf 100949364644899552838074382) (lf 7010393326728413020168) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574823)) (node (node (lf 13892837519) (lf 878294296917508126) (lf 13892837519) (lf 13892837519)) (node (lf 16174686381) (lf 8855446054063609479208) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038938879508502) (lf 7010555458514021908492) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549861)) (node (node (lf 88520954912905) (lf 1008922875703066708) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341491) (lf 8855446074954330406990) (lf 12819341491) (lf 12819341491)) (node (lf 16980386013) (lf 1062977066146562152) (lf 16980386013) (lf 16980386013)) (lf 3227907)) (node (node (lf 1351717) (lf 9298086838244058185752) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1044957720103157796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 130853695766576) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 1135001674701570078) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 10738532360) (lf 62127843434569) (lf 62127843434569)) (lf 17114718439)) (node (node (lf 1225023082331209736) (lf 1144021518340046878) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12416606357) (lf 1144024268058640456) (lf 12416606357) (lf 12416606357)) (node (lf 5973385289) (lf 129751768203276) (lf 5973385289) (lf 5973385289)) (lf 16577896633)) (node (node (lf 2080612379) (lf 1144052856904466556) (lf 2080612379) (lf 2080612379)) (node (lf 16980091053) (lf 950337595827666952) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 96768029491236) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277077)) (node (node (lf 1035920284480454790) (lf 927828389891653660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 14966718512) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 15973449838) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490121)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 131952938975260) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 116012436914256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7181262891) (lf 134156391448686) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 1080953530968047640) (lf 13624254603) (lf 13624254603)) (node (lf 16040468647) (lf 9371900839435329765406) (lf 16040468647) (lf 16040468647)) (node (lf 131955422773448) (lf 8560117987306438590472) (lf 131955422773448) (lf 131955422773448)) (lf 132507192107217)) (node (node (lf 10268876933) (lf 123156845822019) (lf 10268876933) (lf 10268876933)) (node (lf 1098981675520786580) (lf 9298059838636526469184) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 679963) (lf 96766955749396) (lf 679963) (lf 679963)) (lf 17114816747)) (node (node (lf 88521357615247) (lf 9371657641756916432920) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028280) (lf 950360685974847502) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 8781587019075087368230) (lf 1990887) (lf 1990887)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 954876376337989660) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315431437) (lf 15570985064) (lf 7315431437) (lf 7315431437)) (lf 139104127639725)) (node (node (lf 94567463469188) (lf 113262784528412) (lf 94567463469188) (lf 94567463469188)) (node (lf 1071953479747289230) (lf 7600923341861002149928) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8117540287063797563540) (lf 78074720927756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315699)) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 9372081002112122585152) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 11812470832) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 1008911880453079192) (lf 1144008873553674264) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 116009483894820) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 7674728336952530599984) (lf 7852564517) (lf 7852564517)) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 1417387) (lf 7084306415907579953182) (lf 1417387) (lf 1417387)) (node (lf 131405532717199) (lf 6493893499862860808200) (lf 131405532717199) (lf 131405532717199)) (lf 13503584177088541573222)) (node (node (lf 5435940877) (lf 878307491057238046) (lf 5435940877) (lf 5435940877)) (node (lf 106114751766697) (lf 9372026945722454507560) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 101164465455116) (lf 1777815) (lf 1777815)) (lf 2007269)) (node (node (lf 119309428007061) (lf 1080987068958376032) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126004373065187498) (lf 9372081009808703979598) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778319) (lf 15839002732) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 1315106069256880132) (lf 9298113859841822457880) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 98531217785703672605851654) (lf 14161313828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 12617973816) (lf 7449927719) (lf 7449927719)) (lf 3506497))) (node (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 7822284265248361283614) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965263) (lf 846766899026231304) (lf 7583965263) (lf 7583965263)) (lf 1974385)) (node (node (lf 10403094675) (lf 878307491728326696) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 1135020367338766414) (lf 12013838485) (lf 12013838485)) (node (lf 5973286937) (lf 103364831592462) (lf 5973286937) (lf 5973286937)) (lf 15638143161)) (node (node (lf 10671579283) (lf 864774695634042904) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 1004392885984198664) (lf 69823350956063) (lf 69823350956063)) (node (lf 8302034753247350751392) (lf 1044938478649671716) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473689)) (node (node (lf 22542605918217) (lf 1134993975837704220) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754491495030974873608) (lf 950367285460631602) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404841) (lf 127556100358206) (lf 132506789404841) (lf 132506789404841)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 927833887449874460) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 14161428530) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241449) (lf 130855037943876) (lf 15638241449) (lf 15638241449))) (node (node (lf 900812293645844612) (lf 107212584484888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488486564) (lf 7600959365160463040542) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794705) (lf 846767998537875464) (lf 794705) (lf 794705)) (lf 62129856913457)) (node (node (lf 46730922074131) (lf 1134999473396146216) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443220153) (lf 1144030865128407124) (lf 16443220153) (lf 16443220153)) (node (lf 15101272265) (lf 7674638246268285353998) (lf 15101272265) (lf 15101272265)) (lf 135255501242552)) (node (node (lf 1279038238836817932) (lf 1080947480969052184) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 116011094310920) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 6789194543922755797030) (lf 942181) (lf 942181)) (lf 3440925))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 954868679756480540) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 1540179) (lf 1663051) (lf 1663051)) (lf 16846282987)) (node (node (lf 7453250302387237781643) (lf 107212987154460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11476983951) (lf 9372026940224896368670) (lf 11476983951) (lf 11476983951)) (node (lf 1745107) (lf 7674728314962298044424) (lf 1745107) (lf 1745107)) (lf 132507057660081)) (node (node (lf 1237015) (lf 139649520787582) (lf 1237015) (lf 1237015)) (node (lf 7986470969) (lf 9298086860234290741312) (lf 7986470969) (lf 7986470969)) (node (lf 1810643) (lf 1044925284241702948) (lf 1810643) (lf 1810643)) (lf 14020088513050675347548)) (node (node (lf 8191075032088930599054) (lf 8264898033328603856920) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691389089) (lf 950350790772703252) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925283) (lf 114360618450986) (lf 1925283) (lf 1925283)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 1008922871206674460) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285399777292) (lf 15973638254) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1135039063399416036)) (node (node (lf 5301854223) (lf 131948911812636) (lf 5301854223) (lf 5301854223)) (node (lf 4362477609) (lf 9371810772940340330536) (lf 4362477609) (lf 4362477609)) (node (lf 974937) (lf 936836692819181580) (lf 974937) (lf 974937)) (lf 1675407238955417700)) (node (node (lf 10330573028832560988168) (lf 1008916280780783688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416524441) (lf 8855446071655795523656) (lf 12416524441) (lf 12416524441)) (node (lf 761941) (lf 130854501482606) (lf 761941) (lf 761941)) (lf 115457101795695841518534718)) (node (node (lf 319523) (lf 9298023787849274884120) (lf 319523) (lf 319523)) (node (lf 6778691653) (lf 1004399484933111844) (lf 6778691653) (lf 6778691653)) (node (lf 15638241445) (lf 8781587024572645507120) (lf 15638241445) (lf 15638241445)) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 1400971) (lf 9297915704756752678942) (lf 1400971) (lf 1400971)) (node (lf 8781650092016033906830) (lf 738678308946083848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735783)) (node (node (lf 5435924489) (lf 1008895937332641822) (lf 5435924489) (lf 5435924489)) (node (lf 1466419) (lf 1008911881190768704) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 7674728317161321299980) (lf 1826967) (lf 1826967)) (lf 2023543)) (node (node (lf 6789122479188201341064) (lf 1135039055815114787) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581245) (lf 9372026969911710318676) (lf 1581245) (lf 1581245)) (node (lf 2089183) (lf 7674593222366639472676) (lf 2089183) (lf 2089183)) (lf 3408145)) (node (node (lf 15369347237) (lf 9298239960631389061144) (lf 15369347237) (lf 15369347237)) (node (lf 13893165191) (lf 1062965521677123622) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 129754720993336) (lf 15638257831) (lf 15638257831)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 1134999473395925020) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1044951124375568440) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 8781713142954398154832) (lf 15638012073) (lf 15638012073))) (node (node (lf 1138699) (lf 94568939978776) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 7822347315643144585246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965257) (lf 846773496096096264) (lf 7583965257) (lf 7583965257)) (lf 62129722499121)) (node (node (lf 46731190509573) (lf 107215270019136) (lf 46731190509573) (lf 46731190509573)) (node (lf 16443220133) (lf 1135039059036438640) (lf 16443220133) (lf 16443220133)) (node (lf 14564270233) (lf 8707800029585975410702) (lf 14564270233) (lf 14564270233)) (lf 8523833459)) (node (node (lf 1279072873654419468) (lf 774706007527112728) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 2089151) (lf 1062965519663857672) (lf 2089151) (lf 2089151)) (node (lf 942147) (lf 8560118003799113007142) (lf 942147) (lf 942147)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 1144019866924613660) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893197963) (lf 1062965523690389572) (lf 13893197963) (lf 13893197963)) (lf 1941613)) (node (node (lf 1946263557) (lf 13087637532) (lf 1946263557) (lf 1946263557)) (node (lf 16040419471) (lf 927836092513239080) (lf 16040419471) (lf 16040419471)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088)) (node (node (lf 10268893331) (lf 927847087293972544) (lf 10268893331) (lf 10268893331)) (node (lf 11437512781245633052694) (lf 9298113881832055013440) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1728715) (lf 1044926383753330726) (lf 1728715) (lf 1728715)) (lf 1711436585663037532)) (node (node (lf 8191210140077751713934) (lf 864785696656195608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 950363984912433172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 846777896827027504) (lf 7315726437) (lf 7315726437)) (lf 3424553))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 1080987063388209180) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 6493884492663606050824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135039063399366828)) (node (node (lf 10671480967) (lf 138549404860444) (lf 10671480967) (lf 10671480967)) (node (lf 1369155863667154984) (lf 8855392010868080934952) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 974919) (lf 90169349013516) (lf 974919) (lf 974919)) (lf 16443662549)) (node (node (lf 88520954929289) (lf 1008919579315667022) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526441) (lf 8855392031758801862734) (lf 12953526441) (lf 12953526441)) (node (lf 761885) (lf 1062957274937262148) (lf 761885) (lf 761885)) (lf 1148553160883421374)) (node (node (lf 1368227) (lf 9371846792941266337816) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 950363985986175012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 127555160834096) (lf 16443547845) (lf 16443547845)) (lf 3506487))) (node (node (node (lf 2751668233) (lf 3473789) (lf 2751668233) (lf 2751668233)) (node (lf 130304007577771) (lf 954857689606422558) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965263) (lf 882793497022201864) (lf 7583965263) (lf 7583965263)) (lf 16175194319)) (node (node (lf 1225023080049508360) (lf 1134996726899245086) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16308920467) (lf 1008916279237279816) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002143725928598) (lf 8781587004781436207116) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2023655)) (node (node (lf 7969822190145161576584) (lf 1144046257687216240) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2072765) (lf 9372081019704308629600) (lf 2072765) (lf 2072765)) (node (lf 12986944728738600517712) (lf 846773497975144484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522833)) (node (node (lf 11342766215) (lf 94568603435036) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 116011094638640) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 13960183888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 113261241024540) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 14161477688) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742763) (lf 129757942218856) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 927848735823216664) (lf 9597722763) (lf 9597722763)) (node (lf 16040468651) (lf 8265096195010743402526) (lf 16040468651) (lf 16040468651)) (node (lf 132506252353743) (lf 8560081958509419560968) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488242360368)) (node (node (lf 10268876947) (lf 116561320181844) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675520901284) (lf 7822320312737077985344) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 761883) (lf 882793497827508244) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 10551960982613777399822) (lf 8264852997332330070040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356228145) (lf 950340894765252622) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 12617826342) (lf 1876163) (lf 1876163)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 97318121808009) (lf 1080973869248479260) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315529797) (lf 14966980688) (lf 7315529797) (lf 7315529797)) (lf 8389533805)) (node (node (lf 9463480452) (lf 107215269134364) (lf 9463480452) (lf 9463480452)) (node (lf 16040583311) (lf 1135001675372658728) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632852) (lf 6493893502061884063756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 9371954901322555981888) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 11409817642) (lf 1663131) (lf 1663131)) (lf 1139548160517701820)) (node (node (lf 123708011454617) (lf 1008900884732313624) (lf 123708011454617) (lf 123708011454617)) (node (lf 869298094524989600) (lf 1071972719723921428) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315693637) (lf 1044938479454978096) (lf 7315693637) (lf 7315693637)) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3506547) (lf 4765048839) (lf 4765048839)) (node (lf 163834346430498) (lf 1144046255204073500) (lf 163834346430498) (lf 163834346430498)) (node (lf 131405666967755) (lf 7231754255613330292744) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574799)) (node (node (lf 927828394254614662) (lf 94568940027934) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953460905) (lf 9298167911833444024360) (lf 12953460905) (lf 12953460905)) (node (lf 1777875) (lf 7674638245168773726220) (lf 1777875) (lf 1777875)) (lf 16980549845)) (node (node (lf 101715631349909) (lf 1008922877850550356) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685041835) (lf 9298167932724164952142) (lf 12685041835) (lf 12685041835)) (node (lf 16980353237) (lf 1071984265401319528) (lf 16980353237) (lf 16980353237)) (lf 3252619)) (node (node (lf 1315073083908046852) (lf 9371873814539030609944) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1026937276495052932) (lf 1062965521542905892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 134152230699056) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884139) (lf 1144008873956327454) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465225) (lf 6125057697579801018376) (lf 5436465225) (lf 5436465225)) (lf 16040911055)) (node (node (lf 1543675923) (lf 94569275613224) (lf 1543675923) (lf 1543675923)) (node (lf 16443187379) (lf 954876382243618894) (lf 16443187379) (lf 16443187379)) (node (lf 5973385241) (lf 130851279847436) (lf 5973385241) (lf 5973385241)) (lf 16577798329)) (node (node (lf 1946378259) (lf 711652306021744664) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 950340894362599432) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 8560118002699601379364) (lf 123709890896033) (lf 123709890896033)) (lf 3375385)) (node (node (lf 1384489) (lf 954849988058529820) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 950360688390766642) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040680) (lf 16376103028) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 138550008840220) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 127557510332520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235)) (node (node (lf 10403045515) (lf 1080971123154092056) (lf 10403045515) (lf 10403045515)) (node (lf 12819243151) (lf 8855446048566051340318) (lf 12819243151) (lf 12819243151)) (node (lf 131956429430990) (lf 101164197019656) (lf 131956429430990) (lf 131956429430990)) (lf 132507192074449)) (node (node (lf 117108257235077) (lf 123158389948512) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228325427) (lf 9371846814931498893376) (lf 4228325427) (lf 4228325427)) (node (lf 1007691) (lf 12617678868) (lf 1007691) (lf 1007691)) (lf 2089211)) (node (node (lf 105014166282395) (lf 774711505085333528) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028272) (lf 116011094360078) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 129753513033766) (lf 1892547) (lf 1892547)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 1008919572671741980) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802479684) (lf 1071986467847127148) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 139104396091621)) (node (node (lf 11543879812) (lf 116559171977244) (lf 11543879812) (lf 11543879812)) (node (lf 1071961176731369614) (lf 7822284270745919422504) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9003002018649834406036) (lf 720657313635139596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9224480056519836713138)) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405158271937216536) (lf 8855365006862502707272) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6510321749) (lf 103366442352696) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529118)) (node (node (lf 123158188531870) (lf 7379562404179991855128) (lf 123158188531870) (lf 123158188531870)) (node (lf 1630403) (lf 116010423418930) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 8560172052492199690288) (lf 6778560549) (lf 6778560549)) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 7379454321087469649950) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 7010402333927667777544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13503521126143666995278)) (node (node (lf 3288457225) (lf 900827138461597726) (lf 3288457225) (lf 3288457225)) (node (lf 132503030833321) (lf 9372080988917983051816) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728711) (lf 936852085981970444) (lf 1728711) (lf 1728711)) (lf 2007253)) (node (node (lf 101715631349897) (lf 1135030262339436640) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004373065187482) (lf 8855446078252865290324) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1040479) (lf 15973220462) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 11611218085) (lf 9371900836136794882072) (lf 11611218085) (lf 11611218085)) (node (lf 13893181639) (lf 950357389050527782) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 104465953177656) (lf 6912794663) (lf 6912794663)) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577741) (lf 8265006123018195828766) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223433) (lf 8560027915313891016712) (lf 6510223433) (lf 6510223433)) (lf 62129856946281)) (node (node (lf 12013707411) (lf 900827139132686376) (lf 12013707411) (lf 12013707411)) (node (lf 16443138213) (lf 1144027566593523790) (lf 16443138213) (lf 16443138213)) (node (lf 15101272277) (lf 936836692953399310) (lf 15101272277) (lf 15101272277)) (lf 135256306680024)) (node (node (lf 10671579275) (lf 900803493189877784) (lf 10671579275) (lf 10671579275)) (node (lf 8523341855) (lf 950350789967396872) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 12617809956) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490073)) (node (node (lf 57727112241189) (lf 1144001175226662940) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1044951123972915250) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 129755123646526) (lf 15638257865) (lf 15638257865)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p29985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7a7a6c2cd0cda2ad27a0c5611e8206627a5c6ed0a2239947a4c34b0e053d1e5008f4581763cf60598ce09ccb399455c871f1e793d0e26485709e83159c0638aaf071e19e43a84f3d9cca2ae437685671e7a1d2a79fc5f1066a1c1a79ece65071e2ae279dc6710cea16b279cc6d10dba16b279bc66d0e911b5637685670d9a1b543898f369dc7042c2528ee29e6f1d24330c6610cce16b279ac55b1c5a208c43b878f1c553cce288816a9dd7157c7754f3190ee208a775c571104621dc3c788751dd53c462af8f109de715447874eed8ac63c62770c4f7094a3bca732ce6514b63b8455586df15623bb45004f2f9c5a3cb61ce8f2b905620b43ee4f298a1a18243834f2787020ec2770ce6514b61b7c55886c11e4e3b82219c4330a493c9e7328a5b0dbe2ac436c8f21156d3c964118f2390ee21d2790c70d1c5a208c77cc87710ea3c7a770cab30ac63b82777c0d90311399636f8ab1094a1b0477c8eef155606d40d88ab3133e280429f84f302163992777cef90dbe2ac425286c11e422acc0d9899f140213dc2a5810b096e204c41688711d723bba790c6df156238b4411887710ea1b6455b8f1b8e1a3c362af86e906f61d0277cceef0dbe2ac478686c11e3615a47908aab030206ac77c83b107660bdc14a835a9e430dec6a64f1b87063c6a78fc55f0dd20dfc3a04f1d890e15ca78dcf0f15553be677c86df15613c6628185530afd3c5e3a08f1590ea21dc3ea839c9e270df42b08f118a863ae477b8869098e21ac41285709e1f1ba41bd8ef69e1b152429f8ab715663c2e2b18ee49e130f7c2114f0790d621a2781c0b300e23132770ca011e0614242a584a502ea3b8425b84f709ea267c55681b71dca160c55b849901762ad43258f05816618dc6644f038a12152c25281030216267c1a881b702d6059c2c184ed00d211a438385f108322ab427a83c509661004780c80d1dff21ac3f74edf8206042c4cf851106a23b7a77ec861101d3be61b38aab1d822ae4500837b1df13bb61be8eec9df702cc0c74ef98a961b043748ef71ddd399625b8e651c593bde2af870d1d721d0477ac86910d621e2779c4b702863bc6406886b0ef13bb62a586c102ea3bb4777c6d9156d3bb62af870d1d7221a4435879110f23bae0ca84d30e813ba63c78877104615c2773c71f0dda159c1c2874a9dcb14247684ee3896e3b8640788610f0e062a76fc1b1026205aa76ec72b0ae2396672c88689db71bb42b385fb0b5a1c7433087489db31b043954ed78d9a1b542d64ed5905a1e5a769c86b0f093b462aa857e9d9b2aac7648e3b066a0ce43c7899f10ee3b34768810302423ad42a58ab09da314440b58ecf89da1c0a766c8670d821b7c36c8ab1156e152c7608eb915713b2e03480f29d930de471d8ec7873a3b163c78ec390ee1f52760c71f1d7f0e3c75ec5671d771bb43a54eb98e1a1caa75bc51106de2adc2a8816b02063ad41c68a5a9d6b05d471d8eb383161e3c43b87829d6304c471b464f8ac6193a757c6ed1d5b1b7c755c5030e05076e01c81da8bdb10bc72545eb8bda17ac2774067839e17b4033426184c216b23bfc82d0efd3aa604d80b4817f172439a40bb8176003c05f4ea789da05b2752c5110dda1c12751c61b04b139e626c84db1cf1096604a82589d43154c25f4e9f8a1a183c3824e9d8f621e6a74dc7a50f353a661dd84b107911e7e0e2809504aa1ed442f879f03b9217633e8646907f104c308406780ce07d2314c04b0c511c0638084db0e1120e642f883e830b06140c180268fcb1ed43ab8e7e8ea71d4c00547c38bb21e0634385f68ec3218c3e1473b828e1d843c047338e6614ac39d47a9877a0f5a3acc7e5108a2172364c7e50eb2217436447a590c61e923abc7570f511d7e2c8875f10713a5e30b82569d2b191c749c6210c4614ea748c2cf0f4a218c3de47b38f4e21943d947c98eb21f22747c2d905b62aaa746c3bd009a174c1e94e8b877a01342e983d49d13140c26047b190c61ec2743c6250c911f1643287c49d0b073402685d303d13a0e42f879e9d0316e401a81dc906b1d5c41a85908c9f154c27f857c8c97192c2ca864e9cff072402981ec9cfb21dc3c74b3f890612242388b3e9cf701442ed81ec9cf3158c2bc87490a6a117a3f9c8510fe539de2b184a709fe13ba73ac20503f231fa739c5630a1215fa738c5651c9939be04d826d0169104e209840509dd39b6313867a9cd71c8c39085ac9c8339040d7842582fe009a20fc42509b2107a314c3bd0972173c1eb46278c52189c29d4e698a1e05b2733c50f02dd39964128e6390d62032730c54b096a062472fc80f10c21e1a72ec545031215bc72dc7851cb321ac4124e578852110272ac42f08cd093e0e681cf049d394e0db89f0899b134c26687409ca31c6412e837106c1393e2b184931c9b0f7c2324e4b87be158c24984609c931c7c3a64e47855e0d82722c78f10ee1dda1aec74102e31e5c416887e82cf05c426e816686b70d7429c835a9c87176430d865e9c8304d40be81ae9c7f0b342448e3d816603c271dc56102ea38c271cc63d0c8a16b271bc181035138d627484db1c6702042104e3186f238aa717c34702d938b62ad84f30a7e15c2715c12d032938a62a084870881389e2ad849109f615d2712c4871c4713ec2b6409d8132027429d4e21838a076a70fc043016d) (ReplayFast.packedGroup 6 0x2cc23880f09f7b19b43a6484f90a2213a767c4dd1d9d3dbe37785fb0dfd3afe0958f8c8143028471ec7191d7d2bfe38c83911d7920ae3ec83a28143028453b8aed08662c3441589bd067a156c09586d9071a3efc26e84e31f1a040c0858f6f160d20ae2198aed058e04c40c085690a8a156c19b838d035e035471e8afe814302847de8433105629c27cdc173031520ae2af833706f620ac796898e905715147e38a7305920e843ee882d10563e6a7e3c51111b2235c7e2c34b0db21f2e39987cb0e053f0e36b8f6e9f7b0e347de4fc1866e0e727dfc569038638da7dec37b1bd138f623d8fb90ae51e5e27b8ab2865f129c2ab8796814310cc535832f071a028419d89ae81431c640c083610ad204c40d780a10a220d7c19a890d121e1b6417580cf004e04740b6803f06391f2e31f86391f0d0cbe1c6818108662b9c2b485450abe0cbc4d7812b09f6070c0d5806f01aa051c571877b08f621844138e22865f1ba438c818106be0b9c21985690a8a157c09881af01820354571847b0ae6208c43b87cb100238f419784d10852113a71ec5450abe11ec2b9882f0fc21dbc0608e3d04063eee05980ee9f7320ac41687dd07453ede16383a29f6b0304105820501e611ec06a8ae29d8f15847634fb3894e1e5a1aec55f06b93c5e2af8f169f63048c08d80269f5f155c39c4fad816606227d5c6d30b5928062ad85430e1a28027d4c78f10ea065429187409f4f1e0c0c64fa58f1620b4438435d86ba06527d1c52b0a5a0d7a7d0c1951d8b3b141d04f9f9d860e7a7cac10303153e0e25283c509653dee43b87ca9e8f0f6c40bc877102e13527a0c5231e193c962918f1e9e3b141425f4f198ac61264283857a8fbf1f843ef4edf90fa201e42888069d1f18dc05984449ccb38a4664c52103192ae60388146956f1b942ab8734956b0b341d14ab38216050a558c0bb155f02cc6664aab8ac20dfc7c14a5b81663322500c7411e4a15c23cbc121097d15b627c848b0ad914f62f3861088673d0455c855f14022aac219853d156606d452d817506fe1e5c7154aad8e1a3c7a4cfc6031f2e16b247cc36b1ef523de09581408a7b15ac2198f470376399478e87010be228042a28f47133e2aac1ca8f411572157c47b88f90ad23894411882710ee218443a87f10ef62ab438184ed0dce178c375853d156e1c343a0873f06ee19440c081af01aa033c55781f50cae2ad43018e8f0b5a09a415d4aad95563d1c4cf84fb1402140c2868ab1155a3b7c038848d07fe3b9626881408a7b3c742768569070606041b58719035e0ebc14a836088673d1c4cf8a011e822ae42af8f9514b605d47cf8ab30ac6142478c857f1dca2ac429e8ab7094a042c27b870d06fe38ac3c7879110ee21ac3c1880b103a062421984b49f3f3d1c4cf8f9514b604a450081751e822ae42af85451c4a208c43b878f06fe06527cec07102813e565558f951e3a39943818f9989ba3e4a7cbc6390e2e1cc27c9c5691f253d1e5008f411572157c7cb8a5b06fe05d47a38ab71f071c347c18e2a9e8f28047cb8a5b02ea399478e8f4115720dfc3808aab0abe38ac3c7887710463e640db8ab30a8a3d1a7cdc4910ae53e667a08ab90abe28047cb8a5b02ea399478e85110e060dfc2728e2b0f1e21dc3c184ed02d63b940818ab30a8a062a7cbce651e3a14443818aab03623e5627284ed1f270e0c71b4f6f8aae12fa7b6c87710ea3c327a1c0d5035d3b362a28e249d6f1f543ee8877105a1e3c4158f4303293a862538ea09bbf3894094882f032a1e663f0879895572aac5008eb7133e0ce47648ddf14b53ade7b68ab31d6e28045558f41157206cc52d8e3b0f2f1e5c416887f1e3e1c347668ab69edb28042a28aab1cca3c743808f411572157c1bd8ecd156e1c34786887510ee208c7b18571156a13e47b64f479ede15ca766c36f1e8d377e7a08ab915560dec78e838d1bbd3ade5008aab1e3a35047c98aab1a922f0c78e8e650a223b343818a5b09da3adc71b4f938672267a7c8c5390e693e3e19687cd90c21f3278ec3451e393e362a284fb1c4a050c7c5c8271f1321843bd4f878dde1bac2d64f8382e23c7a78ecf1d15662aac19a8f829f0b1c3478a4f839e822ae47328f150e161c3455b8f818aaa3dfe1b787349efb15547bdc7190e692dce05984fd00e20f6c5b9814709aa1ddc43b88169e3b28045558f4115720dec2a28aab1e822ae419a855f073a1f74416882b1e393de63ea87dd10ee20b43c7882b032a145c2b84ec79d8e065278ac37b1e2a3c32761cec310e93dde3ea839a90b7217c42d4f758ad20e3471b4f2d8abe15147964f738ad23ac61c68eb09ee3159c1c581a90a721d2a7b7c48508fe2ad47b6c60915593cc6798878e9ed71c7438d85ac9e833d047738aaa9ed312ac38d86be9d13129c7444f6790ee1e3c71d4f4b8ace3d2a7b2c4a7097d3d8e2a1855b0faa208c433839f0ae61a3c3964f618c6e1cba7afc4a709753d76416882a9e5b13ec79685709eb704ac0a14f5983163b4c3bc4eb382ea04a475981949c8b39140a14e058b8a38127abc377073d3d562b383931ea719b43a7408d826e0f8c277408b811600340464f418dda3d0452d8f4d8e3e159c1c9874a9e970e4c3a74f418e3e3d0276dc6031db53d067a5899f02521bb42b3874b0e920ddc7a68f411ea31e3c43b8f4f8faa)) (q (ReplayFast.packedGroup 6 0xf861f084ee9d7f0f141fd4ebb890a18dc7084e2b832614842274e238c6e35726aac429087d2ace09584fb0ab6051c7c58e228e7713ec716873b105d21de28686090dfd203601d8082897f1c242a984be8ae31c242b8834b0a06129c36f81210e061c0426084ed082a39a23f8c16b02ce13b403487050be210022b8cae715c20d2c27c855b0e12140c25380a115d615442b8882710c21fc436f81210e061c0426084ed0be20f0c0b6847f00d210023f0c33b02563b823b7c7030dda12d2384c0a10ede1f841eb880e896b2aac57643d78a1a2b94575890f0c12126443b89af096a1c2438384e90836108c2e7804107ad12d65758551066a04ac08584f70a1a12947708ab30d821de437f886b09d2203420d83c3096921de78c852b19b2158c2a881b314d605d40598d550f1f1e3c43b8fa69aab15847f08e2b15da0ddc75d4cd98ac6143424c85828fc32b942198ae70fc226bc08588698ab60cec75f47e18fc2203e57480a119b210ca3fdc5511e851f8657380a115d62b943b7834b0c1213cc2a8855b0a1a15c4412886b10d22434487870120321b043f0477b81823eea3b7cae501422bac2a8843315c21dbc2888509135e2b9c08580750ab61dea3b7cae515c20284575855108661dbc4d7810b0ff51fbe3f787790282134424783fe8ff70f1403a84f5094a12d4406886b0ef23ed23b7cae50ede2b840508aeb08661fec40781b314d605d42198ae100e62ba416582e5036629ac2b1834b15562bb437687070e062fcc64c85c3029e3f0a407cae508662b840508aeb0ede1fec6aa8ae115d62b943fd8ae90be6203a7a4c1751555381643887ff905a1ffa6aacaeb06961b045748ae11e921c04377864b0c2218dc1e28e04901f2ba45708ae515d6243c3258637078a35546ad8d4f0b860f3a3fdc55100e602ec1e2848301660d2c40788610ff6395c678849715c5203e27a84a50fe2203c20084b30be23bfe36087009c4b0f6c72b83fb1dfe1fe23b7cae115ce1dbc21980750216156c0508aeb0aa21dee712882710c21dec7dac33b027d3d0e0ba818a990b2bac5738ae90ab62bb43868f4909da139437387410e7e0ddc1bf865714d62b8c0c08f4290eb171c30847e19d722bb23b7c76f1d822bb23b7cae70866028457089af09ea2bac2a8855b0ae220bc3f0876f104e21843f8882510d621a4411887710ea1c346428edd0d823ed419a855b0ad204c40c0848d00e6406c2f8821b0e0a03cc37380c10e820ddc0d74edd8e1a15443954c8581422bac3868ae715c213d42a8855b0ae220bc3f0876f104e21843f8882310ee21d476e86c1069632147dacf2114d532162ad8ae1121a10cc2b4813103021234039901b0be21c1437386ef0e820ddc0d780c11f6a033c07981f50422358c642803f010d406e27a83c508013b760508aeb0e1a2b9c27a85510ab63b7280cc6ed0696405e38187070da23b6a7a4c6c11e913b362ad8ecc99b30b941658ae915d6192c05d86370166336280ac55b0ae1404e43588690e5540462b081290329403e36c870287373b0c1cd500d8e2e1c542d6500b90c21fc27f1cfe30e0140262d68ed70dd61bfa3c6c7e10f19401e2aa8f18a00b05d47f0500390ee157c43a87409da3158c7684f378ace3cda3e3c85f0f8d400630f86489dd73bac26484c706b93ffe36c8ffd86961c027f5c5051fd53fee05484449ff320043f64e4d8ad203547264ff7894a12d27fac5690aaa142c0d9857e897712ec1e58648905720ac3bd4fef8ac606e42bf4fd782163b827b3c3791ecd3f0e27785e50c213d9e7b38f769f4315847d04fad9da61f5a3b4c7f110c21da27d4c3db07fd02867bf80a09dd320043b2491590ee1e3c7f044bf88663c6457482e501760b2c7eb432f8a9e3eb2050c0a102ea10cc7f7832f122a26dc19e81291c761e3c43b87770f063ba427884f71602129c36b854f097d3ba655981431602040c762c5031f8524561978ee909e613ec4da855702911f2e1bc8fec865f02847f781750ac210cc288832f1236247c1b786d906961f2c58483371c620de41648ec4865f3ba427986d90a2224547fa832f0dda2c1a48acee909e610cc0508fef0992131c36c85450a2205d42b0837d1d6e3ea443b8783122a0cbc5818917866e0b241d049158db214447fa84e1097e245c48a836f06961f2a7fac5111e913ba60508ee91fdd3fce38385e509dd3ba62a281751dd13fc637687029dd315847748e309fdf02840ba85610e322b9c2a28ff1135e38947f788229fe3028457381750e3214447f88fef90ee1e3c7f74ff18a8a1e0c4118e2d15ca129c36b84be9fdf15847f08e2b15da0ddc75e475b801620843ad4fed8a8a05d46efc5611bbd3fae372832e9fd317042d64fe78252050a78ec4a70aae3c727f2cf6710453ef61c78fbc9fc71a6c39944bf8aae12fa7f0c56106fe38aa7efc21f190112fe0c58103097d3f762528103096d3f6e05d80b3090e331a3c2c86b0f0a0632050cf7f014120ae430882a9fb3153c77d4813905a204a7ebc0b319b53f563f0876e9fa73e243b4480190ee20027bfc55502931c6436c8f7e827f0524264813e9d63158c0d98eb09fa33c8c42440a186de02827dec5671f793f3e291851503153f360a18fcb9f121f627e1c4a71f853f2623d85450ab610a47e387650ed621dc42888011052113c262856e9f8f) (ReplayFast.packedGroup 6 0x157c09586e90fd221fc39f507d889a3b7c39f50799f12201283bc4ed0351412e30583490e013b961ed80c71dca20123b8c771096d3b9680583fe935f10041ff84b11dc912fe28684eb09da1084825870487af26bc1eb8469097e41dc570807109fa41e450981c30aee15e424b8ae30166153c71283c3078a2b9483dc6d71ebd41e61eb8aeb038615dc5098551135e41dc570807108d213f425f849715c602cc71283c30af20f145728f5f017612f41888ce0a0ef12fc1eb8499038541d60208084a037140436d83cb1ebd3ace06081ae8f0f11143fc8788897f41ac1eb81c30af215dc5748469097e26bc0dc8a1301661e1c572901b1d8a1b5c7af83c30096417c3bc88030fde1c0475984c509fa2b842498ae3085240dc22647ef8c1e181c1e94787942602cc2a789af02161fbc83a8787031d41d64d784f71f123bf47598eff096d1fbe50989af021613dc0598ae907ae11a425f85f10c1e2b8403883c520be1fba839c0590109218e0638862a0d3192c05d863720d141c636f83490e0541be38f874aa0db21ec09584d4a0d72bac57486370c96284c05d9069816633d2833c8070f294196386845c9fbb1b047ee50638e1a1cfa830c42109d21c1a1ebc1c3208e0f5a82fc54f1da61f4c0c4852108814176778813ea0b7147c39f50598a461d02822c26706c13f8673e8f231e4b3c947f043d79426070c82280b3017641642a98cf109060f5c5705059a086070a82bc5ad0cc710b4331845ea0ab14740c95053830206ba828c03d01094116574848914262ba457580bb0c9602cc31b8cec9e03100478084b2900b1e4c402886288bb0dfc8228f1e8863189c22e8430a0971b04825504f87b6113a3fec5f70ffa20f2826c04107a1412e1e184b2a093025c05e50478aaa410a822c87f1daa0662821c5090af541060948175032540fe3378462a07b151480a8175104639f40c9503b9cc6209480a50398ff2204281bc65715fe2bb281acff71cc620942b75033826a009a818c70d0e8140be7e7872aa05b18dc34a4d17878a345a7bcc50d0c1e3de4210502b90da1caa814c5f10e09409e2e783d291ef13ec47b50258a12160a811c429089d4086290844ea03f04d4080501d9d1a0c7280dc1030dca3d92715c54f02161e5c1e28e2a90371d6c40d43dd87ba206a80cc5c507a51dc677881408ea71d4c3b84fdb828e3e2441382e89f87208c1744fbb8cd61c4c3a44f8d885211327bcc4e90e093d867af8f6502460f4a771c60f0e013ade2a286c10dae3d845754eb3935e0cd47ad4e97887e147c3964e7b80960f4a715cef11fed23de7d388271f1223da407c5c5079d12fe5098709097e203c2348e2a9ceb0f7c20d480f897e10cc4d7806f1426028457585511cea203c73d808b017602cc6264e7b80de126473d4e75897e284c3848e2b8c9e3f6c57344bf94261c2428181c3097e11a471544bf94261c240e18553086626bc03780a115d6154474b84bf15c213f4407849715c602cc71283c31ce9203e4078a129d2f284c3848e818a0638aa73dcae715670cec5594e758a061b7c7af4e61808239762e583d29ca700f402084bc80bf017c2774e4182061302715c5530af521ae374873e90cb1b0431787268fe314443f848638aba38aa25dc4a709752186288901890bf156c7c648578ab63de2428c5611d65211e2a58ee2908b156c75b48438ad23902420c4a51cc120de2ad8e5c83b716fc0ed408d8ad2023212cc1c704b120ce1018e749063082c73d482d83923a5a40cc1c51d0115d60d98e52832f15840cb42e98ab615d20e5c1cb05d107b60e381ec84ab072412a42578392095a12dc1c904b50f261dd83c883b307140ec41dd838a0772227c55d089d12de25284b68967129425945738ab615ca3a0c55f0e81064e2b08192833315840cc47438abe1d0a39fc55f0e7d1d1e2af874688ab157422a44538aba114a226c55d089911462ae845083af07140eb47e9905a1fa23b6c82d0ed91e2e416878a8feb20b43fa475590be1d523b9c85f0ee51ff643288188fc721943f1479d90ca1e723fcc8510ff91dae428876a89ab218426a47af90c21eba3f5c86b0fd51f4e43587f88ebb1f4c3ae48218fa6211a40fc7d310811f9e3e987e687bb20841ee476390421d8a3bac8450ee9164643185908ea7218c3a9481d90c6210a35cc8570d7116464188590903720dc2c8481990661642292c81f0a491fae40e852489ab206426a47e9903613521eec7e907b91d763f583dc80171d7400547558eaa002a2b6c55b0ad93ed609681958ac206527d3c4fb0adf156c2b74f69826206a23a2c55f0e8938c62b08e309d4707247514e498ace392272ac5651ca90f3e1de83ce87ab0ef41ea46bf89561afa080c4ad020107a60e681e883eb073c0fa45818ac616022bfc5630afd15f62b1857c8af7158c2bd44c3894e130a25ec4a70979130625384c088630f0421843d1877a0f421e9c3bd07a511862b284608b07158c2c143e9877e0fa2231c56508c5117e2b2845e88cb159423244678aca119a3a8c5670ea11d262b387488e9b159c3a641ad8ad206b20d3c569034d38de2b48e36835315a40d441ab8ad206aa3a5c5670e951d3e2b3874e9d7b1c4c75e46f18de23da276dc0410105267e38187011ede1bac4cf46678e3a1c6c3338edb1e721c020d7c569035d3d4e2b383771ea5))) (q (q (ReplayFast.packedGroup 6 0x1b64380831d0be208fc4d78cb2a15b181c380471d943612cc38e84dd09b62b840ac8a19143e2854716882f1faa209c7c4900b104a3c1c411848b0a7e12944bd855b025606ec8568a210dd2205c1c1818107b606bc06a8a16a15b01c41c5874b0e1614e40d780c101e61cac396868d135d42662f88696a1233c84846cee7137941ae5368af31e422bd2809c3890cf21d3a38eca1f14322b842598a1502b20d144bd8e2d104a209c7c4900b10463c8c245853f115e22b40ac8071156606ec219871d14421c34374873f0706060432b9013142e0354835908589da06ba38ec6ed1fe20e2c383874b0dba18047b5471b8e961d3c7f887070e3a1c6c2f085c30b5941ae3609029135d12ce28684b314351f3e3e787cd1daa3c9643d8f2489670564259906b143212447168829109e0dac36c9084a1172c1c7928a6ea10b1c048468732a0d7286c50c897b0a7e1244830cab3068210ca7cdc61f0b5912ce50c8a1f096625ea575c0c721221142259c4b314352b9e3078706896715240ac8ae1068a38b42488825104e398c7c4812b1f3612cc57583c314422b9c376833b0e0e183c2194f9b86ce3e6a573c147156601a457384329f371b04380860f086601bc6f7841919453b6613483609ccf031c0774d1d80d204f48458f7895db0b5c1d74aeb8e1a3c1c2a4872a95cf183c8304ae3841e36ca570cae1136a13ec5804ae189ee13cc4db4ab380de2aca3f3c7e70f4529ae6e084b11a39284e0ba819482b305645588a12933f031c827490f896640e4224490d8a8e395c81c84b28f0b1ffc43f476f8f0639f440084b5a132064a1ebcfc70d0611120acc1591efe41ac0ac84b50aa60f5c5098aeb0aa206cc53581751d023c64234849715c22b8c0598429018e0f6c227878510051c262e783ce8ae3183424c8422896b1dbc575857107ae05645098709036629ac0ba84b507ae0564285890d121e1bb438386010c0e3dac3a486711e711dbe1eb8aeb0ae2056450981b314d605d4285876e8ae342b41eb41598ae20f5c0ac890d121e2b9c4cf8f9a95cf3b642b883d702b214145738aeb0a863e6c7338ae109f2284c8429015104639f47918aed024205aa854cf431cb64052733cf9b1db215c41eb81590a0a1834040908502ce399c27584ed084212e4382508586a60f5a7a9cf5d2029267e2ab86d7133d3b661eb81591fd63b645754aed87ae049c2768131210a29ac57681751ea6065281bc3c301663bee66484409db32b9c2a18efb15c213e480a88251e0e3e6c2b883d702b214141a9860b206e2bb43868ed90e0142161eb813121513bee7cd83d7010215c43068ae70a86056428283531426428485181031df63b4c41285731e5211a4274842295d30f7c22f457187ae056428285710aae1b5c7af83c3217a284c573854502062ba42428573210a209285ec1591d8a15c2817ced31e0e40ba75bc51f088915c65098ae715d22bac2b88ae10916192c31b84a31c2115c61eb857106a62b9c5748aeb0a86056477184851d6e21c485dcf5d0ae542e603c8133214542de37586bea16b136c2768168a163011c1e8509589da05aa4cfc51106a6267a572c3db1f191dee288860b06a61c1a0acc159212a2b9c572877aa06b14fc279847f078a40d2572c10315c22b9429f84f321621b0425b8e63104a11fc2b750b187ae284c384860b06a61c0281dd03b096d42be3058700990b06bc3f8c0c9019e009a3bdcae5212a2b841e28ae70a7e13cc23f856f104a398c25986c1104e402c3bd83d70fe20d4c64250ad94260d4c384486387b6218a854caad14d5429e38c873986de1ce23bdcae7212a2b842468ae51c5a20bc7ea83d7121a243c7cd8a13037e04c4851806900f201f41c6877b108540de3768706a02f1bb480b4f9b87ae32162b88a128ff71bb43a4415995ce42545708ae909160564572853f0ada209473184f3104e402c1e283d71fee12cc08186c106961fc20accae5212a2b8457384f315d2122c29f856f104a398c85381031fee0f5c0a58155142620a44278ed3104620040ac8f4314d61fec081838d01aa3e6c0d747fb95ce2b84574848b09422b8c65683db206e0fd422980df0d2d05665728ae70a7e42545708ae9091613cc2b788251cc6429c08184b707ae052c0ac8a131da6208c7918aeb190a04743fd8a6b03020e440d780d5019e42a45714ce78166339a853c3d714261c2485381bf00f201f40a790b1121a243c8578ae7212a2b84574848b15ca13cc29f856f10462004486890f15c60f6c81b8453018242b2859c4d909d605b2858ca130e120f5c486890f214e053c03e8079037e42a457190af81aa42b61c68842a1571ba481850a995ce2ba4575909515c2122c57284f30a7e15bc4118f231002243448783db21522bb4386886b8cae21aa854c6ed07223d2c42186510182114a853ca130e120f5c85090a2a14b181c2d650a38a2238ba2e9c5d30f51428609881bea13f13b40b7509d900e20a284dc13102dd4266268844ea12f11b47c6509595ce2b94509870907ae020429f84f306a6183c80a88251cc612fc08184b71fee424e36083c31ef14236317908ca12314840c9508f87be127a846c5f10c1e1a641658432a1170f0c7fb44bf897e39a2844ced303110f5e50983d71561421e2748466a10b02cc82f508387861102840c6510e7d41fe02383d28fd3) (ReplayFast.packedGroup 6 0x43c628f844c8f0b10a432b84450f0a1cfa877c52b0a5a0d820b8c37f02e24012876c1f10bdd43ae76a9004a1d313ac09b846121cf10bc01350e588ca118c2758537035d438e0598ce4a1c312240598cd6a1bf010c02384bc884b434c0d681ab026e10920bcc48902f1437627d9014a1b717e486cc81f0f451c76096817506fe1c740ca50d7830206aa86ac6e91401434e0be8135035140ee29f903aa1a31ba4196501f82fa407a867c25d0515433622d849ea19700ec05b509188da422e21484509993332422250778c861cda835c25d06b51d3629a874ca0d3195c3a25033826e40ca80bc0b3197d400e08584f702ea39121d9c38107653dc6801857f09b613747b850038a5a14ac1c5907707161d2a7ebc38703593d1e2ae8f469f1f152c0958fd695eb0da457a4f5582ea40427a1c0b30a9e0632487c547078a243a722c1291c8a4042777c51520293b862f285e309dd3a3e29f84b69a3b1f4c22246338b8618ca628c1c903b5223e374888f0add2be61e28ff69233031c48c4af7812a09522c0c4970b012bd61c08aef84ba0d82570c25d06c526c6283857e923b3e3c43d4919996a316c0728cfa922b12442b944b38a8a3d0a1d3c379025a215c1ce400b82b2002c1d384b28fc31c0427486dd08461b8e85e841a8ae31b8c39944b3a0c22c0a1f7c6ed1ea90f761bf8fec874f002c259815907ba06d41f789b9131e15c44dd83a70fc226f246bc0b3078a33aa3f0d007136213d42aa8561094a04b480286e90f2613541ed89b30ee3125c8214571825a05d42b0854b094a3b9c4de870d06fe401437487910f263b543f5887f084e10a43a389b30ca2125c22f83d907be135427a89b087df05641ee81b50966002c48a815911ae157c27b810b0a96129428489190d8212dc40583ef02561ba43f08771102e10cc034807107b215c453643ef8216152c27b84b707de202a48cc0bb01660d14380860b0c1210cc045833b00de314246bc50912320d14360881314ee235c46c9016923313dc28483450e023fc4305860914ee10cc57a8129067638aa48ac1b514e6204c3608915161e155447c491590261b040ba8509068a3fc45558b10911f400c41143a79122223c1d349119e6226ba41bc487016620da42fc10b10bd0fbe73e900487bb12cc005815907ba0fbc83089b887df2b8483083ee90db1434304841a8ebb04ac42f43ef96120d14085854b1c5a209473184b70d823fdc4138f891046157c252812b0dd221a442f881702820fbc21943dd82b20f7484646678dda1d2c333874e87bb12cc570800b02b21d741ee810b0a9638b44128e63096e1b04095886910be10cc19a90ae8ebb3b9c58843ef87de3474578400b89660564005875d1efe06d45378175160a3b9c5558b068ebb0564005875d0965204e094817509ee042c2a58771096e202c40a8e7d0f1a3bbc0c9475d9efe1d7443689ba8ebb06d43ae881314ea21b633e90689027042c2a581750166062448a87828ebb19f47739069162502d602280b48d731b6438046338b821cca005c159001612cc1b58f448ab717c4162869887bb3b9c586432781aa119a005c327096605640058a6f160226d476688250fa6208c7918b0509221544773818107062c1c38686e90e7e194432b83dd15ed002e19384b302b2002c4db89bb131e38b441287d310463c8c2a584911dce06041c189bd0e1a1ba439f86510cae26cc1eec0d5035e13ac23384271d1d05e631b844480d7116c250400b864e2b842598159001629c4585812b123a2464085854b094a2b84773818107062c342af870d0dd20d140bc855b0d8212dc3b8880b1dfa204c038806b1e46205c43687410e7e1c9c18f86550ca6195c31986b907b905e657081788ab70cec219812b094a156c3bb880b028201c468e8aee8ab71ba42af867d1e46205c39f83d90ca2195c57c80d508ca06bc26e84ed0e0a183c2514179868a1ba4386812b02863b843bb86c11e461cfc32b8af901aa3b3c0d7400b82b23b9c2a5810b1d9a2094769818b02f205dc291810b0a963b344128e631fee0eec25b86c1104e3e244118f230ab61294095886910be05042198335005a3474038806b15ea244400586e90e7e205c32a86570eb90c9e2598159064e26d45808ecd104639f479181911dce422a193c4b315c2056419389b7212226ea193c1591dce41ac094810b161a217c19a8326a193042c2a58ecd104a3b4c7a1506b82ea2aac1bf8fed16150c9e094810b0a9612942b08191161a3fb4766885f10d20c9c4118825104e10cc40b8e631f1212dc7fb81410d820fbc68e906aa18f125c33786b2a18b14a42bd50bf86e61b641d790bf0e651b562438ab2874f1c4c36a86ed1d7a1d241d383a51fc5430e71690c19fc2208a406c05d101942fe3528700a17b01043d45065878214ea259c4b302b22874830c3451e030d9c6524cb3870a19b63368e48994b0b6c1c083ae935f14fc2b7471d9e6238b2259c4b31efe1c720b8c1710e891c760ac84b3143206d40ac8a1f0a9225ec27b89ef02521c7450a848f00e20d144d78a2106fe0d9c1c08ca5075e0b5c04549af8a121bb47f887070d8217c41e28f008e3b287c4f7867d0c96122431b8e110926285c0638ee720ca2882259ca1b02b21c742598ae112f6286450a853f1c5a122c095882720163e240388ab320c20504219810306e6)) (q (ReplayFast.packedGroup 6 0x3a3490f83d2a45306648339218a44f11c472b52258ca21d3a90cc471089d111e90c8446933f120c214899e8cdb0e3c3364ea189fe3a82911c50707be124c20e52219e0e1ca290fc5cb050d3a1e38c83611ca23a1a83ec3db20f9487627f90df204d1b8e24983df0a0e1b8c8ee521b8fb20e8273cc2d102b1160633584970b0239e42bd521987861b0470447c5825a3b1a3d3c7a70f8a072a90bc75b0f5548562f581f4a403164c90052138a3e11022e9cf230e89013602685d2a42301c463a520f98ee0f3a906c7cf06fe0cb2905c1df0639409e27f8ea1204e43c2224c1cd03a20a12221c4430a261122904c1df050940662079018a40f172c3118646a40b0b5c1d652038c4a191a900c59b0c8d441e63a91071a7947fe063844ea3fb016404151fb93be0f144e751f98506192a8fbc27d0c9547d613f864aa3e711b41744e4586fe3912792c7931e4947c61f38466a3df097415f51ed84ba0aea8f5c0d3004d0e161c28e48a3d30b841d751e78c7616b2847c421211e107a8f2c3c51c05478e231846707be128a8f0c2d3075d477e0e683148977140425d41e383c60c728eec50709263c228edc2c70865476621480c70326419c22751d7859210ca77cc37d1d8e148c78b4e458256050c72287770a463be28eac72d1d6f145475b51d38c6e1ca28e8c3bf095213ba080c2eb025e040284ac4db212907ce0f981f4a39f12c46fb51cd8b8a1ea28e5c0590076021a8e4c8bf1182009a8e3c6570e8a3b7c84551c5819a39528e1c8ef11e2009a86bc38d21ad46f628384930af92be62a38af883b308440ec51a98a8a43ea22ec12d08b9467e31291a883e7073c0f95123807a448a646c215191942fe1a290bea0e3140c83845678ace46f2893c37323712036116880ca22f026c89341db8a123fc20e2c1c503b510c60988430a1e313fc8cf50e78a16445a7b8c1b51ee11bc617686f09f27195c87887429dd71c341be8eea8adb119423183e721cd122e2b6848b1052213c34c443183623e4a051c53b014610c28d6c487089246b44d751c18302069a8dfc42908e546f625483bf0a221bb427751bb87123af28dcc6d90e6546ae27d84f712ad248649286371241382e43c8f070e4d1e1623787849c1313fc2a98f5e991338246e186831c1520ce11b81e8831f063c8d588331ad2083c64451b7877a0efc2878420a36b134c0ca51b38906243a719c50f077a0efc3068e32998302cc66051b18e3214ea8d7c54108da10a468e89aea35b1fe441451ab831e325c6b981fd1b1521b61de83bf10d9463611c918c922324440ca51a984de19224a3c9471ef2240a8d3c6d90a220d2c7f851a5878a24ca8d1c94b078a256a8d0d13d0c8e18843a4502d891240b273ac4951ce9467e2a984bca14b0db412e81e70509211e30090a48e5f13dc42347298e521454397519d8102183c12850c1a18215ca6efc5150a46377a8cdc5c906394666563837f14b9465e02391958b961ea28c9c6690cca16b28c8c1d303a20d8a8a5c6e92295463e31685ac9063071c4184b8180ba020a5becb7d1701436686c85f6a23b16fc88e511f808a447a8c6c5c7008a07a28c5ce9d22a1462630d8256a2af1adc0e54bc3a2ae2f0a8c3c5c7047e00fc0f45179846a45e28abc39522ad45ce2cd864897ab1e6c3b081ca971b16f48b94b7d96fa2e341078bd496fb08445be5185857217a433d425f84be009a8c1c5e903e92fc6214870d22652f1e20c808683e7167c0f9802697032f1c5c0821717e146062f381f4a2ff017402c82bca2fb3a0c40c517b9d3a07728bcc5e722ef01740fa51758c2e096a5bec21d16f945ce01881dca2e31a1c167516f8c0245b60f8824a962f13e458b516b80a2457a8b4c09504b5436e30d825a83b316d434385d921b607628b3c68722cb17642fc516380a6457a8b0c05303d943de87b879aa2bf17740f6515d86da0d828adc67d2279456602985db03d926be27989aea2af158c2b481bea2ab1ba42798a00a2a7207c3d651518062075a8a7ce9d04b54536285857ea29704b41bf87cf066545262888706991b084410b8c8ca28f00ac7105145806238828a1c4111d194506049825a88e70f6c239844ea27f00ec882513d8c3e191a89dc5030aae41ea89cc4150b8a01041ea4e6788e2399a487c4f5121d44de2e085c90dfd03f627c84730add027e07e809f004d44d627c82e8a26711e432b9131a2621cfc26384cf0ade4274226513190fa21fc4038f5d089a13142b7512f8c0e1c12896c70502da44ae02085c5082a0f4a894c6250b9a09d4324512784e602d2892c84f1051320e2ab87a898ef172c2e78732831f063c1088205043a31da0c7c18f042e07fc641418f831e31e2697cc731a5e07f46934aed86822bb2891c1550105448601f911f8b9a07a288ece8303b9446e7ea882e922313cc4885119816603d288bc1b71da144563bc8ed3030d063e1058d60830f061c28b818ea227155c31f86e10e61444622885130add443e2a0910d890a15ba068c0d10196009a885c0bb199944260239104a20f037c6815105812e02da732c8250fa63b4c2a28e64a207026c05b51018d6a116c35650ff8176338287ec1cf039a093287dd0c1202943e61bb8feca1ef1ec412b4d1d9a3a209287ac3771f6914663ca88070f26158406383db09aa146422750f38f224226059854f2111) (ReplayFast.packedGroup 6 0x178c80652ff86723c523dcc71906e21cda3adc75b0f7138be27184d71c5d409e2a98e53204d4bf636e85c10e0149ee6a1927b1a7d2f5616787c10eae458a3f2c7e504b116162c2858d17aa07728c7c4a9095614bc298918e8eb316ec3ac51698c2e45a297dc40f079d3a6628585828eb312c474c87590d951b2625886c91d314be626e8064a4a71ed474187c724a54bde2cd8610a5eb024c8ba406580ce07d403284eea5e70e0486f400f802a003c0434d039a7a340c06d8ccca5e3005400780828f5b1eb43dd92ef83da001412d52eda21244fc20e4f5b86723d6a975c5070af52ae627e8ab89d1f040c747417d82fa069a974c1b72299417682e8af8896b200473e817509694836374920ca38f11bc8e352e783fa083c6c652e5a5c2423c25152e399460fd46f552e18a1a142425152df885a119a96ec6870d1a386a96dc3810ea54b660ba8f34a5af3b4c41285729a3b1534214846d0c6e34742b952d58a2605be88d80f0813f14441a8816f02d6016401e809ea5a70e1c1da5113a226373c3428dc8a2271a243438e0c9faf04c40d88fd69f57155c8898fab0e614afe0af8082a10b11ec96244c9814642121ffc4c909a20ffa723c1810e3e391c7a54fb38a0a3eca95ec1b700154ade4008f2308a14a862a488509daf1bbc37585ad1dae4a82948c5110e0547761089144a22335b46bb82051ac50cc63748330a0b70b548c986ac8ea70b4c1b483ac82231d4c0884ee986ea46e2289c541090e15ca226c84910a620047ae857305d2144c262844c9dbf3ba47e344538c1e02048ee445188a61144267905a88ab11ec94b8823257a4afa0cbc199032e134426985210a46115476f874687af11ec95b911110464a420c9c42908e2031c2a780b302ea064c93687910f2a1f4c3b583d6a53b4a7458c848f16654b462ab86d711f14b3e1bd8f9f1e354b361bc812d259705d43354fb9859a3ee448a52c98a8a4052963c0bb14b521460858850899b0df426650138e2619e43fd44bf8dda404a0a5c151029e052c25f44cd9e4639f426652918332065c2649290a52f200473e9296a2231e548888807098a114a95fc57305d2144c95f52c58a8615ca874c47b20cf408441190669d1f13cc7474af989ea2be2775c5431dd5146623b8518a10f04d4874486388ee218a715c4f71c5538962358e248e9f421c3a752c38bfe1bfa960c60b01154ad63078420a1030f64267908108cd39662a18e58a54b0b6c94f51ff825a4a92833c0c708f64ad417485170a2613140cb906723fd4afe264926ca57b145c2b9526d818e49b422852bb8dda4ae633c92b295d7031c23d92b50ae60ddc41187511cfa20043288aeaa4af495c41752b788f64082266c1970332148c2665135891a44d295ac47b0ae6408441152b3871e1d3a7b1c60b0e0d3bbe7918f6290af0df43ea87dd10ae3c8c7ae8eef09994ac619a8704a55f1bbc38352ad908e0942955cf8b0281341e386872c997732ec0728d068b2316443634f938e8a133c7c943a789f60ce41d34f7980d23de2954c37f2041078e1a081e2a54701bc9514ab389222aca808cf5d1daa437428b9010a54f13ec094837f0dd243ec6ef851706b94a96374835ca5470cec0a352a18c061c02810c8011cfa031c0cc819709a2408294fc345075d4a661a39298a0cb12a483245d38ba6208a58ac47b16294a76246849116353ae62a18eb8a3bf074c8ef529b80f639a272cce590e594a660408e68a52b01a40b643e587ca17ba7edc48d00e23f6a8f5c0cd23d52bae94a847b15d54a5e0638aeb252b1344229529380e60ffa948c5170add12d621480c7096944463ca8e7d100e208c8885265868e4992854d1a91445427e2a290a889b7136c84f5045830a4114013528f8cae289225bc10b096d482e1ba920aa51b135441344c39eca130c2808e8ca5173c5c940d28107394a2641087aca12f0f6c89a88231002425a7a9cf530fb94a1e3eb83a28203045c0805285825a0de40cc4f959f2a3d92941c17503194a063eb8ed31f9d49fe7f28e2ca4fb080c8b5527b872e34e293cc2c90d2d49de0e981d106b53ebe63b87a88dcb1b947d7474b8a561d2a1fdc3db08d60fea93ac38f1c9149ce15f874980c607d2330c7490de21982938c5cb0b923d7a937c043024949b64048799032549ae0ef825d06da0a1a7d2cfa50e5949a636084c0a10710a48415267873e3eb40c6484181660f14420418394960f1451c410183060402932c07d023a059a7d0c379025a3e822c8c59110b1498e2948e4aa4c30e3c920c36d2481497e2da81dca4bb0db46a4525b8c6e2c4292cca490592282292bc7df073d49561c790dea4a7072c2c381dca1bf0db48354f51a1be02da335cf51032916062c0866b092e14a4295845f09d21d22928c6370aa202cc244818d23ab1e243c687f910e64752572c46b15c9493e3ab915ea49b150c80a524b90421e8a74bc54d1d2d492633786aca48f34f463a820f1a551dbe06384290ede0632144c25d0511491616483a28f0f02cc3c38f42a48718dc527524184ba43ba91fc2c7074148f62369022a4770f6c91448159faa205290cc429243148e61a3920aa46f077c1474d0999b6326406c8d08a453031c2149228a46b09cc75452338b960f3a918c87d245f201c4cf522d83be02a4142522b8a0e124c2bd4ffb850e0a143178ffaa43f)))) (q (q (q (ReplayFast.packedGroup 6 0x4f2a122ca1f156229d4122939715f909162688af3143e42240ac80bb090602cc6788497161e192c1668cf519b618d417281f719ca33dc33f8cf3045e08e41228cd1199e316474d916a99cb0a849e78ce489a342249e88a1f156206e453a81590a1202ec05984d115fa124c9ba84530af6476c2948cdb0546392a268c0b308e213446788499161d422650f93d1036a06dc53a93b713764e6c74093d521122bcc9ce93c0a11305d47ce90890ef12ac69ec8159156206cc4dd833927ad4f660da8ab09fb33f643bc53d7a7aa4f3c1ce87d71fb33b4c7ec53d58206042c58293d38dbe3a827c9cf231002195c23e8f92a79f0ddc9ac8b13279e0ddc9ac8b1327a206d41bd8158a7a302ec5578a1ea79f0dfc53a4e6788e2399a9e6c2cd1439134606382cd0326134476f53cb86fa065a9e4c46f0c6e1c346838657099e219a9e1c7f70889065e32b8451018e065a438c637091221c29dfd3c3277d4f1e32a86530fc94f1606a90d6a617341c98588669f3f3e7c3a153c3a78626c274dce9b228d4f0e9e18ab10cfa15543258e23143d4f0e5588cd914394e761ca939ca783124c587819315f94d7e24e935ea77f2ac450a4583892e160a9dec6570c6e386a9ddc12903254ee60da932914e94e6e094939aa75f4ebc380471b82ea1c6c19753b783723ca61ca800a8fc3142478c84990c123ca42a987e09f3b13f47ce5079818e11dc1ed812920f22ae29dad39f209a059a65ac0b319693b9627e80711dc94ece0e781cd04951e3e2a780b302ea1e3c71850bd8b9e42f282bc4e90dd6415a9d8c701024640627c7c3391f1d205640a9118a75f3a047508e09009640629d6ce5b1e854e8e0ba900527461e429d5c41909453b5e3bd860b05b23b5c31c86650d594ea61c083b48bf71bbc2fd87069c6b13b471a80810c5239a2969c2db25a54e9e04b8e1ea74b0f1450a4d8f8036009409c91d09b0f363c1088d8687131bb41c453a39da63d0a9d0c3c51c494e7e02583d0a73b336478c855300154a8e27d83b382564a8a0aec36b076505360ae814d09dd0ece16d83b2a73704b44c748518a9621429ccca1d15f64e5e2a7876ea72b06e477653939f163d6a9c8c5c520fd454e02e880d02cb059490a4e7f8bb617e48a98e7e8d971c94365538f903a197a9c6d09522914e2e02d815301054cde37b84ee80a7176c02993368a7b08bc29e53898bb6014499b538787d641fa8abc0f922ad4e162588d4ea707176c99b4833807e20ca9c0c4e90dfd4dfe41c87b4a6fb011c911537b873a1f647c48f5a87ff0ffc55c53799d0a13029bbc2d1050911463cc88810f2a201c063865708a14dd62838493218a2ba23f3c5bf07921f9c0e25373838606fc0989052a6e30de419c9002a6df40cc277474182ea19ac1cf84d30faa1f5c7918ed31f9e1d029b6c10b1fed4dae1be8fec8ba7174c76653598dda41ba702c55309fe1b7c704933f1ec11e26702872c888f1e243c687f910e61cb4394851f088d48162e284c0a057152c25b4efd9dfa148c8154fcb9f9604fa3a7c12326b11d363a6874e9ccf02cc25a87651ccd0d061a09204a6d305d47a1536781824d3a9b2c03b010a4d8e00a80b6a6c3152c0858188a6bf14240da8582a6bb1bb474f535b858e03ca768c1b51da14d6608d87f0a6af153c05992269f633ec47b24eeb82ea3baa997c50b0aaa15ec36b913b1d8a047c99790190e014d56288834b02d94d4e3739290a6a304c49a7c38d20a54d360ba837d031a1e0c73e8f231426134c818534b8dde1bac71c534980fa05b28f7c2d323dd4d1e36f8fb282df05bc2b95345874603cc19a92949eaf030406d8f57035d1dbe0ba80b308e21dba38dc4b50f050e261c483510a221c6a9a1c0c101d9486e7c4921aa6831db43ee533f8b8a1bfa99ec50d08454cee17f835a8e971bb43a58e72a673060438f839106c14bbe2ee861b25dd09663d287b11cfe162412c533783da454c2fb4edf88523b7c227533589d213641a58706a667190c3dc53318b82191a3a8c39301aa1d4429a853908ce13ac0d7532f9dda055c750532d825e045c82c532b850a0562994c36b0e320e5455b800aa64f1b64825455b81b205021b9c373224e1c041db862f0ab53df67b3837b07421f543ee8f231eba3c6c99386d9265229bc7168f7d14e14ca61bd83a10faa3c8c78d93271ece1b643ee8f5d1fd63df44c78ecd14e13df61b78f7ca64f29d47b38a1ea64b185c8a28093229d0d960e981d106c94c8e14f846687f310fc33f83f8a643476c0ac531fa34a24b298ec1cf03a20af2763c37d02ea1c3478b84d31d8d4c6e0598cbc87ab140c1ea53198a06155c2f14145867601bc0a253179bba35fc0fd8d9682ff05fc0d345718c7e15c298ac47d252d4c4e0d98e9895cf14441a98ae69d6b151475a50b78b5a39ac36882ed216d47061199180a28b16e48a24cc9826206cc8e048718aa202cc68388710f161ffc6644f8d8cae11f4386902d1092133e4008f231f1a133c39f4b038c6e2c0a988c36707022bb204fc09f03593f162888fc4a60b06049824ee98c863ba2987cf53073d4c36411930b9e463c6a76ec6c11db94c261be839f1fc21f52983c70d25fd4c161c68e50a2bb09748ae53038dda3d32980c3531d3d41661a58f329ddf3bbc85548578faa215c4228f23098e4162381c38d06bd178e39a87010e06) (ReplayFast.packedGroup 6 0x2dc21e8cf081fb418425983ef0a8611ec1de83bf0b3e006c2b98823104a200479187d301fa250c85584290e1a133c1bb81590ca2097416a82bf057603040fa91bf0c1624b4286842104520db47fd40fd8e4a12cc2a1847b07de15cc4118801104e3e2479183bd077e4b2c07e84fb261a04ac19c86d51572051c485894b00d2182c994c50d08414c3623d8543261a15ca965c3ef096611ec0989367237e422c328838d1e36167c00d89291296097416a8e3303ea0aea95ac8af06d24a96170929ea52b0d3c0fa4bf18a822fc2798cf3125892c4e3058b12a50b0b6c9d4522f82064a528f9c3672549479e37490629f5317cc7d451d1857e097449451c38672217a8dbc4fb272503f645080fd261a229288dc06f26b53d8e38f8f630722490277acef50e5941ee2ab83bd20f531be009801b010a0ef401280211dda049488d88bb23920f140388c6ea237446c7818944a237042c80b46438c861ab287cd10f213a2b9284bc3c512ad0fe623c89af104e402c41287d30a7e13e41ed8429078a0fe484b50f386722ae2844c3bd1d02380c1e288c0911b4224446509f80e2427c286892ca13f0ef41df806900e24ad4496508980e201bc47f5065896616942cf867d0cae19ec24f8e12a06f0ef4081810b1fb6256a80ec82323e50ed61a283b49fcf020430791b69f330ef400980250042006c472913b238525364a688c50aa2152c4a9494d8a862532398c5390e6132d60638cb49eb3234c46884b30b4a167c2cb867b0c8e4ef44664f27877a004c01089711e823bb405b91a30166331207ec0fd0ae62254234847910da227a4a6c5450a7e25423f9c6ed129a3c9a1fdc013004a008400d91c9117604ac19c84f7157201c41e2877d0fe60fea7a0c49910d9254e1de89529a33195c68c495392c244ec4ab4951877a004c01280210036472489d88d0929f01c4227494d9d7a068c7854931867a4912489c3bd0e3b1b7c70444b3922612cc2b1871d12a614243768f4091c305d47ac8fe68e3b12cc38e8f98917b155444bc7191ec51c7648988970e3a4c1c49844b39226225c38e8931129e13ec2598953117a3de44a848bd8966254c48988970e3a24c44a784fb117a3b349b5882711c23e2438c8f630aae25347fcc10b1eb512ce4a78913112e4c0c47084b312a23af487c88bc8967238445e8913112e13ec92688251da60ef42598103021625347edc50308e53d067a68d8e9227244c4a78f411f333dfc4a84f41917a3e644708f4112a61c74498855101664d327ccc9131d62253a7a0cf410acf04c42b34f418e3a24c447083791e82159a7bcc37b21a9244e288871d126222f42a28f7911c215a4098856723a2254c373837b1f32253427990d512a24c144894f998e3a24c41bd83bd2276254477b86c119a13de638e8931117a0ef40ba83791e6a25347bbc6df19a13d8e2b4818120c933462828cd09e4f158c28491d08e3b0d9c45e83451eee10c44708ee712a63d8c4a6871d129e06dc7934f7786ce22f47b1894d0026009444b81250216347a7b1c3bd0a061b7c7af852b0a5a2bd44894f41824e22f450987911df33b4c9b44ee582ea43cc5094ee3954e031c5ad4eb3831a03bc0b98eb29d37031c3b28fc69cd304a47724e358c82479a6c6c8210f7533de15583ae86e70d1436c837299b70c2c37f444f87b60f1421483fb1ff2113a667c7f908812c4e38088650d591d7e0e385dd0ebd0f1e1e3881a961708346c64b059f323b4257ec38d1a992bce7bf824494eb3d0419749bb848a26ec53a90e7265129d653a89bb048a05640dc812d06f22bcc16692cb059a0de457e8a171e9e3f848098a2095fb13448d38a2095e7056428585550af62bcc57e84970f1e287257ec78f142d2bce2258af3200e4e62579caf3272e2852579c0c7250a48bc3ca4a1f8aaa287a53ac9bb048a29d457981b913de02841f5932f14de02ec05983c51ffe33ac30383ce95e7091487393b894eb26ec1228a6d14ea4ee40dc4ae7859a0dec7c98f7694eb439c4f780a10c1e2b9c1a98e350e01287e2848fee93773c2c122492581662882491c1fb1b611646815936d0b76164225bc1291df111ce36f84c0848b11cc4dd8245161613ec0958a1f0a8a3b3441288271cc63e2495184330692248c582810b26da12dc7ce814107861b047bc8af2924711cc4dd82451616287c76688271f124a8c21983490256140c36f8923067205641b3892515e63e74081901d0981249623989bb048a2c2c76686df104e3e24951843306923b8a491c6df08e626ec5858a1f1d9a209c7c492a308660d2427d812b1fb63b8c579447399ee29d46678cdb048a2c2c716882f0fbe3b04589837b1f8210cc4118f231e1a147c4008cf714ea04c44928923071a414c06080d515fa11cc0808af30fe2047494c4e5b868e1fc408e934899ef287c66d8245161638b44118e7d124a248c8028e3b16260e240ac4cdb848a2c2c28988251da6336c7a18a1e99b7336c53a8175143d336e2188cda99e74eb42894cdb8696336a672c0b30a26396c0c34cdb960a05641228b0b143e04c466d8af3024239a494c806923b6121c289911b2231336e1228b0b226a287c1228b0b091a04841228b0b0a8a20943e98ed30a0a1b7c81b84c099a304842604ccf88620562587c103213d2ac67f285728f9f04b43e783308c6b14247b144d188fa)) (q (ReplayFast.packedGroup 6 0x5b40348e66832b23a44628175129a12bc1de889b025246ac0858643032a400c3c88793066a398c7c486d926da050403490970676251a321c37f11d1157607e83fb11d212cc46290050f32220478d855d12c1114623e84508abb0df480286e90f32220448f8ee90c850fee07e88d907f6157444d856712ca253444a8961260a247a44ac37b0e1a3c6c78a887911020cdc78387df1206341c1cf862f123e0b14935455d81fa0fec46c83950276070c2ae930712ca3d8c48f455d918a04ec00980250042254c257810b024a02dc80b43fb91b212cc0098025124206cc489812512b6157444a83fb260625c21fdc4b3002600847a080b707f60fbc1de91a3206e330244ac8a507de227a2aec1b312260ef400980210aba221c44f88991e8202dc46b88948abb244c2ae88ff119915764898339025615744ac87970eee3c8c78d88bd12d9157609583390dd2244c2ae80130042006c7a080b7010a25745b9894492bb04ac19c86e90aba129427b87970eee3c8c40b8f1b07b622f44a4495b924206cc46c84b30b4a167c33e93030cf6256c32b837b071a38024adc91311a6256c45282cd206e13dc415c33910563d6a490c8d91e162574490874b12ea19f400985a50042165c46980b70c8e3c123a5c3930e952486284895d0afe12cc7b993031e4e24824aecf0b09663dcc4ae8c57155e228262bc2cd1f192abe19c8ae692bb39cc0098021016e2abc490c553119a221c47fcf4107f5236647f80130042315c0da80b71dda257401288d9119a256421880b3113e04940858cbe91b3142462b8ed10b2e16944ae81b50c8e004c01080b71ee223644698f0512e9236625986570a123b442cb85a5036a191c2cf8f710cf60e0c46c89211ab1315e62b8f731126257449d84b300261694012859f116e244c499812502160e349ac89430cf6346262bc013004a00840d988931226049445b8933021602dc0598cc292bb0ef4009802100363d0405b8909125a22dc059895d0366224c489808500e2469462b495d81660ef477691a5198924261c191f291ff03f449b838311fe0da495280fd118a3b9c4b284b30b4a167c4ae867b0cae2bac059890895d7004c01080b6921303f4259895d08fa127c67748ff81fa247a46cc59f00360b4c96d929523d922162a693c88c8741a44ae43d78a8243021dcc21b042a31e2171c4f915ca200480e40fd8966008400d80fd01ae0b8c1dc88850c861944259847b11b21bb4837837707ae23c4845909d2109236632884b308f6115447888f50e1a21b2321c64311e215043b788d08c87190c46c927511e9236623d90e9258a208c1bb84b511b20de445b48d985b632cc8e84643910a1c3422e8642910b11ec06388f11d8223d4386886d0ca2190e46c82d50c8521b62a084292261190e12e82bf06ee42ac43f8f5d21090ee6171801b0042035c2b584b3077a0efc1dc849b0a1a182421080690c86031c3928f9908f6004c01080b7114e02cc4d791af105e18bc7ea9119058a23641b890ce8c871c9423d86431f32150427988a70ade02cc4178fd501dd190e39286431cce2542321ce6708f626bc411882f252e3f5432880f3058a190c45743b988f621b41dc80c719fe15ac0df81bb07f30dac1a88ca487731c941de801300423e6446f83c5016e339c45342e3896611ec2b583bd077e127c1dc88850e4a0b8c06388ed11ba3e6471e82cd07f226bc47a88df1052195c286841b109e4262171c56b093e006c01080d705c612ca442c3b90ad6127c00d802101ae12cc23d85a50b2e191c44286ed0e3e23fc687890911da1504575490988f62404833845506ee4892480c63711e123fe23d80c711da23c446e92b3059a1944226902c910b165c2d286470ad6127c00d802101ae12cc23d91bf1d76344406388ec8cb31c3422e43b98ad6127c00d802101ae12cc23d8ee705c6031c476906511e90b8e23d8d1081fb12cc07e818121f20ee4171865903020e0c1b585971d0e449a32cc97512da10a42a091330e162bd412242e3886203f432c88a10706150436a890905c60d9c94f4659870642fa1dcd0f901fa12cc23d856b077a004c1df8021077224fc2a0913b126602dc45b84f3016615bc412882f0fa63f549ab91a5125a143432c8609084201a407780c111070e3432dd37321ad19664a184b30b4a167c24f867b1276195c67743b9a1f212cc2b5801300420ee405b8659093e196c23d838d260a220c05988ae91070dec671465b8026008405b847b0ad625c446982cd01663f2466380c1071a4dca32cc3b921f2196498289288cb31504259847b0ae6208c79186590dd20dec3a24659877212cc32c865b0a8211ec2b9882f0fbe208c7918013004202dc1bd8f0d1f821c3c4428883071a438a442c67d077a44ec259847b0ad62214304860b093623fc8f28900910b0e346fe43b9a1f203f4259847b0ad60ee44ba8885085215042b98823104a20bc79187d30fbe46fc33e86e906f63c343a28fc10e1e1c4432d8909071a182c9658d4b1bf6126c71981c2a5971ff42d985af087d37f61de83b91bf237f42d987fca37f25d4832896ca1f303f4259847b0ad60ef41df8ee70dda0fbc57f85671e96127c4b6893f1142194416684fb21f2113434b89490be2143420d490b8c1e020a07ec7250b2e169407e86470ad6127c259847b077a004c0108e031c22) (ReplayFast.packedGroup 6 0x1ec43de858b0d961ed43e38e830c3607240048bb3183e30ec01780f9061e072c5e98587041a3882365c21b22e1002635b915703962ecc004821b0d0e17642d887fc8b172eec04990db0f6a20e43e38e83039200bc07c915703960c8419b85870b1e162c7108755009e1e045ee8665183e0c3c61d46658d9608ac33246cba30219965f1830f17d1175e25384b1136a04f421e8c1080db175c03680e5061b10f45c7406d97da175c2dd83bb0126073425384e309ae2c1403681f70456077c332830d020612c40b689b5027a2de419c800a861b08ac0fb8bed01261b2c1868bb716ee1ecc5d346cb845607dc5f680931846186c86d87bb0d962ddc5bf82fd0ebe1adc5c146cb81261ecc5f14665970a304c3d98be080db175c0e68b0517da01b433280e5170d1996186828117562ddc10c843280db00cc1dd8093094e138c26b8103096205b433282f9050226d4219806d04320cf40058b7880db07245c28bf7182601b407c875b21b5199608184d709c605b42538c09170e2abc10c89a48baf16ec5f68093039a08fc3328c33160a175c25884391846307486d84190d462dcc3da920110b61b2a2ebcc330cca16ec1dd8439047e2fb404981c91996186c86d87b5175a307417e841917f22dcc35b85d71069332e0e68b05184530ce332843d184119968c382f90502199421e8c008ccb10e421e8c33182210643328cc786422f9a332c23f0b8e073425584a90bce16b43088665231d330601f823b257d32fe1818704996b19f48fc4cab8ba21c12653c041232931e62da81ff0bb617e2637c3eb0115315e34f90cc96e717043518610960b178425584a90b823e6a557cbad027a2e1a535c5dd22c64a2432f49bb89ea3e0a266c4cd1045257628780811e11256e2418ca692b32c741e28b2e929f0fac72e47b38c3645ac3d9825a929303fc09249479cb20ba24a2c3cf0e124cfa491c15526c64142490c6a12199215e1be88568eb300dc3ac491989da4be2485c3911c8d081e27982069207154468346d58a821b523f3c0390fcd240627b936c91ff13fc81348f9836a2c12478c4f72055236613d918c91af0a0c88f46618e3e198246ac541235922f6096920c9137155483b486f8aa648723fcc48725a91e1e2a787870a42147c7d28f428f0f153c05984450f0e1fe4291886f0e59145e1668fa10742145c3ee8f5d1229226601d9048912f16e4710489594d6375a446c88d112a35c41028d80912b07fc0fc8dc2911b366c6c482111acd1b262dd86c8841322544469111040208246b94895912a361c10682151b1522566b18d61043635a2446c1f903fe248a445c5b9228d204e168926a8ea319e43a8474d872619e406a874c8f2b10f46f5410f8a9602bc08781888edf077c1a382488abb3834708867f1c2512f62148ffa8967004c00d8085004202dc44988b71e0624b20cace1d032a381a1fdcf5f062612f2103c10b207506662ab8896832b12c469140fd833241840ca83fb01fa066477388f5096616942cf88ed0cf6195c47685a50b2e1dbc453872521ce15542ae88f91f32222c0b986c10e5d06661fd819501fa12cc76088f5033223b432b820711ba0b34386837b1f3d1dbe32389011c35066676088f5114e3d040098021016e066444581b918dd066646e8f410166004c01080b70332153c1a990af0d823c3c103cf7f11e1066646f801300362354043807318b106560ca8199040e0b067608942840f066407e84b31dce234c0ba812d040e3d04238894b07b64762103c12d1dce066446984b3032625c20ccc0fd096616942cf859700361cf40cc85530ede11c43ca82c1036e15dc1a288950cf64c4430881f50e021b041038657119a2564409889e840f004c00d80851956378c6ce820711192256830876e858303f40098021016e006c1fd80d70f2a1dbc2cf9025093a22541c0928505b60d3c0fa82c0912b12cc009801b0d424a141a8808512311e5607e81990aaa165c2d28f410c8e1cf42cf867b0ede0fec25980130042006c06b80b70f2a225432b8cb5119922561de8d591aa210f466547958a120ef400983bf003606dc2bb841b121610723b7c0fd0332154c3ca4199833203f4284857b08d21dbc3cac4b3032a031c00d83fb0042035c07e83bd0f2a3d0449691a51a191dbe0ca80fd09661dbc45b47958e7a12cc2d2859f127619ec32b8d148edf0ef48788103227624fc0ba855103164aa43c1419981fa0fec25980210036035c4898199018e230400980210edd066607e85090af611a4974873d09661e5444384f7018e066432b88cd1e82253c45d4199896610a4063812901fa49b48458173101215743cc8f5903320ddc95a47958026006c1fd802101ae12cc063876f816e4c6a2aec563078212a42aa91b0832f11f40cb41959d8203f41fd84b3032a15742a8876e8abb15743ca8f7f12e91e5671d879911020de43748f7f20d225b22aece3b0f2a201c2ae46438aaa4cca2aecf410aba155499989ba8abb267c4a4419586f203f42b184b3078212a40ca88d311a2411c2aa871908d214ec0b98fb50f2a201c0cb88cd1e82267c45d419591a63c6c43f8ed506f204b425980c7033103f607e819512ca0e3c07e819526b225920cac0fd07f623a44628175155603f42ae893707f623a4259895312c223140ca83510a221b64767812d06fe190c0818ee48c87))) (q (q (ReplayFast.packedGroup 6 0xa040038bed086609dc129825f894e310c21e8c310876171497d8c3484a730f462381e18b6a1f0a09ecbdd009f094c09e804f0502001c5f684df09c207841d24253827a00240038bed086609d41d241e1a1da0bea09ec4d7009e0c3c2708cbe809f00240038bed009e0bfc614827106ae0c3c1819187027a10cc115843d17fa30341908be4827b135c271816d05fe129c5da8b8f185e30046208c11096204f44d2822b198d013e2e3800717da189417d8275009e17f43518e850c9a0dbc60d84391839013e003912917d900260038bed03ee00241008203009e078413a825283c300240fc8bdc809f002410181f9094e013c0f0858516f5013e0048205040608040038bed009e0e941388303230e303a129d121009d00265f5800717da097c00482a704a6083c8bc80db16e9094e15380db173100be0e884ab09520be2004c25f061a094c017800717da0ea41068211181e0bc41838bff00120d5461d43a9895a2f4c5de821b17960ea40af853309c60a9c15281af03710c3612f830d0bce2f341088c1e895b12b4108820f171512b65bd821d17a50c3612f81f703ea01741868bcc865728841bf89ee861b083c5c3425f83ee097c8bb800717da097c17d81f706562e1c1388e85061a2e22195c32b000e2fb412f82fb04a607dc27184d704320e9413883031d0a30540b685d718190e9661082ff087a306a195c30f06162e1c10c8c0885ff129c02642fb83a212ac25486250b9a16b212fc5e704be086410e8c0f0606307a12fc5e704be2e2c10d804e84bf164c0fb800717da074425484ad007e017412f81e884a7001c5f6825305f62ddc10c8bab06062eb217dc1d1095212b401f805d04ce009a129c1d1095612a42538ba50422083c5d98b770bce44e412982f98c4a3fa2140c28105f2036c5cb42f9800e0abc5f64281800e2fb4157828083c307e40f042ad840a4562140c2fb000e2fb414082f901b62e7c1788b9b06560ab217cc0db17390a0614082ff05f6001c5f682f904ee161c178830705522f145f48bdf17ce0d5440c4281800e2fb41d282808b0f0aa45f043a585fe0bec0038bed182e074425383a503f2080c1028bd316f62c142c2d13917ae10f45e843a5869210ca1aac79b0ec2455a156c2ad17410bfe0038bed055a0bfc18182f3000e2fb41548bf918320cac5f142ff800e2fb417d82ff181630241ab82a917ee0cac5f042ff800e0ab45f642fb800e2fb4156800717da0a04190832318320d5c5fd42f985522f8a140c2a917d5094e5da843d1761044e1b681588013497c0ee85bd1875001e0048c2905f20bc40038bdd182e162c3cd87b125ea310a07cc031005e2e92003c00918520bc417d81d3000e138426b80f8814f1f0441c85f680130024603406d8d3a44f2003c0090126129c2718281014e01b417c8303061e300c5d48bdf17ee301430d90db005e177410087b50f661f943ab877317062e6c191915f17f6001c5df83a5034a06e409d811309622ff474591392532161c219406d80122fe4053828105fe0bcc0498253094e2f8c6118c25181208042d887b3183e2e1c03691391835029e14080090b0a0d545e68281001216141aa80a703f22f8a053c093014e45422c2c09318062f7c5e490db03f2462a1aac2f10b0a2f2c5e2832306aa2f3a2c2c0310b0a1e6c2c581d703f22f822c2c0930eb50a06004809305022eb45d48bb70b1e0be486d865d17490a060048093005e0a042c282f305ee0bc46118bcd184a436c2de917a8b0b00240178281012616142c686cb05f6311460a866517b51b2e0498c2318122f34332d0db0cbb3a742c5458d85fe0be46124585801200bc1408253094e19742c682f9183e01b42c2458d8cba00bc049866521b61ed474186cb0b1a2f2a365c58b17b919960e78093095612a46098bd91872162c2f3879b0f62096c30986170b5a170461f465d8d82138426b90288b6316c46118c0921b64dfc36542818126094c6018bf921b61ed474188390cba2fdc2c58bc9061e30141408bff0bb216c43324281861e30140e785e70456171c036918f17fa0a0474246cb8bb2199610d87808cbb0c0c1838bc90b1a30122c7c00901262ea45db8bab21b60bcc17b87b5174a2ee47418b8c8b1b16f40ee458783ce19440e6825309be13842f78c290502463a2c2c04d18350c7e30d90db0d0e17643dd88210cb907861028bd281f32c1438240098126002407c81e1063e2eac604830f0d96305218fc30306162eb43658c2483c32f2c5e68ba5060e09545ed87b50f8e455a07cc00901260754018831f01f207845d5431f8b0a494c12d41e181262eb45d2830700622ee42de81dd014f1d6c3cd404f970a0c0c5c340098126094c0e480a90a6614bc25484ad00121d6c3cd858b0ebe00bc07c858722ae072c2c7858d06420c7c12d87b50eaa013c33281cf0bd20ad40fa80a70566009c0f08bce8ebf0024190831f174e0acc5d7475b8f620952004c00901262edc61180f90eb62f642c5879b0f621d8412d858d03951d6e049830f188a1b2e8ab85878f921edc12a4009866a024c12984a721b61ed474180090b0e2eb42c58ba5061e2ee4036804d1761162e018820d03ad161e3e38e830126072401780f922ae072c190831f0b0e163c0ee8755009e162a332cbe317d20c3c5e2458b81b619945cc8bc505622f3a004c09321b6) (ReplayFast.packedGroup 6 0x192c05d8b0319e905760ae84c906d6260c52384fb15960e0c28988271f120ecc5768a088993057452585591306291c27d854116162b2c2648a4d0e1a1ba43e48823104a209c7918f071f120b6c39f865107662c4c5044b0b82ba292c4c18a4709f615045248637221e208c41288271e463c1c7c48acb07063b9c526870d17e21ba48318727147a194436080d520a643941d984ed094628241a78e9e95970574523898316f627da1d6c6d515a50dce1a28aca82bb0eb41b9815d075a1d4c1b9c3ad06e6276c585930513692c2e1b989d9090a0eb4585854f218226520aec39502ba4c140054acba24e4a7c97e919e93a3478c24f4373875a0dcc059836b260a43fa1b9c3ad06e61d4e0dd815c86e71d4c24381bb075a46ec27d89d11d9a20a4427837293a32a648d48b668ea72d7c54b83ad23762d8c7f08849037612241b943ad875a1d4c565890913ba276c05985131a3a208c4e88f230e9a2ddc4ef4acb8ea60eb41c18acb23e60d9c0c086d515a20d3c16b824525e62bd43918baa95970eb41c191f3068a1d4c76688231e460d9c1d6818117424bcc1698af50e1614d439186d517562de456786e917e21cfc565865101aa478a5d5c25d1026077c32385c9050a0c74021894897430e543258b0300164b1a3a9cb61075a0e0c1ee91f316bd0f7631b84890f0d0eb61d689dd175626521d6cba107020eb41ee83450ea50eb61b383811dce2c1c169834503760eb2402c1bb1a9115860268dea8a3304a427e856107b641e473480c7100a0cd42f887070dce146482a84d497532ea44ee4bb18a6a14dc57a4baf96ca2eb67738ba697573b9c5d4cf4913bd2e9e7a48b66973b10c454b817516c210c45ce8a96974b17843834ba1952e2d847738b9f9e922d8a5ceccb315562d8a5cdc34525a50e2645f88c107112e662a28914972f02042fe475383761d4c5374209859a495c48a41fb83f608225c7c07d04912e36317881292bb2d3c307895c9717238c4728860971342ec3ee45c78b8e32aa5c3c46701f92e1627684dd0692182c3824b8388ce2dfe275905296f74a9c7738a4c96f33b344138f8925463b9c5694b7787061ba4386873f10d619444da89d101aa47ba589c34f16252b8e1bd833909f62b8a28ac3390a292dd69828b068f4f1c3c10187a722d514561bd84fb073a145497f438b87164d62585d1bb13bd2c161a8928495c721dc1d085158a2a3d4a557cf8b2545132638f84c8934f19bc9ba44c9830215a41c88f4d099239224d1ce35102524961b78fc4911f0d4c76b413d910204f243bcf0d07370ce41cd485b8c6e1e1a332c66513450fee74683fa8fff153431b87fd8e1a3bd478f407589fa01d47d441698a1606cc09881688fd7328c6bf82171be11f262a090148f8f0e3433790e48f8714b41b1463f8c7e44ec7c3804b10ee39723dbc71906c51ece11585e70e911e263af82ba83f71ecc3c4917903f636cc0fc8d9083f707ec58547b39af235d410c8201190245e46b5478b8f1235e46ba821919011e263c48c9f041a32623c4c21315c51e061df83c108be03f23b9c4d927011ae61a286b88e2b2b345318a0b2006269a369c5570e2a1b4c39a475f8cde03f48c9475b8022008c09291de884b1fc4212448189020f14221409f870e027a3aac5eb1dc20822379c34f04a11b3616280eb01be32ea33ac6750de64aca365cc6703fe31a2065c0cb1ca91afe42486948ccb0f144d2465d82664a6a326c71906de4112265c2ed0d7d10d621a8213043235ca21acdb1041e35da09ec37d2062132c386855f0aa205d409e934d0f223c1c3f58435120504f60ba813c813f06c4098809f1ed10bfe244863705fd189e1bd888e8bfb0d4c85190a102cd175e41285128b8712c439345bda0c63f4434945b181661e2c3ff8efa8b1f154424480b30c6e0bfc7a144c989c213222c6c3472691162e27086271f0d161e1c18367076116162a8902e8a93382473d8ea08a67125c81244ad836604c482c44ab9cbe2be2254c5110696403a209c41301c603ac62d441398d6038467d43d588b612721d4c5b5042e38821d2c59322e50d5e04981fd0f650d5636686be86430d24383430f8b8a104c1ea84ee861b171c11c86108607151496b818685ff1484291878908890bee89f8ca285f3073c0e882ba83b3076464342f18aa23d0c31b80b323a90a062e285c31ebd09de0d9914c84e306f46a441d983b2365212fc9ed0366282a0d4c131036606a2129c52b1ce5078615a8d9683b70a1412241d9842e359207ccec101f207640d98a770f1e28820ecc0f90176249466640f981f21b045798ef301f21b045798f0f0a921b7c50c41a586f642ac7618fc081f303e4219833723b606940ec81b313de3df47608a7683b33b040d280f923b610cc19b8f7314ee3df44f741a581f2476c219833706f24b341d087d51fc23b04510413d86fa46d481840f981f20d4c85793cd01f20d4c0ed8a211d6203e498489ee81f30d4c75881db215e2bcc07c92cd259e29da07cc0f902ea2aac1668b1081f30b34539404f871a3212017c1a5037d00261a4912e800f30a4004804f01f204f4140800717da094c0ec802f04ee0dbc325402f988e075c3d1881f005e078461e402f8bfa00ba0ecc281027a310c12f84a7187a311c0ec843d07d630c482680e51721094e004804f01f204f40eb87a3103e)) (q (ReplayFast.packedGroup 6 0x204c4de413d8be2183c34c848f139d02ae41585111d8202ac0ae818b16d625b44b48e2d027a0dec4178bcf0fbe060409881011f822d0456d418b90560d2c0ae8ec101560e54166818b0922189c0df8d3d1a82152c8608337174e299a313c54b092209141b684f30c4e1c2c2c2c181071a2bba0c5c2cd06960e540c581bf0cd62a820c5c37b12be25840808511030204c40c587d5122e2d0456b418b9f262d5c0bbc0d526a10576760882b01563b045b88b6f092238b44118e7d1c762aa4417882b1faa0b344ba8973020204c40c09351009e030408e8ba101e502ae055870d01e23c6c78a833710f221fc7838f5d120638b43178ad510262c22078c2cd259d02be14a8da2815714440558b6d12e225bc09e8e2d179e20bc09881011faa4d443f880c101aa163408e8b5b15ba4d5423d82c71d9502ae0558d4906da3dcc16692cd14ed02ae08085110a960e540df813101560db45868e2d105e1f7c1048377124e24a432d8b771cb610ca055c395037e04c41a585110a962f942798e2d104a20bc4148ed31cc63c1c3ef8fd5109e0b3410484911b760ddc32d80c1268a03cc0788103015e02ac2c28fcf03163fdc36086c30d8a1cb40bb83bb0e0218c42f8829b0d2e365c0e385dd02b92f961a58ddd072a06fc0988181020214444b28963066e2b645a0c58d009d2bf655389e921922db2415cec115fa20ac5a08be386f62f4c0ba93711e6a278a415cafd10562c2c4f089991dd627a2415c82b17a34c1c7a48baf17a120ae428899d175e042c4154b4193d62dbc5b88b411c4d2bf61ca81c31a920db457e834923b60b9469e4afd872a070c5f1837b15f92f8e1ca81c31a92350419c8be186da26f25efc33714cd2e7e1648b9e97b7073c0e6824897b327ac5898b4a8cd70df40ba87410cd6040c0938f3297af13dc7fc4bd386f62bd44cd4b1382560ce47154a7586da03e23cccf231da629d209ec17506f238c479a879916da04f45b5485182ea2c4c1bc885113c92f3e54f8aa7179e2a925e8c997133a3de44cd4bcf86f645525e6c36d04892bd608584f715e92f2e1c68fbe97934d047e34bc587b611ac4009022977f17cc2004bbd866e3b22420c4f510812e761b6871f04ba0e3c1b081731c762e743c882c51da61c7c1c7867506da495412e927705da0d840b9818d015242941428bad03be49cc8f643979bd20e5c6ee458d823a16325ddcd3d072e35325dcce3910252ede1ca93211a711d462a5879707273bc448041ad872606b486980fd084906b61c9875101aa13b40d6485b88e2216a007c03b001e02da5dac7eb08652ece0af8d48849f00640088085049d2ebe27984f7132d2eb633c80fd1e751fee7b587fa974f0b441224ba180d24d520d3c52d034d2e7e19b8f66973b0de4096866a96f7042c27b882a96174dc45854b7986723502415c2cd10552dde19b924496a3060471b81ab09c615625a0c10b09ee4e4a23ac36d246d01d623a80748ab315640514b1386f23cd2585ca9f160b04ac8e14af586724dea52dc71f14e20e3c8ae41a984ee14b40d446438e4a190c57940ed867a01bc1d1934101d9230637491c6917f12247fd481b8722196a3fec3391d9111be237908a87f32ad47d6858e87134c1c5b1435184ba05620aec0511035027e0ae8351118222fc1c4809f13ed0e260ae838907f20d440ae838921ce291c2a08a49090a46ec8608a4c87130e241a88a4b02ba296c5268aad10fe3d743fe8b0494b732cc1c447fd86a205740db8513148d0ede360902887130d445258a490c6e15341c487fd14990e260ae838906a3057452d83f91616296c1db815d08622a6c7738351153a144c4118f23215629bc1bb836923d1296e1db815d0862296c38c8b0b15322e644128ed314de2bd40b98f42961713241db4aed890a11fc5a04a5b876e0574218854f0166144c4128ed325062a642c78a9a8993144c77c8824876f057421884c902ba0edc0db914d0a5614b40598af522150ede1db8b9d02b90ede0ae8431076e132687391bb152e4e8c5b143b782ba3b9c1a88a5b076e2bb45b043b782ba3b9c52d8431076e2a649d18b66876f18dc0ae8351016613241b483b71607357413f8ccc94b710c452d4aeda5b62bca565d103050d296e0db8983952e2e7c5b047f990fe1f267ae85128baf3b4c2eb4519890a4302178c0c10ff1094e236846f16bd0576178815d0a32094c50c45198f920bc44fb8a5b05e2057428c8f190a5614b457a8a188a330bc40ae82db1466120c4c18a3300e2142428c8a3d092e431c9608cac94b7296c17882d31431296e52d838105e22924525815d1dce293450c836904ba2bb48778a0924560b2c7c68a3c94b70bc44c18a3300e20e045248a1906d22bb4504808b05963262178d06105e123e6006936285e30bc40ae81b511f2296c129c1b50302094c57a4a5b8c9602ec5798b0314b5216e059854f085212d49e142f185e21f267bf815c85e31f244ca89dd13b612240ba82f08f931f245d78a988f93216c3e4815d07020f7454d8b4315e604a41b4825d032643bc8de8b5090b71f240ae838110b62d9454d8b430252064c5a884931e520da412e90ef2085216e1ee8bad15311f261f587c91dce0e0442d8a9b16d23ca41b482d304ba0ebc1ad833505ce22f242dcee710b62e9c54c485b8906216a3e4c0b300e233349b28c748993) (ReplayFast.packedGroup 6 0x49dc17685310fe2485408e81e50b22466c3c44697848a476c967466582ee152c34b84f30e0604049a880c10cca2d7456f82c71f91199607e924d104a3c1c332838d06da0b542c292770e161fc4396862f0b211c0e07e83f88d2f03f41a583f915b22c3419b82c706da0b546d74665a49a20bc3ef843308830cdc7db43f982020d2c0c081310a22182c2c682d92766013a0d1c0ab0882190c0d1435f890601cc88c41a387f202ac220835f034512ae255818686bf060428484af06be1f8424c8f19069214ac36382f7060e1c0a1afc54b0d7e1994360835f139a26ac24189bb058e01cc40a46658d7e022c2a58665139a26ac05984f5078a120c0398e250d2e2752332c4af01663e1419a87010c060f3c39783370cc91cbe6f58ceb0e230db405d46bf8a12182c82583490d821b7438385fb049e0d7c45089cd016613d41e28483121a1cbc4ea435f8a963c3a0d1c3f90156110476081810a1215a425787110d821b7435f87e119b2126478c86090dc60bdc37a834906160c1c293852b13ae26b41af808d08e2068c90a8ded1af607fc6c946bf816622944518509095e273c8fd86bf09ea120c3058349121a1c1c2fd89d70e5f125c82b47118a1212bc82586bf09321b1e30486ff09da13a499e841b0082329c8fe86b50d560a8482946bf935a02cc2a584af139e47ec04584f5090601cc71289d70d2f125c6564393821614242a587e10932182419a86ff09d24cf420d806907860e4c09f44dd89ba13b437f46538c12143473a4441888202ac326c3950c633ba436c904b0141110676080ab071a0e545e581810c620e540e1925d088118c61ca81c3024e1ba41bd863105aa097486f836d05ce0d8493d870b066a247478646318a96091496786310c16476a318c4ed09ba3c3c7c286c1256111060938441170a1b047c789bc8b2309741b681e5050d11061e38b0d10be26f21e3c339066e26b20b8c6e902e104269378043003a02da07dc349241502ae0558f7f021202ac76080fb03160f1c1a5837b03b60dbc1ca81bf0a9634fc19b844109e643ec98788eb11da29941628a731772077c8b74441a7462a7a1e3cb6d24fe2a9a07dc10901563b0407d8afd16160dec4f092d913310d563928af2821302ac7bf8109069602ac760818b06aa0e540df836f06f60b3469c8d3f1a860cdc14982a105320a7c6998d471a5a4f1c67e435583160d2c166835486bb29dc93f8b0c86ab0e540df836f0e3234fc080854b259a0cdc55188f311ea29a4279930f24ca0ddc191904503de34b2084c0ab072a0424785810f037104267608355059a030c2a58631259a04221aac0ab01f70e540e1871906de435c7ba8181260a0e341b080d509ba13b414a80fd01f62eda199c99d16262a320c4c11d0311076e38c86eb05da0d520c5d35101aa03f40678719071a06041b2813106de0d2c08086d90c9a047418e803f26a906261ba81e50639043e392930515e504265d7899706f64c3a07dc71906ca0dbc36c84cb06920d843828269108d030e4288aa3160a2672055c0ab1d8203ec0c580c316e23ac4552837d020225a44b6854b200a1e443c98e7d1da61f343ea824506da09740848fc115b5042609686e906fa05d41a581df05a2076c0548189020642e418a82e7066607ac0b88b8f0ca2009c04b82bc81873b0405580fb0316164475886970185031624484f500e617cc1e291190ed21002061c2cd0a960dec37486bf02ea3d9c0968fe102e20cdc1ae87650f061fdc3298655120e241428f870f021e02cc244832f1c7e110408480c501860f1a35fc6e906f60b345338bdf122e2b9c3ea87db15263c8c3b587450ca2122471f9119018201cc7278a8a8d2f0d2c166854b095e0dec3748af306da09740ef881305a20a1431780a9232e186434b81751fc205c43b287830ca20624081831505ce452c0f58249057a01a49a1469785a22a4c2298a8b078a370230cc47d0cae3e4c35f45919d622aa471d87910fa609145cf859115bd16ee931922a8b2309741b6881305a2077c31782850152216c2408b5d08a62d2a0c6cfdd0629062e76080ab01f6062c0c68eb10a4b1c3478d8f491e2a21e419b8f0714ca29cc5c68902831b152c7588aa702ea38ec3c88e7d1da61f540c68b1101520db4553837904ba14922c7c2d1241114961cf8fc1058a482456e418b81e202ac07d8ec11d620d2c166818b259a29a419b8a7706da37720c5c2cd1d824b340c541cb86da077c12e937683170b3453b836d05a236ea0aec25d06da48b209ec54b02b903ee76084a5027a062c5b889e712d6259c2af84f706f61ba45eb812b06723e3c3bb87791f121d447bd8f23102e398c2dd832d0662177c35b84f70abe152c25285910d8e1c4442c87470ec218640e580fb0a49062e09e8b7b1d8202ac2c7854b059a2bcc1b686e906f612bc12e818b17a605d40968fe11ece0d743fb83370a3e26ac16881df117d062e1b6837b071a161486f870b0e463c3444087df122e062c4d5466b8faa148c7b6463186f62f5c19c921a8c4f0dec57a458f96f627aa09ecec1027a163c983837b1e3621e44408f070fbe3f0448189a90c5e204c4dc458f93d20fe60858fd917ad04f6078813c83170db41a482d1175505763978efd11e104f676082cd16f60fe419a8337031626b4439885502ba1ca409e8efe83171e342c7415d8c5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a84091811b0316110678c8e050a9213b41c4c599009d062e981818b13d60f744f4418b8dbe38241e18ea102060ce40c58b71059a02cc244905f250d062e19c86df1d42040c2a883dd0166061c76984470fae496c220836d15ba0d246ee40eda606277c981812b067202cc0c5834915a601bc163844101da1f643ed80c11f121dac55c9119168a11c42dd8b52831737743888cdc81df140c36f8fb0811b03bc050808d071103ee1bd84c7073d02360c5808d06f614ec2898823104a20bc7918ed30fbe3c347e08523020a26d419789a50db2040c07d453ba60a2c021c4c0ef01420e22239c51308e6339441283c302063c1c76e84c089531fe478d43f980de0cf40a3438987120fe409886df02423ddc0808fb326aa0ef42958041023f06041c6811e87f30e241ca81c306f60e541c68bcb1a8612a41b6869687130e24289882f0fbe20943e988231e46121c059837b1e1a3c6c7e08eb7048a2e34568438987122d844ab92cf034a0b3456683f916bd0e2639e83890a26208c7918f1b020a27721c4c38916c1134e2898ce519e611cc41281030a460f0c78392690e5511ce0598e650a25113e36f81211eee0d2c9aa912b0e010f3628186df02423ddc1a5912c85e344ac38240ef81420bc404680ee823f0d9464240ef81420bc41e680ef023302cc281844e81df0fbc1788b6f07de047c9a880c10262258c4b28503072a05dc5ac80ef169204645cb8ad9058e2f2422040ef885211c405983db209e3b7c4018809058e3b4c7ea8ad9030e03bc1a9922e823f0fbc1ca81c321ae258c4b28395179603540648b59206611c43c3862f161a0b542c841198232047c3f843cd81420bc42819303079a02cc227c51319ca20940818ed30fa63d0c2908e29078611ca1e6c54f16da0bfc5b743ad88da113c8484391879a1302178c2f115fe2dd2178c391072a0bc41f78b6313be153c059848719ca144c0988103104a20bc76987df1faa1104569838d0bfa01a475942f1872a153c05983ad059a0bfc5b48b6105e2206a1d6c0b3072206042b4839516be2d9c4ed848719ca144c376881b0e3e3d2c081882f219a15643ef8b95088244fc2fe8ace85ff02cc17f925087230e441f78b6316d20eb424387870c5e204c5834391872a04ec0e183390a9e0e445b18fb916cd0e462b486ed07221c7c5a88f4a898f1f543cc87d6820b3b344138f8910463c8c7bd84fb0dd20dec19c812b15c6069c1988f0d0ba60cb40a381050f4d05ce29681731f2911d6081819986f60ce423a408d83320232254c4ed20e111d69408f17073a134c2638fcc88d70dec19c93071e5a2d821c4c38913b1029625392711d29023638c818106de46442b485570302129c38c853b1d8a44ec02586d70a060dbc0ed90a70236397474992711f0e16b404685ff004e1c1405282f50f6d113e84e85728727118407e435d890a18dc4a38e971f9e0f0c72042e39d9a20bc3ef843312620cf457d875d05c6040c5788333879613020d3d1b71d9906360d3857c82bb13d4235844e827b05740c340c3831a0c5a055c635215e1b9c3608ef68143030c09e80a101560ccc3c7834b0fc205242a5839315160dec24183c50b621f741ae8a6717be48fa1c9c34b0fc2152c257835d1e1e3e1436083370e02297c30180b3078a0f3c397435d86960e4a199c13d01560284061878f06f605241a5839506662a847168f2f104a2f7c731835c86670d2c2a5833309e63c4450086c126a50cce0a4839506f62a848558f0f1f0a0cdc43c92cf0d82298c7698f07058a2e141998d07020618bc0c380a908ea29c209ecec101560284061813d02931c6436c834b09523ffc1b781490c063f8c399852d0c721a8c8c887811f0d04f61a5813c8c4f040c003413d8f1e04f21c9c5110c6a42bc36e86eb0c1617ec16c93b3218e1d7c07e86ad1e7218ec07c435d8ef642bc27686c11d1e0cce0df9058827b2aa42a5813d0fc22a340598483078a0ccc53482c706be1d9c76987d31df50cce3f08a8d078a13d424185110bf623d4479860b215e4cd43608f39121a2a5424b8662827b2a8c279924d105e1f7c09e844114d104f655184f3249a209478388f511e61444305813d0d821c1437786eb134629da09ec7290c5e204c1ae40c38156193409e80a11d820e5406183330726189c2848fef0a5614b419a8ec706fa04b43748e3b0f261f341968af305ce0db45704627814219921c9c3351f0a266a199c78f1339030e09e80a101563b0431380c283474c1c55040c389ee042c19a854b11c2030c0d183330d820e4a09ec0ab0c9a04f20d1cf8f133904f676080ab014204f40d186bf26e23d243a3cbbd13551afe5e98f85260e0f1e19b898c83471d1c0d1817506f20f1c3e241a395461f84199413d9d8202ac05086bf0e8e0e540dc84af215e1b043b081a30fc21c245ec84af1aa604f48fd476186ee0e540dc8d4105b22eea3a3c56b01851afe05580a10cca1f8485786c11f1e1afa332cec117a22f8a0d1caa316de4a844f240a18156068c0508664895702cc25543278ebe0f0419380fc81431d1c1a98395260a02823a3c1810e320e541c6930502ee0d9407e8ed7014119960d18eb10cc91c0e1ed92188ccb068c0558ec10cca05dc381466b86f6499c335839e8e0703f41a5851107f21a5c9a880cf071a0404098856906da437c16a825d0b0a) (ReplayFast.packedGroup 6 0xd82235c46d10d9113e238871a889b00ec491444186fe1f3a1f4c5dd0cbd00de01b86c887cb1e042b643c781aa1f1a1dbc4e312310ea623884b481570efc05543a780560ea21ccc72109950dd62a5890086cb16d48ee435d813e289a193c04720310c3e36b931885ff49dc82242f197b64ab2171c4771cd1094e04e8f50837b17ac3c441a781b631820d2c87b1e19068e6dd8df303331a346f8417385fa130a08fd033023d04f61b68584821f0bac80f40ab8b2e16a419340a1877e0f045c3408d86f61c34777400981420234004813d021e0e240b993a302e6153c08788e511c60dec0cc8a6106a63b5c0558a9a83330e540d28631153505ce3c7866d1539043e1ca85091fde14ac7de9395143e05cc0878995260e2a6a0b9c3950a123fbc2958fbd272a1e3c54e413d801204f40b9818b8aa64d1a0b9c13d001202341ca9394827b00247bf808d014204f476092cd02e60b345b24173a59a3d241668b66827b2a6454d8ec101e22a72087c7fd1751041689d86d7077a140c7b785571f2e3b1431f87191f550026004864d011a0024050810502e6043c0c581991d8a040c7f5813d03461ba41e3928a83473fac762810306f604f20c5c18b03333b140818eb483173b1408183492276048c7f5850320f6155c36c81a71112076c85387ef0e0a1bbc71c898e827b069c4ce410f82e604142a2810f031605d41bc8845027a3f04567418b95322a74530848506f62e2448b410f820a05cc2a2810f06f23fb40c5813d16ce4304234825312ba2bb20c5c9df0a32276a087c545153223944718a9d0dd212141bd85731046076c791874520d21944547810f14dd05ce376871302e63b147568305156d05ce1ca91a7037a3af41bb81050a8a05cc0c581750a8a3fb442289db122e26920c5ca9914c2265424289171e563e9a0b9d1a70a8a1b641a4935d1fe22bb4278856f104639f471d8b7913290416082817303160de476281031fd60edc0cc82cd0e8106663fe89e483173fac7628103154606644cb4173820a1c944a98b5f152e25541bc8b631fc205c43ea86510cae076c48b8b4d159a2c04087cbb90dde07c430083e4820b1c4c0828ec5156e0c147574105a34e2d7c54b89d91c760ce473e87d5072a469c0de8ebd06ee0e64164871516020d241ba8d3e80470de428b4009811a0e540df80a10012008c07681050e7a043c2648982821f2a6c2548a96820b04142648b6312ae2554430410597162a72011c023020a043c2a284872181043e39e83e8820b008c39e81a308820414281873d08e6068a082c46b1329008e3c7802302321b7c28181a311ce23a4376844f1ede0e9a011cec1153900260468395037e0284004802301da062c2a882ff0a49008e1ca81bf00460b8c5e68d4880471cf408281a2801302341ca81bf01420024288834b01da1e3c01140ed8696144436f81211eee059c84a82f080472a740878a9680130234050802301da05cc17180090f9627aa004cbc300121132171c0ed02e60e540df836501da0c3c0b9c17313c62dac16683391ecd05ce2a88bc3076e0b8c1f440ed8ffa03b2011c08d014211d40b9835d00462aa21aec02306b911d60c583dd1531113e28186db0c061bfa1c4c34b0dbe0e22226c7cb0e8d110628a899a878f0ce41e343e9888205d47648339155627921d3cf6b1e6d068e4cb81a315450d967758d49074e2f82082c35d13360414554435d872a06f46a4836d131e0d749838aa686bb3b3441787df12620d741a48b7886bb4c1c534430f8dbe0e9c1878e3b1d9239f419a8337104626a4964935d09f2272a187c54517860b8e00492cd173a475a004c3490011008e37686df0a064acc32886790046266c54988ef1d9a069c1968823020620042608ae507962a2a011c6ed256619e432885030dbe0c3c19a834900462664475875d065a040c7b2926105c5008e2a280231326263423c8b8916ed0c3e37692b30cf219442818bc30dbe1c142f88009061e266447581a7065a040c902430f8046264c4c68479089a49e2011c50309f63b344128ed30fa63c1c1ae40098a061bb436f8705256619e433886751b1e1bc4253800926ba211c1b280190022008c7af813907d20c3a1b2c52d0a560e3c1b2832c88831ff44f143b78ffa27821c4cecf089d0cb63788307975a4aca0b9c08d132e0e540de8aa10aa22a7c36f850303460ce455183070692298c5bb87d71da605cc52d43079a7e0db4538410f8dda062c2a892b30ca219e408784850c6e15cc41288291e0e213c8e983b70d25062e54d8b6116ca04f62a284851561043e54c8b5f16ca2d3c71d846d1e6103b64ca89d913b627742428fe525890236046810f01d903ee1bd887681db02840468eb1031603b409e89130aa6060436f8ea10246046c22086df1d42040c18389e7059a03ea183c6df08ea3a8209ec18b027a244c2a98f190302142436f8e051d423d84276812302360e2209ec0ed03161b7c7508103260e3c6c0d292cf10f20b141668ed3135204f44dc418b9d6203b41bd86e90316131c4ee8509065a2d0c3f084991e320d24363830705ee0e347d1432d82560ce455c87771ef60cb41738af3071a437a263d3070a9e0dec7c281a5066a02ac4d2418b81da153c059818b16ca0b34335418b90e2062a223c38d01aa2dfc230418ba60e276a076ceb101da154c48981810dbe)) (q (ReplayFast.packedGroup 6 0x125c0c28ce1227e00ec9b28d0b016e33241318d49243e11346f5886f0cd6031c51e83c5146106160328dbb0b7637bc051849908f202a406d8d491a1615dc12e8da305160a140e480930d461a7401f91431be237d48398deb0b66186c86d85d9063e09dc0aa83bb0f6a20d447f870f08ba19aa051c0651b7616ec6f7847907aa104420c8deb1be2028c670913f0076342c05b8015011e098c6a48da304aa1ed47418757055a365c0c282831afe08440e241859be236ec14381a3198208a46ee821b1419028e23c80651b7616ec6f783d5082237ac20c8df10b66124c07e83eb185230b405480db08923524685857700b209746d1828b050a024c12a85cd007e33043da81851bba20e474a821b22ce1c640518df487ab01946dd85bb1bde11e46148c2d07aa338401d9365016e098c6a4921f0aee11340db8deb013a21bc38c8631059a28dc1e28a4887ab18fc22580651b7616ec6f784790152036c685805907aa37d412e8da3050a024c86d803f0f76021c410823f1be21a1c721447980ca36ec6518479017616a60728ce088f3328c0328dbb0b52338423c871f0932180a394c70d1e2a0cd43f0471f994616a4670847907d601946dd8c29185a16ec06f8def1a92342c2498577012e442405b8deb04ba0034021804501ae347c6bf828703024c141078e930c8e1f9c2e491ce88f301946dd84790c9b037c68544798c9a01946dd8603092e03f404b80b7001a004402280d71afe09742c2838d1d62083c143872108f21772326c0651b76180c06f8d0b012e44241ea80b71bd637d40228d7f041e07143cd87b104ba46246d146038b7637ba2d4cca300ca09ae0728dba83bb02a46f98729051d019603281dd143602ec670826b0b523c6424c85531bde180c6f98ca7087237aa301c0bb01623382057c0af1a1516a613581dd1436019416c808b05b603e40ac426b83ba02ec6708a1b00ca328c13584990aaf039c6f7426b83ba02ec6708a1b00ca09ac6f986a70c0509ae0ee80bb19c2019421d8def0d520b6421e8deb1d0a2ed20eec2d500c902c621d843d1bde10446f5406580ca293c50d84891bde128c0ee8a0b04d610646f8855704de09fc13e8da319c235fc05680b103fe365c14e8df50c36096c2b0c7b51d06497a2abcdf3237216a2135ca0b149e12246f78ca304d609fc13e8ce11afe03640fe8d0b0a7b0a6c6cb426b9946282c6f985a90e661ee42ab826b0a7a338413d8d7f0fd6084c37c8ddc8a7b37cc054843d0ac20a32135c26b04da1fac204cce106ab103c3ca41dd80ca0b4450d406580ca05ce1aa864c80cb0194137827f04fa368c6708d7f012600c42048ca303ba154c653817283bb102465181dd0a0e019413f8ce104fa35fc018826f1b46024c2bd841102e51026032827d1afe09fc670826f1b46102487782a105321c7a204c1dd0a0e019413f8ce104fa35fc1378da3012615ec12a87b51d060e9c06c8df11a16103c14d8deb1b2e07f40e241dd80ca09fc670827d1afe00c41378da301260b4420481dd194614f4506848901b237bc68583d50e5f0a6c38fcdf506ae365a29ecca31afe1fac0fe85c10a7a365a2eec97900e22812204c63f04fa35fc1378da30a52155487792010532365c150829f1bea118c685861b0bba2dcc3f281ff1be10776045914d02aa23fc919817384aa37ac88e87b480cb0b446f9825d1b4601940ee8ca302e609ec6bf840921de0a8414c882d1bea365c3da805103fa493a204c2d104ba01940ee8ca302e609ec6bf85071b4637cc6148c2d0af620b43da8e8311161fac0fe82130812365c6ee85e7076e4cda0b9cdf319c20a3421e80d91bd6342c0268553053e0d6c99d817283bb368c6f981dd227e09ec01d8d0b1afe02dc04a92f122ea1ed4741872b13623a64877841108320a646f58df10e3e365a395c1551032347a0eecdf319c20a3421e8deb009a450c740406584ba368c6f982d1185230b43958ce104f6003c6bf8ca3005620b43da8e83112e07743f581fd0426142c6cb8ddd0bce1bdc032472b9be602a414687299d1a1e52301ce810c0637ba2c4c4371bd500163d287b115ee095412b8d0b000a162430d81ed03c237d238fc1ff038907760458ca30e3e35fc2dc802b03b91c7e13d8e8d0f2a338238dc0971a151c564188ca28e2737d46cb861514d51c461f5849a8de3177c02b81ec8c0710ec21c86028d93080410c8d9722ee328a363cdbb1a16036c06f8ce1194600ec118910305711afe07180df1bde328c04084a28d2f06c41c38083075e08c415c4679a51e28ba33ac49f1bde19d42388b548ceb127c2448dee8ce326fc03989a08b7703a407180eb0b7519ae4f983c513ed19960e28d7e8cc7031c512464d8c9616c46f9463f967e12746f74631945a28ac1ae8a230c6e0f14301cdf3246637aa2fec54d1a0d174e31b8a828b77342c17d8ce08b63287431b8af28b53490c52845918d1a16bc9c1456f840635aa2b6c70b0ab30dfc8ff4253894e094a2a8d39715790d7e165835e8503154c284854905021c12237c65708dd14ee038806f1575098673582608a4b0eac6a44519821612aa28bc0d919c113c6791886a809f060402744cba1be0bb412e82d50f1219042c844c99132025c05a8248898f1ed412d44b586f641a2254d04d273e05a223cce350c8211d60f8878888e7420c878426184c2) (ReplayFast.packedGroup 6 0xa0c05d40a3994636ec2d48dbb1946025400a80a307d6180c6bf8dbb0ad610ac6f88439074d028e6dd8095002a180c651856b0856028c6f840959be602e46708185017233846f980af012a35fc8a18794812b005413580af017233846f980b10ad6105c6f884a30cfa1a846fa81a303ee085404a808a834717642d790d9228902be05c8ce1194602bc06c8d0a815f328c13581a31be202bc105853c815f02bc1f58df3034637c42d7826b002a15ac4908df50b7620ec40e85d90cfe18541aa849f0896197a1aac26b06aa0b64219435585aa09aa057c26b017233846f980150ad602bc25141a384d602e46708df3002a1aa41aa81a284ab1a7c12a426b817233846f9818504d6328c05c8ce11be636ec00a856b01b610f40588d0b1bd6128c24d912b220109ae05c826b19c102e605c8df3002a15ac05d827b1afe07b42db86970ce907b605d827b1afe09b46d1856b1946121c6f785f511161e6c3d88585017609ec6bf888b0f361ec43d2826d1b4624846fa92ef0a7902e605c803b1b7637cc00a856b017602dc04d82870cb60fa430140b99b76328c05c804503c302dc04b864c8173328c6f98dbb1afe083c44587a3103e00542b580bb050e026c05b80471bd610dc6f780b91bea07b46f8868d25c631e406f81e084b70ad468541ed98ae193205ccca3041e222c3cd87a50c3502565d98ddc800316d42ed8c79107620f43d2879d03da00047104003a1b6000c710408f9afe36ec01d862f015215ac23485bf1be2084404a8ea90172368c04786311bea1a7480084a30c9631dc1f5825a812b15ac2df8df1042211a431780a904f2368c3188df50d3a43342518d0b07d6104404a825b9bd631443f3879b0a7e26bc3d8882504b61f4c30e84448c6316fc6f885b5042218c41f5841122ce37ac41e879d18a118c62df8df10d0e084424d8e61089637ac721924b18a116fe35193aa889b1a7480044398b6a083c3d1881f01be1132051cd7f0b6a328c6dd820f09461a746fa80a31bd64b8c8b3883d0f3a0712215cd7f1b760c9c6f585bf0ad61a8c25183eb08d2083c31780a9228e1f9c3cd853f135e1e943d8882501be1f4c6858445087210ac6fa90db24fa18c46d1469783ee00ec6148c2d082e37c410a81ff1bba365c9c591528ceb00ec7378da30b72185c20b8df10cea0fac2088deb07aa07146fa87a3103e16ea33ac4171be200ec7378da309461a846fa85d90cea472c0438d0b00ba1f946cb4675807639bc6d1822d05be365c05c87e50e35105e35493aa87d307dc01d8c29185a48d46d183e91be2081410d8d971bba01749c58087082e48521f4c617083219ac251849b2396017433e869f0896342c6cb8df522d236341f4465b8ad60c7c2dbc4871bdd0c7e6dd803b1be6450c6f585b7246a368c18f83eb0832196c6f88d0b0d1a45a473f87b50f62365c41c87bd00ba35248b382cf198237d41598396863f37cc251849b08960c7c68592490cfa08fc335869f00ba1c4a335c03b178d196e6f98df10b5e36ec3468045012e02e41398da30c2e18fc6cb82b51bea1ab48b385d9093e20ec225938e8c7f176c2fc881f0f5918c61538d968c3749f46cb80df03b917d66bf8ca3185230b40fb87eb03fa084c3548d971bba127c25185e70dfa0edc1ef93368b7719fc8b24585a2d2342a25fc29d1be912566d1809301b6342c21c8df50d0e176486d87b5107217d21ddc3bb19c111e62e6827d10650d961b282110f46207c06d844da2ce342c6fa84398d3a43321f6c3ed03fe14f21f6c61b229e07121eac921053a342c6cb81ff04b21e6c0e241e183c2342a1ddc4391bdd071e1578df48223024400a856b022237c41d3879b0f6203646858921052a37d486d8da282231a9c00a856b0b82467c6d180d9093e342c22d872e81ef071c1dd84f907da0f1440b805501ee04420b9cd7f038a0d940b9402999c200542b58029094637ba18fc03f00b2440411f808684ab178411f887483bb0a9c68540af8cfa00542b5843b1bde1aa43508df5015e0726225849a815f18546f885d9194610f46f58e8d1afe1fac445938f0f3502460498091015d068e2b584a3030b10ec6f7417383f237c48bc8d96822b44ac6f540659bde37cc35a843700c9028e2e5907e80cb4e446f54029887610e46f98e611bd500560328dbb0146286c2dd8def02e606146708029227e00ec68580b7002a098c6a48115092a28fc06389f9071a1a5c32d411589364d940af8177194a06fa014c18519c205cc0328dbb014616ec6f78a1b1186231465180df1a16025c88480b71bd600340148043008a347c6bf820f038a282c3d08775022a28d424a860d04ba035c12682870b0a07c43208e6a822b01c41e28114830b05cc33e80651b76028c2dd8def143602a407280ad01b6328c6a48d0b00b206141f580b1082210646f9825d1bd637c434e8da3050a16cc6fa90db198217643da8ddd1072086c2fc418580ca36ec05180ad02e619f42dd8def1436077424d86a30d3a112c6f88df504ba368c86d8d8d1c8505ce05180651b76293c33a82cd059628a450584bf0702294c6f483af06fe1b1c06a89f88147028c05d8ce108f201a40328dbb0b76036c6f78d491a1615e42bb805902e6126424b818502aa23fc50b8a1502ba28620c2c08520ea394c6f593a51431028e23c80651b7616ec6f780a30932))) (q (q (ReplayFast.packedGroup 6 0x36ec00a80091b2e37cc01a81f700aa37c4346820504de01646514055805e36ec0148d971be600d402a868f1bde0c9c6f5808f1a160d3c264408f9b4607dc0e2825919461e6c11f866480ab005400481f7059e02243e08d0b1d06226404b8ca3111602d46bf402f80520b5c01a4029802a00246cb8df3006a07dc0148df100aa36ec346816f19c2036c0ac8d0b051e0a2c0e3823b1bba3524017808e838f036c68580150012328c05f81c682df00a46f88df300aa36ec3468d97006a07dc135816f063e1ad46f781fd222e37cc6dd868d0b5e368c30b847f0c7d05be135802900aa00d40b7824a84d700a46f88df300aa36ec34685af1b2e00d40fb9389194508166f98dbb0d1a0054004826a80d700540048e78805337cc02a8dbb00521a3c6f786831bea00d4307860b040a08fc65181c500d6342a0e2c0df1b7500a602a8dbb006a0054004802919c20564147823f01ca328a014cdbb1b2e37cc0fb8089038a0d24685823f1bba328c6dd8015001202fc0148df4840b36ec00a8009006a056414382af1a16352435f81c2838b37cc6cb8dbb0112342c00a800903ee056414382fb022b00540048065038d02260fb80891afe08fc058c0df1945022600a80090b720b3c3e08e83228e071408a8ca280ab00540048e790069014e11d8cf6806f0fac2514035806a37cc6cb8dbb006e37c40448275007e014c67080db1a1602c402a40539b7637c4102843300a637cc346808904ea2b542d7831f04e637bc6d1826d0c2e0fac31f42759b7608146f9868d002a00246bf8433051e000416783eb0f82472c3ab82ad1a1502266dd8ca3040a01442c88df2806f00d46cb80531b7637cc00a8009006e10cc0448ca304ea0c0c5618345064633841458cf701b6342a191c43304e60b846d143038d1e1a0c6f780491be90b866dd8009000b0b3c00287bc84eb02246518df31b76014c01b8433051e09d46f78419001d09d63478ad504da10542c4426d8d1e11fc564408980a600546dd80891be5080621e8ce0811303ac6f78009006e01946fa80df219a342a032c683017d00de0fc8203040235fc6518ddd06160c241798df71a3e376435b808907d6105401b8dea80a736ec6f9867d00ca37c435a86ad0bb616bc10280530bee342c41d87a50f621c5413a82af063e368c97a8ce080cb36ec6f980150012182404482e1194609b434f8def00ca10ec67042e18c12022433e80bf1bea1a7c141c0eb1bdd02266168c2903f2080c1008d7f194637741a5803f0dfa1bdc044805f80b6017a13acdbb040a00540048433050e0abc685826f9d220ab2136cdbb086619f400a80090d6237d420c8bd51a1601548e5803f051d09ae7488830806b00d467080b30029095641991870ba21c0211cc009130d00d611c8034846b2b0c0048a0c83fb2ccc0048a4e806b08d46f98da3006a0b4c05d40359b2e005405482c505ca09ec6bf8035262e07f4651816f8146352201ac00915862b042a2849102de0c0c12c80350f36225a11cc26d017508d611a827b017508d60f482e10866149498b41e985aa00540ecc00902b107260ec81c903fe082c63e41c99afa32840fe8d9482c31b3c75540f782c203da0d1ccdb0e0d06162b4936e82e740cc0d7416181d6039466f4111807e2e02003c007172503de62980e91959018603080d6817f3a4493e40af815e31f410e8d7c815f08441078ca0815b0fac24e409587d60f4a048d1791945023e1918de880b32264685405580b2021a024c41904a900ce02e82350cd500c61918ddc80530c8c15b8de8802b0254024802908f200c46f78487002900c66bf8031009200542b58029012a1a9c25184111bd6102c20b8df1093e11a405c8ce101220b143178a1d0066194434a87c910a500ce3258df50066119c96f85290a6a02fc3244033852a0fb46d14031809200542b58029012a1a9c25184111bd6105c6f880b919c200c4048826f1b460f546fa83ed1a16158475140299b76180c0478df1009200a401f80950b9a36ec00a8c27185611a48a18deb0b6602bc6708033015a0fac07b844d03d237d40fb822904761a1c2ec85f91b2e377441d883d0f4a1f8c8af86f10792015419484f3251a26ba07bc0ad07d6012401491431bd602540578ce1011e37c42d98dbb002a15ac13a8494815b00542b5849b009200a401f80950b9a04440f482291b2e02bc67091431bd6023c6f88dbb1852309c6158c2d01b63524685845920e604ec0b08155029e347c27786e70066285489a80ad01ee208a088c0150ad6128c04a8029015e338413a8da30126023c6f880150ad619f434e8df521b61eec41081c91c85023e0148049012a461c89582831bd60eec04a8049002a15ac2df40299b76180c6bf8dbb0092025400a856b011e338401483eb083237c42da8364805335fc00a8049012a023c6708dbb0ad639846f5817300521e7433e86a30d3a1efc6f88df501b6084468586311b46352415582cf072a0e5c051c15f0385012604a8ca3014602e46708557012a028c08885cd04fa1a9c8fb86490c42012455b804c8093028c04a86a70222173413e80150ad647dc1d292e50e4a08e418681e91d0a0fac36c80491bd637dc3ac8d1e8223328c0888def030a039c6704185814602e404a4111994635fc05180950172044467040b984fe02ea051cca31b7616a40518095015f) (ReplayFast.packedGroup 6 0x486c1d941a78dbe4eba0ccc1a718b105f603b817d0225063609d806f0bb905f61b6816fa60e09120b4c31108323ff20b2c80f24661aaa02ec37900b9058e004816302690176166805d1e9d058e52184d102a1054e5218009164d054659c800914a904d6541800913f9045683c8f3f05c504462f98c6481ef19e451540e9a30a0afa047c009011d039e06a818c817f13dc0858140817729f400489f6817329e400489f2816b142c84d40b188a24012057c37f1505029e331845c8147434c2124091a5fe25ea047c36d14390226004807786da2882035cf1b06f60e6a032c6370bf9017623e9020802b06cc00a40599fc2219a028c547274100c62af86e920da3c6a017c0e301d2312a016c0e7196d00562858169060a426a000c003002a00b417280311bea0054000802f052a368c651827f04fa33846bf83570a7900c600a82a3005f328c0288014805b0054001806a802b000c6518dbb01be03ac6858def1a9206fc06a849e8007000c016829b00ba000e65180011b7600c40328003041e08746bf8df111ae1a8c017400380ca00c433e8dbb005a328c00a80090002016468582b51bea03940758ce11bde235c05d86a31afe09e46f885b50006368a02cc0b11b7500c66dd8ca30062016407280eb19c237bc251910925c2423a032c0591b76328c01880e519c2025c05b80450de500c60168ca30bce0714685874904660ac41d7402d805a0b6c016867d1b2e328c00a80091b76080c01880bf1be900c6651802d1b76000434e8282805b00b46cb8065053e37a46a483ab00610196016805d9946014668580010172145a016cd97194600540048dbb0406016402e8df524fa03ac3d58def0ec600b46f88687017d00b66dd820300a200b202ec059194636ec866828280b3328c3268dba805b127c25180d507d6103c6f5802d00ee04ec40240559c7202ea024c0491185014e8ef8f388093002449a4035826a05f2019c3bf07820e4a003c00717dd00be07b8c8f19a6039c6da400589c605b2000c02f000200cc00281dd0452328c14881c48067000400281dd1be60004002802f052236ec019827301b63382019ce851bd610f488b8ce0805f001400082a9006a00cc6bf8df3005e36ec00280011bea1a0c0fb8dbb002a002415282cf075e1f041188e831116328a01ac0150012056412e8004806700bc00280010066097421940339afe01546dd402f800a0a4400040059be60004002802f006636ec347868d0d0637bc6f88df500920ad43268ca2806700bc0028df3000212fc33e867f0d0237c46f785e711b21024186402f800a00540048df3000235fc0178dbb050e1a3434181591be237d40328433041e0242017c001005e37cc1178df1000a19fc25f402f805e014c00084bf005e368c6f98d7f006a0002017cdf3000a0054004800102b20a340178ac1097e19fc3408df11bde00cc0f6402f802a00240ac828d000212fc6f98005000219fc3408df11bde00cc2fa4005800200bc0028059044a08a41138ca3075e07141588d0a80b300140fb802f1be6368c00a8009000235fc2dc80591b76000c02e8df480cb08cc0324003859e1f043de8e830f62000a02ec05d0462019615983ae80bb328c0e2825a80b3005416e8f44800b01946d180591b76005400480891be200146dd8c2d1852000410d821d1bba328c047805d02a60592047c111000102260008da3005e01946dd80150bce0b841a286c91bb901966f9802f00b2014c29282d31bba3a146f580651be2087c12a8ca280cb23641004059800235fc02c8dbb050e10cc02ac20f0422015202ccda31afe00bc00084bf1be6000402980358a4a00d2029c2d3086500d66ee821305320a6c65183b11a1601748918ea31a3e45f43da402f800200bc01a8225045608a465181c51a160ad46f98df10b5e36ec0fb8015001237d42ec80a7059d00d60178df3002a00240008159051a0a1c11682df03da2cca017cda3002a00246f98001005e00d46dd81590516014c15a8d0b22d21ec43de82cf01be038c65183e91bdd014e00a8009000200bc01a81590516014c6ee8dbb185a30a46a481c3014605440b18ca30bd6037c3a48d0a80a700540048dbb0002014c561821b043201560488df080a701146dd80010d5a1ac401981e1194500d6017801503d23cf413d82e4805f00540048da31afe0564143828d002a00246f9815900020a6c16a802f1a162b0c6ee916904261ed46a48ca31d061cac0e1402f802a00240ac8df305aa2ccc6a480a303d900a60578d6f191e085c6db4001806a07dc00a8df31b2e0024014802f1b7601540008ce100ca37c4346826f1a16016402981c680cb36ec67081f701b6342c02c823d19ed01666f98dbb19c200540048d7f228a0abc3ce8df50f7e1a0c16740019b76365c6f981f700b237c434680651a16445c6f88d9703ee35fc126824b00760d3400083eb20e5019600a800904dd016604d8dbb1be601643418df5055e342c6dd80df2196328a02ccdbb03ee022468581151946091c67b4055805e36ec00a80091be600d40fb8da30c2e01546709141264a1ec46bf80e50f7a328c167823f033101560178dbb002a00246cb8df3006a07dc02a8df10d1a08141378ca3227e342a02ac02f00aa0a1c6cb8dbb005200540048df3006a07dc11f823d19460ebc0e280651a160adc6fa4055805e)) (q (ReplayFast.packedGroup 6 0x209478387d3016618dc46a84450e4e148425888368297025c17f81cb0a6246040a5921481a71c341c08545013e13cc1a19015104a398c0618f0710463c8c080807700860c6418d88ed0dd21cfc328831d01a629ca18ec09f09e6151480a88230dd24354021848d094a15ac2508a911e8e0c946ed431b813e13cc2a2901510463c8c4128f070686398c06183190fa6029a18cc70d070204041a180430a8a2a2446f86e910d61cfc5368a870ca2034e12e82d3057e03340698027062f04740f28077047e21941434205840a15ac02181bb062e0d1496d4317813e13cc71688231cfa0c5c802908c862f209c7c488251da6208c73e8175021604a4820855b26c108162b5804303760d1494283451dce15ac02181bb25b6091404f84f30a8a40544118f230ad6010c0dd820514e629dc8558ab305d70ddc0f48432840b010c4c741e980ee0d02061c1d3039a030a021c20505d600240f483ef1282010a0f4c2eb0ad607a4171c81b0dda0b8a188c6dd047d07a61758205001225040f442e380ee242a102c73d00860e3403b927683b301cc5df41c78a8a134a021c00900860bac0f48511026215a40e38943020207649a8838d009e04f4067858d099614c490a41d985d607620e3c043069601dc28881310ad208142538121079a1b7c7bb9347062a0b8c0e392990dce1bac11f83bd1d0a14a4295852d1c6a3e1c130826506ee18b432887f90e89081603b82eb008604c42a2800902024d440558177009e030408e935500d201fc01f803b040a0c4480a882f1faa03cc1628351265507a6175856b0012010c28881310ad201dc1a5810103024d441c681770456081c07e811d26aa01fc01f929d094208fc61a81e900a50c56090834b0dbe3ddc746823e8623123458a430783a6073411d430595960a3a181c38701450bee33f8dc685d710c402142e38dde0f82170c24505bb0da48f040438ad6010c16dc1c305af01dc6a442cf869208fa15bc34903be08fa15ac52d1f210ace3198e8680872424021416f820608fa021c38b02de15ac02142ad802a37c2116c4e104590a0e00a8df284ff00546ee427b8066421a13ac353233909ce03b923884df01dc2c7426d80ee1d6a05ac1b3016902ee04f80ba82c31bac0b0426b80ee1b9212dc4e7076d096603b857084ab005444d424b80ee0c6211fc077063908ee03b8316847301dc18a40ab8b5602aa119c07723bd08be03b8c2c818b0b2c06240c380ee030a116c4d7064107b6272858a83d31bbc7f941e38a820eb2089c0151b75010e0f4804303da044c1c38009125208b421982d703c6002c1da41ed83d2044c122838700ee49dc76688231e460024116843305ae0ed400581e3004a0f0400980fd045607b45c141e38a060d1403b83870302081c93b822f09da3e1c829874f03c508be1cc88470e0908b65578ecc808704f4298838721be0bac5d8924104ba01dc93b818105a615a41a28113008608ac82982bf057213b409b91830bd23a7c73684a3088d08ae06a80fd0fe1010e03b81e5063a010c14242078e463b620f4c16f03d222744f4889f070e151403b89e70e1a1ba410382d304ba437c17584870ae6208c4128f230fa61cfc32882bf01aa1fc44e981e50979081e4dc81e982de0e1c03b834507620ebc16989bd03d209120f6c65123cd07a65cc88231e4601dc93b80090e1a2244005886b0dd226cc83180d50ca2414c5c181370a5210bc077416f80ee0e0c0c0871906e60d82089c6c10dbe081c04f407786de01da047cfeb165901de03b8bcc81132314004893680ef023c08980091d82022403b408d93fe002454240898112150c046816f06da0d9c0ac800913de0df442b8f13073a1b0479090fb066e286427c8433024228545c2929881130224089816f020206041b6800902ee0e3407e81e906f643542798a1883d30d2c09886df02423ddc9aa81ed008232120b7c36d022600240b781e883f707ec8bb878a811b0234047c367011d08a653f800913f108667a48a70811f023c10c4227967a002452c408d811a2f32112c239138902360898089011a1c34786887f1eba14540048225130d02267608089022508961c48e2d1491044e1b3811284373d245154219802a0db450d420f86921b7485642098a7e0822102c4f3162d080637683070da20cb20f6c1d3039a0c6a0f4c36d12f507860f8824c83bb048c2808390838f140419940159d8200520d4cbc50fed06364088521199d05f60c685dd00e625fa0b4c1b51735058e384880f0e0100561b38014814f02cc31b8480802b0054047c0090225017632585b11ab9014627a8050802b0054392837115e5005603b8015014e05f40b1805d011e28ac3ff89f0811f03c4047405d80ba25f4078898682c728b452a8989059a017498489fc80bb03546644015814e05f400a8a2f1316295c5228eb100ba27fa00ac0a702fa058c00a8169145603dc51289f100ca4c54433416982fa029c0b18a75035100560be80a702c606a4989849d262600540b484ac83532604442898682c728b452a89891486058c0d48cc906ee030446040a782fa071c4be8a2f014e125c0ee8e8114460d7424183c51c061c244078ffc814f28b451280a70932288c75889f1133e201c43e8aac814f28b43869025014e15d20eec4970a6614243f0860902be3c220e3c17d06da03e44bd41c5858e) (ReplayFast.packedGroup 6 0x45403b813700060914005809080071ae404f91390005002e05380f900ba04dc03b891b023e0ef40048159086226dc00585030dbe032c2198e85040a0cec03780ff009634fc64d912300b6013a065c0a700ba03e400481590862002c36f904b07ba2c2204fc3bd18ee0c3a005c0f9014e027c02e8009136e002c02e811f078604ac07c80a7022a2c34004815902961d4419d80cb086504de02e8009068a0562053c05d0012056405392d1048a140c0e3411f80ba00240ac8ee701f201740048159023e029c5868165001606c409b4165823e01740048159014e03e4586814b068a161a0a5c0f900ba00240ac813794e23d2412281f30295047e07c85032276047c09b8b0d0dbe1304091824501f2017410c80f91236247c02e80090606056209bc11f22760914281805d00120564021834504961b7c0ee898f098229dc27d81030dd2280443482ea823f03e402e800902b20d1412581bb00ba010c07c86df001205641a2891f0a063d7c29584c10236048c18380770706047c87740f980ba00240ac80f9026e3a041a293d30dbe4ec209bc71d01f1045602e80091dce056207cc05d0012059400a8d4881970e1c0f4409194e23d24586405d80ba286c04889ef019628847f080ef9046144a065d2bb0229024608a80f9022a035445788ad02d205641c38fd70dd202444118f2320a6435c275813700164b4412290630ca2119c065852901dd05a608a80d500ba0e54441409180ba144c50d405d812205645798725022a01740db816512f6154c740922b092e285432585b100e232c4988808a80bb04542848af30e4a160c02e4165a57a0562048c11502ca27bc04880f98e9a2882048caf30e1a03e40484165822a05a4510837d036a19bc24b93751d02285404f8483078a059470141b582d228841ca8a1d059a287457987250c9616c46e98dff05ca0a641508293053e07dc6cf8e1b1b524f1c689416995e61c9408a85810c9616c4141411585c628840da89ef02d205641338a170a1203e4376811485c706d44f78a17018e099c32c8af2822b25ec0dc8115277d06d61338af302d205640da81b312f64c0c9838a20836b285c13393bf07b605a40ac874b1dda288404f84a509ea2bcc07c803112f505a613382e3036a4efc1f5816926bd0b8e4f78a17018e099c5798ee70cb22882133ca1714360b8c0ac826713de11548748651070a0caa133c2e302b20e1c13393591441099e50b8a1b08f60b8c1a78a1d02b21ba432b82670362144c00588231e46418c968824484cf195c21890d712f60304133434f943605642188cb312f6288427d82e9104a209c7838f89254610cc1a790af194a1b041b58eb904890b8e50b8a1b115e22b41ca836513de0b8c5108513104620bc79187df06f63c6c7c98fc1048a0e3450e8433111e070c6a642e3942e286c1b289ef072a0b8a1b3c07726710d961bc90e884cf11ec27d92b71f85047e133811e813f027c0ac800914310cce162833306810d5649c800911910d4647d800911510d3652e800913d90d0e8898dd51c321a4470942fb85f6370c6e586811b990bee17d868b0d0a374217dc2fb1b890d0664486890d1e3852199c6870d22383a196c70d08d50ca614b829501410c6618c8f54864f1bbc5d243259b92037c6884323890e12242418b46864301c44ad4145825605120cccd090332037c0728cbc863f1804957423b877e0ef420d40ff847e03fc11d431d863a13ac1f38842863b3954233853702e5034e1a280d2863736146f28213195d0c6609487931f1202fa18bc5ed21950c5631e8e391f0e4b0a17ec12908e240849148777098a051a170c01f002202dc22442b98572282a16ec309098507e60fc82dd25ce15ba0fcc2dd190207e464542dd99324b9c6ba42d394ae18dc52c42b9942225e495389ec8497048428286df062a081494c84ed2601077615c80a706860e040ee4205847e081412541dd8202048403b86df268e3ddc18a81dd0a560ef432e82fe85730d142b5804303760e0496d81e90ad6010c0dd8ee7057215142438573104639f480289bc857301dc219833b1a7d0ad627d812925564372159c5ff0e09081617e937882df187c33d40a78ad6010c053816f03e705243a941cba5224d2c399416f814e052e1c0836b0db21ae489382b50565029e1028381014e0d0c17040a7814e08141a18f00814f3b9c05340d387020b72053c0a702ea08141a1809f09e6010c2a29015104a398c061814b0702034c4b88b11025a097497982d3207a0bb40608ee305720afc2f486731e7216b40f3816f106d034e053809f02ea12442798545202a20943e980b30c6e3adc069414b8a8a027c27990fb014d034e2798545202a209478380b30c6e23542e18836814f08141a18077013e13cc0218545202a209441487d31cc63c1c42780c30702034c55388f5092229dc12e92f305a60bb4053814b0396194433b86730b5a079c13a828714d218bc165869483970f7c0218a7704ba12442a282bf238a07cc05986371d6d052e0218a9501663472053c043154e029c54640d3840a1c3404f84f30a8a40544128f071cc6208c791804301a6072c374873f0ca223b428883810686030c080807714e608bc96d825d05a647b415f831700c6052c0f941cb8e1a072c04f41f384ba04048f68063062e009c7f381f2839712442798545202a)))) (q (q (q (ReplayFast.packedGroup 6 0x954001424b9ca2000a08fc11f0005091631e8002847709f400141e583ca000a11bc279000508ae132800283bf077c00142258c76000a10dc2df0005086616a8002842b0a3c00141e78c8a000a0b4c6410005051e0f38002828b0a1400140fb84c6000a005c0d303fa002c7bf8150817f064409d8a1e8017034c07d81fd0406002c05f800913f64c1c7588224817f07f4069820315020d5400a80bf138a031e0d984ad265a332408e822a817f28ac08584f70256031c3bb880b1f3a05140a180bf11e20dd458d8235066a01a484940c7945602cc085818100063c8c855837720d6081c1769115025613dc0858145028602fc11a833500d2077c16881688017153406980fb03fa080c10d82030012232c463837d0e1a00540058aab1fc2117411285210faa1fdc0638fc11482000c506825d08a6077c1688a3709063fea009c55309fe005476286d722761b4c0a38f810e66012c38b8e5d002612ea0a3c01518ee1b8470440fb94920024596400b82521c3427b83391fc2110407d800b0eee051a101cb3b0012295a0fec0d303f9051e101814684130dec868417f82fe009a102c1c10e09004e009831483e7004c8f541ed80260c72068c01301a1072e00981ca8147004c051405580260152029c01300a507a60099008830b004c0c24173802605ca0eec0130ff5071e00982608383004c7c341bb802607b2027c013009d06de0098e34836b004c49241b180260bfa0d6c013216d068e009905a82f7004c330416980260bc20b2c013108d056600986668297004c806413f80263ce209bc0131cd504960098842823f004c71c4115802616b2013c013004d044618d8111042a085c64f41119fbe35e2086c3eb0c21041e288870481ff36846d386891b5503f667c8ceb0962330a05ecdad1a3612c46d240ab802617ec71a40a7891211c42438b5481431a9c02d408985a2000a042c05d0022007c042404981a60122042c2e101790176224800280670a1c001402580261ccc97e85550a12178a010c5552455006e98280028027017400980d30111004e0198013003600840508085004a034c07e83bd092e3a04053892d234a0c82053c0091176120c844405d804202ac01080a101a601742b58033038212ca02ec0a701a615ac0198013003600840508085004a017405581c12422237a053c0d3021a0084050894b004a15ac019801300360214053921081f33ba400140a781560702050c0fd077a194a02ec4fb06fa40446ef887f0e8619443c080a108d2030426682e8804b034c01980248043034c0198021004b224c00488868043034c05380f90206233408880250036004c01091c909ee22dc001803301fe017404481c3020e209c7c48115114e04a41fc82b71155045600985ab0a2a06b4469405d81fe034c05380f9020623340888077004a006c0098021239222dc02e8033023e06e408a85550fe61cd4469870b01f5045646685a50b2e0454468411f919a0ef42d285971e1623443238637270a356a07fc0d3014e03e446685a50b2e1b6446880ff022b191c31b828281ff034c05380f90db2034c01981c3119a23442d2859701fd044606983bd095e140c48984c112a2041c36088250c6e488207cc103077a00240858fdb1265029e069803301fa0ef400980250b3e165c00d80a7010603e445b88cd11560cf4037813f1f12209c08389132446049445d86110221041e044894d09f6443207cc01b002600cc053808301a6002447e806f01f1029e069803301fa004c00d80a700d20214286860f047611a42498089129a23da053c0d3014e002484f80f981f202244a68043056a237207cc0d3006603f41de8013004a244c9118125125a469463140a781a600cc07e83bd00260094010801b116e029c0e189132446472445d807106724172053c03301fa0ef400980250042006c0538913244604948e48d171175029e06988b7119a02244a684fb27262452019c0d3014e00cc57583bd01f222dc49f8f771266041c044804311ba3c84160410d8b56165c1004107927e03f41de85a50b2e14cc49d86470166122431b8ced19d2124c98f40f9814e00cc07e85a50b2e002446880f90a66233407fc6471c4503e601280090036004c01083bd1eee47242d58597011238b407c8823114e3f8410088d2814f00cc78583bd2276022407f81070012237449980a7202603f2083c0331e1603fc044872501fa22dc453895106f2430c46986ed1f76082446640ff82ee03f2019c0fd02ee00ca07cc0130042006c01280430ace234c1bd83bd21aa13cc7bb91c8806700cc069c0d3000500ce01981be814f430c4a1403395d6005407e85a50b2e00cc24b8493014e191c32480ff04ba2bac14281df0b3e165c07c40ff8b2e03f45758033092e169432386490926167c16880f98c223ffa065c5111d4e4522053c0fd15d600cc2498497002a14442cf80a70652016c18680cb03460d2c7fe84ed062605b2065c013003608dc04340a795d60054048809f84ba000a019c01501fa16942cb80330f02411c33782af0546191c048c28b0005017645b82cd1199016e146800280af080436e85c7047d00c619e84f30a7e405441787df10463dec1bd812b06620e84101873a80171c3427b84a5067211040188e451556117402b85df020e04340bd921722c1000e02e80f9014e00240ac811f1236) (ReplayFast.packedGroup 6 0x2af418f8a5d036604c4073431f81a600840ba8009031a2af41ef84890166097c078873d0a160d44080831f1fc2156432887f71d6e39c416a862f25da079404f805a831b034c01080f10e7a00240c6425f81a603c439e80210012124c55e818d8cae097c0698021001203c44428ff51589032e0d9817c801f034c01080091576123c4d080b306ea06cc52e80d3004200240598abb134203c439e818b06962afc0b183c5031a33ac6f0810311f2003c19f80cb19521f4418f91810f4a45ac6cc437581a6002455d8f0b158a18dc0c5834b157e4ed41e2890f050e353c66286c10206235c11f425f863e29720becf4914b903c6069802100123b04563402181a603c450183511d8228440be82350026282412f8a050042281c268801b13d9097e1f583c506ea0dc20bec0d301e20d448038105140a0dd450483c506e103c6069825f141e3b04508870d14063c6c096887d10fe201c76a80f1002a2814431845d02fa281a078cec101e1097e0698ec11422283c5018f1b10f621f47c4880701e2034c4f68a11140615ac00a8a05072e25e412f8cc90a6603043818a06872f04ac87940f181a6283c5088a0301e208d2195c0d30655018e03181a1242908c689f823105790e5604f8090872701cc18a439186e20c541f9830c81bb0e3404f80dd02790b6e06982da84e3034c13842cf83be0b3a02bc6ed00ad0e2e1a59148870f165497b4385941e28444f68f2114150c7638087070dde04fa050c0a1061d029e05389d106190bc6045831481430bc433f831c80ef01dc050427180ee09c21c1c07723710b0603b82c0870301dc7d742b580ee0ad210ac0770429083603b820c810b01dc042402580ee009202ec07700b90a1603b8284840f01dc103402980ee00a20e3c077038d0df603b87ea812301dc048426780ee099a0d8c07703610dd603b920e86e701dc877414580ee05121b8c0771bd50dbe03b873286db01dc39b436b80ee36e21b4c0771afd016e03b805a806701dc019436580ee2f021b0c07706c10d8e03b8db486b701dc66f435580ee34e21a7c07718d90d1603b8dda868301dc1b1433380ee0d6a198c0771bed0cb603b8ddc86572c640218a22865300240218b22864701dc0c0838d06c1072603b81c8864301dc6a2431f940605c4563431d80ee37d218dc0771b450c5603b8ca2862701dc6dd430f80ee37ca186c0771bdd0bc603b8df0820f0d2c083400180ee00020dec1bd05e1086e10d8250860b427489a43038606386470b86831b9d0c0e96e8dd30cfe1a346ea42ff945e0dfc4f842fb8a5a1cc2178cc9d191a31ea176c97d0086270a175c5c5107d0ba617a90b485cb2cd42eb8a2d166a010c9b4813485b311c416c42e39582002450542e18a220b8215bc0b3056d0b861a9831e831b02cc2a7884115f20f140c642df83e647c401342d98a9e02cc22783a902061fdc23942d583e60f92168c66f01aa1192057c0af1679082e1058d2485830e34877421f98ce087c69341d783ae2b0215bc63723650ad6315861f00650ace46780091279001e03b8006854349641ae428f807a009a146c21f0771029e23480a71ce20c8a145c05f010502860508144851311b46aa40dd81ba04da143caf920721202140c6e9096909ee7e583a0840b0c1c10241d9891e076206ec5a101b9093e0e986bb022907ee0fb81fa838f49dc0e3405380ee014a10ad233009a42c410a41a988e20f1412780e501be06a472b40158e5212648038009002a269c52184711bdd087609684f50439093e0ae80db00a105f6060817c843b087428e851b0ab108762af86e909aa3c92001c60b041e412c1a486d1049e000c0d1420d8a561f0a0bec4970cde07f2068c0d1001205f206ec59d0b260b6423a40d18a7619c2017c4131a7633fc06f8c70805b00b465680dd005e3172016c0d10059080e2418aba83fb119423184d92189075e0218a02800b135c002402f8d9a00ba075c6831c25038e1068c9681c328bc5168a29065a289206ec0e301ba313a068c0e101a100b665d80eb005906f621a81bd042e35b20dfc0d3037d06f610e8434836f05a40de81b68397121c24481fc837700244c5411b8dd212da015c02b03ad03463668cbb01b2335a055c699224a0ba2047c2fb06661a341a0400b81a602ac515820306aa0344540811b011e07f4009800a811f05d4953837f1e6a023c4e2411b815628ac0688a810406046c875887e8237080c0558b390e1a034478f8a8081a302ac515820306aa010c0fe800b27a6062c00986df1c12040c025811b138a2ce409580d116363e743bb8f2321560ddc130804f05ea13b414040d194560d540098b3903021b7c70483c327a6046c02581030aa6142480d80b3039621e43e9905f26ae11a459283df01a2119413d81bb1ced072e0c0807721560ddc130813d040e0bd409b81c1056502ae0048203015614544c3837b06aa072c52a90d5071213cc52441cb801214544c3834b00ee1b640e540ab8012080c0fe800b015629543868f1503fa002c2a9800906724d1c4c340ab86aa004a001c0ab00050a1618280028397072c001413d827a000a0e3c1c7000509ce139800285070a24001426f84de000a0c4c189000509f6581800284f31dbc00141b7836e000a133cffb0005068e0d1800284cb47b40014263a482000a130d0df00050976409800284ab)) (q (ReplayFast.packedGroup 6 0x15dc116809c80570ad400281450b3623e4019913f057a07d4118917903d601a41bb80a7044a18842ca862f00560b9c1c7800b0a1201548cb806126ca1b8c04b800900720e741b98319069900e606b86571a6a355c6a88d011a5216d401c879e81af002404693bb05e1025e04b80d7011a262c13b833905f9035e30c8197059a093204bc39d22960ca2030c70106024e32002c0050b3601840fd800f04920ac488340618692491c007402b814e1424106857e800b051447c859b037200140e380e306a607d2002c1450066188405381b90a1601548cb88f90b36158c15a838f000a4e9c70f82bd03ea07dc015809d17462e4406f8bf2805700cc112800b014e0ad4309857701fe095c3da8e83091232b40158d8280ab158c2a98252800b0514019859b044a06e447c80a70ac6188415a8005012e0af40fa91c11c5e42cc04e8275238a15dc0de40058b4e05142d180330b36015411281b911f2029c2b182b50b2a035c00280610aee3a541ac823880c3029c0dc850b00660ad40a2822511f2035c0b690b30c46107422f8061037b2cfc1928cac81af470415e80d724460d4c1c340a78066089431182b5014e05140198225227e0002071c251001e06f4146843501c631fa1d7c00912ed0eb69948002875736f41fa8dc28733012c762436b8842000a1b1c33b001228fa04dc09b00650b7618582dc81b3324466a80d91a0908d614185c9075103ae075868f0d020daa075c0eb06c500d6098803482ff0e6411a4035806a05fa1d4c283240605121d3c3df00050e962838002873f4bac001439d867e00244fa43959d82002a194ca4500120d420dac54d03690c5e28383df25da0c5a01fc09f007d033615c851905ed00fe066803f043200ca066c0cd007e08641ca40cd892e1dc42948045207e033405b40d381a60ca2172c0d305c902be06980ae85ff034c17f42ed81a60bb2159c0d30565089e069822681c3034c070422981a608a2046c0d301190546069815081ef034c07b415381a6054a09ac0d302690e6e06989588733034c2e9439781a624ba1c8c0d311650e1606988da8707034c49a41b981a606e21bac0d314490dce0698b2086a3034c594434d81a6270219fc0d314f50cee0698b228657034c598431f81a62caa18ec0d3164d0c1e0698b2e85ef034c4e342f181a62722171c0d314510b06069897c8573034c516427781a628ba12fc0d31169096606988b0849b034c4f8423581a62a0210dc0d314f9082e0698a8483fb034c4c841d781a62cda01fc77103ae00fc34d849726ea000c7409233072100fe0eb860b092e075c34d81fd227e14a422f83e726ea1a94043803f0385080e0e781cd038d075e10c90c6838f063c126800e8387027c0a241b58e1a382c83141af9a5e085c105418d883e000a0c3c34906390206040800282fb0ea474d417b95d2000a0a4c0b307520f143fb922681e302440a285cd0c8d0346044800e817f18dc18740318c5e016a001c031000600247608a3a804b1b641838024817312141eb4031817e034c0018009006228dc1bd82cd073e1f547f0801b017100c60018643006102fe001800914721534967930b058e18bc12e800e800702fc7bf814901a602fc0788a791d62034c0788a79071a034c05f8a23016626fc10c82610a12000c00780d101160cec64f8c5905ee0bcc0fc88f91ede07d20a4c0d3163a02fc7608b1f0a122c6c0788a7912560e340c08261027a081c13186bd0a6a15ec3748469093a18dc06a8b83035e194433b84ed0b7a071c09f8e05128a17c489b81470ba903c60698b1d01a63b0458f8f49144502fe07880d3065602e4511892b017e19b458f8f49036a2c7205fc0d302922c7c4df832b017202fc27d90a8829338f40698b1d14460cac05c8ec11e922c7a078c0d301e239f41958a23017240147608b1e81e3034c4118b1b017e2e6451140e78c160d240ef821a8197077c1334031801202fc45c81051466052436c9327070609644bf800f0c720704018817b147502fe0698b19001228d2031c0d3038500862f9848f2525003e0318009013e02fc4bc8021141e032c1b980d300c600247608a111e3621fc7ae800f05c638b49a38a088197018c0048021017e25e4760800f071a0e141c48a088043034c03180091d82284400782e306a2006c1a68fe107ae208c7168021141102fe03180091d82003c09d80bf00360ae205fc0d3001e0b8c27d806300123b045088f79141d018e76080d3158e280c00781d714ba05d4171835123323d241eb8f35158a2afc010c105090a08d2007c0d301ce003c09d80210012018c55e8497134e14ec04580cb1959018e06980210012003c09d80630a760bc2031c0d300420024073849900c63a0455f406381a6039c24c85070042002423880f1017e2b14059870d001e158c9cb8a5d02fa133c328809f027a08641c682c1057e14c413280630af905f60858783030d039e06980bf0042002456283dd046902fe0698021001202fc00d8a5c8197034c10140bf81a602fc007c0d3004200244d0850b001e2b0c0658ac50aaa15ec13b84970aa22972065c0d300420024078817d01a6008400489a10366032c55d80b31dda2afc25483c5095a33249d38cea8197034c0108009001e2b0c8038ac50932268407880cb2049003e06980210012268400780d30042002412f850b031a) (ReplayFast.packedGroup 6 0x2d42a5824503ce047c0768205032e17942f084270852048c07440a78012075c053807b06961b640c480f9072a14440048383016a152c0ba85591fc205c428f87f70ca2195c08081db067607cc16a846901da034c23383d9043a0e9a076c62f048a079c08f843f040a0f140cb40d38a5214d439c40cf85ae010c0df407b80f6002406740b580f6002405a80cf85da09c205ac009016a0e2418f40b99e92005205ac0430012046410d80b50656033c00a80f901720e52067c119001202d419580431e92086a05ac1190012010c10d838f0dda392495c865108aa0dca053c01b0451022e08580e280f704ec16d4057807a0cfc02b801b0639015e02b83dd0729015e07c831d006a050c02b833b01a6029c19f4057806a050c1cb81530a3201c41b986df209631bc18a403d9d820d4401a819103723c2c01e4035806a0cfc03d833b037e03b41b984f31c5a208c73e8b0f067e0d2c2888f33024e284c02b808a80f700d419f834b1d8200941a8803d9e920c7201ac34b072e034c0d980b5019e12b401e803500f604841b981030955033e1a585090366033c06480b5095a05ac147415384321424084819d0d6a1acc30f8669027e1bfc3b981530381055e0ab80628017074c0e6800a8567011c0d842af86061ab41ca429f84321ad20a9c5cb0411017e0a9805f000505ae08b812f02d5023e047828d8d5e0e52144c109073d0a1633e803685031dfc3fa83fe813b027405b4275815e3d5a139c04d06221ea2135c089022509a61ec8ebf074d095e10c839484ab0e9c1044253874e11920e2c3390389090600191cd03f508c61d38460845b06fc16b40578466015a01cc5a7007105262a78148835f01a40d742278a820a220d4c5470351041617484da80270414009408787d6021a112c3eb094108561f583ce841b0fac1e840038846000a104c41b000507ee20e800283eb103c00141ed8822000a0dec40b000506ee2038002834b101400141a38806000a0cfc60d00050676304800283370f2c00141978bfe000a0c1c6050005058e20c800282b71034001407b80f6000a03fc07f00050566280800282a70f8c00141518a1a000a0a3c3af03f9050e1a68009130104d60dd82f0824b027c1a04123a38a0b7a08dc6c104e6003a085c60f0005042624c800281d30d8c06984f923520e72072c70b0e1a095400a40df852e07b206cc0d901d2037c0728cb881d3315406d8c5e8033010400c86290b9e3b143d44019803244ac1b7824503ce329c78e850502b6042200cc0410702006438c826a8033010412281e7194e39842538501045e042c00c834901d1006600c808504823b6a085cca71cc244ac28081e7048a042636b820481d3070414540cd854e0662058c41f000602c406683ab192903361f883f7192502c620f80b1000502be0cd80ae8163370c64b83f31b7d02be0ce819f0249022e19f837f06a1015624382e2802b005400482e51d8202bc0a8808b00aa14240578493016203342f6801502a202cc244835b062e4df405b40cd8ce60f7c15782a325da03c2058c05509260f7c00a80af02a214247268e4f15d214a429a853725da46f40dc8453001e0b2c8708295053e0d82045c0b102a5015600a80e9026a02bc0a88003091e3b04113854f016601540c5817500120e6c7f085590fee484a02ac015001202cc074800305ee06e4038809f00aa3134137808a80ab00540048003019a0c1c074813502ea142476082270ada0152074c0150012000c074815301aa3ac41c680cd20a60c1c2768e0481d302bc0a88ec1016102be00a8009007e054c2a780af000608640748307073608540d48dc0815f0054004803f02a63b0424c87e11d020cd41838109026a0d2c00482f7015e400a084c00909323a041838cd903660bdc0598471021633c40848d2081d314242a993d30dbe3c64091854907f649c414240b1802a089c058813508fa195c33e844b1d6206041c68207013e04f4385886b10fa201c3b5884f02360b1407480c108dd046e00a800905ee1a54317825d001e01bc88c40ff9c96000a077c4930005005616b80ef037e03bc09a812d02363b0411382b906f6005401f80032476054a077c0ff036629447608227057203bc7918f0d02531c2c09e411b9d82089c15c837b01fe054408d800f122e1f547918fe1050204d40bb8152823703fc08d81b3026a04b476082270abe1ba4792815105720dec0cb815308a6000c166818b149613d425284d507b20d4c15982e1041e06b40c18163085a19cc6fc93231b81046e52880ff05c23b0411382b30712083c0d68a4b026e09a4279853f064643ec09a40ff931204ac15c833901fe04d41c6809f027a09841b3870b05ce089c10487cd034903fe15c8989067203fc1c7811b044d03fe4c482b9067209841738ec1117a089a002c22b000900ae30582192766027c12e81df005608948b681ac814f13ec2a1839706ea3fb41bb80a7066a056487d8350814f0dd427d924d1fda0ddc4138f890252050c3cb810306e6140c36f82631ec9025e1fc8fd32235018628780028073168c11281a28057051c0b48032800b00cc31083230009002e1a48238800b051447c859b056a001415d82bf03ea44240fb861306e20c6c1b490f718a1001615a8005028a166c47c8033227e0af40fa91792196029c2b182250c4200ac1c7800b0686))) (q (q (ReplayFast.packedGroup 6 0x4b7c10240df820a0c0408340cd86ca13ba061cd2f035e1b2a01bc29100b50036066800d05ae06fc0618047006e1c4410c80d50331030e00680c3006d033616b800d00c60134020815502be253c03b823f0b9e4e1c02d82950082013400682d700c605540af823f0b9e253c9c3805b00ee08cc0df80cd044a0a4c06f40cd8082030e4a7821900ef0134074400d809a0034074804d001a172c04a80470385003600680770b9602541cc821480ef003403b836f0b9e025203bc0410112030a006c04d001a0e5407580e902d21a8c04a8047008201dc06681c681d7003412b40e9850600cc023910281cf086400285090c16061a039c349001d003600a867d00e602fc02685cb012a011c0064073801e17cc039831522560ab2070c3430729035e61b8bf50d123122026c04d07120b6c026855305ba069a069c471010d033e38281a509dd032e1fe84c50801031e0078063059601560848394800f001c02a40c5800e0bfa05dc00701c102e600382a0816b001c16940b3800e03da053c0070ae9022e0038390810f001c1ba4083800e291a03fc007130901ee00382e280af001c5264051800e0d72027c007058101160038276807f001c12f403d800e096201cc007049900d60418394804f06fc190402580c60c8200bc0f90729003604483a88013011405b4007801a00240138007010a054a004c009072a001c00782cb001a044a004c027001200340ef80170102022a00bc01703720b5a004c0270072005c0038009069606e40fe8087069a11c41908109025a064c1ca400d807e00341628017000e00247608025006a005401e820b04323e341ca403f858a0142006c057009e013401383a7000e03bc1d2800d00f6011c03f8007007e0a8c14a845f00b6411c903400d809a329c053913f0019029e1d3800701de1184129842f052e432c02d4057858a005c00480a70432015c19f839500a2005c05980151f1a3b0404640b3804a001a02bc219072a12241628051000e009c1d280ef074e07ec02b8208814f0b140288007004e0e9401e803f01de0e9c1ca81fb0412122402bc06922323f5442a8007007e17c41ca8489058a1a6431b80b4807b0b140be8007001200f2028c0270072005c0038009037207f40be80870285013e0138039002e001c004804f037207f432782d901de050a027c18b000d009e003802709fe154c00b804f024206e42bf404f809e009e00b80070012015c10d84f5004e00fc19f847701660f14486805109561b040398103059e003a013c0170072002402b81fd04360e141ca80a7001e077c0448005004e181c30081ac804f0e141a38053023a045c081808903be094403c802701f609bc01980a90c5e0a1a029c08903be001416786d100a605948b640a78012005c02b803903fa001c05380b5802a00961a58024814f0e54004801700ae086c27a8725014e214c3fa83c503b1029e00b8009072a0b2c2f9848f02fe1a6202bd3a3000e3b040ba803900120bc4195834b0292210401280350206005401f8395056e031408d4039802e001c004813b0372015c28c803901763b0478580b9065500e600b813b0372001c02b851900e2029c05a83950a9e4f4c0818038816b001c004803f1dda0dca053c017000e00247338eed0435015e059854f002e04ec0dc80070012021c02b8ec11e1611c42148015064204241ca80d702f21c3427887f6810f00fc077839509120c82041c0eb061d01fe862846080f70e941d3824080bf00fc1ca404fa7a6001a00bc01700360f7400a40438036005201cc0710256123c7ce87790efa3b4c3e9876b065e0d7c88c8521001e0b1404f80ca80430e341304017800e0e5400b8219010a031a00bc395002e039c007802107260672010c219000e080c1c98152802f001c1ca8509002e0d246378289021206742a980210ee60824653829e8043001c63781090512149c0ce85090ac61bd402f80830022054a00bc395000e14242fd80170dd6008430590af041e1b7c13680390229008600b84e90a1231bc0d38109033a1c0410480410c5209ca00bc5090c6a1c1c637819c801b0a5402d4007845a003403d834b0466001c098935500fe043c053400d800e008400a807b0012033c1c1834b023a045c05382291e92075c10086dd03063a92003c0cf000e02d410c839501120314007400780f60b5c069800d0086001c0f28086800f05540a7800f069608bc288823f0472001436e824f0eaa021c0aa803b000d003616b807b0266005c00680090706013c0df40d38086030e1c9800e80870b5c03d80c3008601e40f78278818701ec288858d026206fa021c2d70086007403d8009070606fc053c131009d010e03d80090706040401340219c7a01ec1a586d9031202d405384f31c5a2094731854b018603e41ca882720161f4c4118f23008612140698127026604bc38c8021036205d41bb891081a702d405384f31c5a2094731854b00f60d2c06180f9072a1b6428887d3045e076c069862f048a079c08f8205032e17c477090350902189c24540d3814e010c05a84f31c5a208c79188250fa6209c8058e630a9601ec1a580c301f20e54242802102ea1b6473e82fb21ea092a010c1db00f604041a586d9031203e41ca800904161ba4074825d05f6034c007824b06ee1d143288657067e07cc23383d900420e9a074c07b0a22) (ReplayFast.packedGroup 6 0x1a07dc179000d0346068800681f30a1400340ad815a001a064c0c9000d030e0618006817302e400340b5816a001a059c0b3000d02ae05580068143028400340f783b2001a04ac095000d023e047800681e313c400340ed956a001a032c065000d0006000800681d711bc003407580ea001a074c481000d039e2de800680db01b4003405d80ba001a072cf8d000d011e02380068083010400340d9996a001a01ac035000d00b6016800681af40b400340238046001a069d15b000d03363c2800681771a1c00340af8596001a051c2cd000d026616480068123195400340778c6e001a030c85d000d0156248800680671a4c003402b8d2a001a013c5f3000d008634c8006802f1224003400982060b3a003cec10056011400380270066021c01080d700aa002401c92311e3d00260108563002e19440158257000e009c045838d00c215e409e809f013214c43908009057e06840514061800e009c0108055005600cc0438eb1009e01c486b80c102ba3bb402840219d8200ac0228033010e001c074803900be01ec2a080170ca2095c214801b071a005428988250fa63c1c0108099013e09941338009057e1ecc31787270d820bcc380405f8e1a010a00bc0171d8200ac02286e90066021c2148007004e005405d870d20fa0152019c05f0066018c01580071d824f14070403380be05dc01580071d820382003c02b000e017c0694027805601dc019808700be0e9c0578026806701dc015808b00660334013403380663ac40158ec101220364328806081b3112c00d80ba812300ac042c51300f50186015807b0a8210a4019807700c2095c41287d326a20e3404f82650182099c3d980e480ef00ac042802700ee021c015808500f6009c01980e701824d42042c2570056017c0438e811b9206a402840338056013c012808500e232b40198c6e810b00ac012808b019900ce12b808503be0362015c02b001e0b1c12b8312801300cc004809080570d2401540e983220382073c3050e05039641287d3104620040f1923d0ca20f6414682090c5e0f0c11340e1808a00e41eb807a80cf019c8bb836a81bf0e9410440dd8cfa05ba01bc67d006d0366073839481af03941ca40d18cfa0432056c67d015903360a98394819319f424f40c38cfa08d2015c02b072902e633e83a8816b19f407840b38cfa072a057c2d10729028e0db8394814319f405c40958cfa02d2047c67d0165000633e800080ef0f1c1ca406d8cfa3a5202ec67d2661011e33e9200808319f490340358cfa47d2016c67d1cd9008e33e91a0803b021c43580448033006410c8395091200341864019801a00bc00e800d004600640fb804d000a1ea404a84a7032e067401681cf03820e5412d80d705d500b68958019009a07e200ec019001a013402080a103f100660068023005a0be400e800f0032013400280350692092201ad139048e18040b081148033007401682bb001a023c11b804d038e003401186b300320ea2017c6b301c100b6016801d001e00bc01a8047009a1fbc0e3402f801a008c0268005008201b4253802f012a01740a28159037603ec0e0818480db010400680230f5100d6006804d050601dc0a2402d803a003c026806d038e003401180a3055601dc0168047012a067c01a40a3828a442415e4077846e0aac016406d801a008c0268041005e05141558095010206e4681402f808244fc88182bc803b0034011804d000a073c03680a100ee0a940618145094e02540ac802f22fe06ec0078081037202dc00e81c102720332017c04d001a028403b806d05620a94006804d01863a040df802e8143011c0208145054e00b203bc077013e441415f4077809a070a036c06d001e0e34026809900ee011c02080a080ef07bc02680768143051415380d880ef073c05180af00ed026606480fb057d01de0e78173054e02dc0a2406d80da07c4007406d86ee073c0068023009a001408a800f03de027c199813705de0acc0a240238b961714047400d80da00340118109072a07d40f6804d00ee028404c829d039102661ca830300660aa40c7407780da034403b406d8b960034011810903ea07b40ad804d00da02240f090fd000a07a404c40a5810e3e34022409d9e16006c0dc40998b96158c1d48047232e02dc04c8553014901fe1be800e80db003c00681f503da01341be4037806e0ea2014c1bf1a5609f469b8d5f1a620d5c63a4023813e00340fa81ed009a01b403f849f0aca19dc011808921fa00cc0a280c30b9600a402384a719060272011c023001d01fe10c807e818700cc8cb814480ff1a74019406d80fe0134011800d034607b401981450b96011c036931d001e02dc72a849f220e03740df406d809a01b204ec14b013901fe01180d080db44240a240298b9601b2011c04d001a07d40f681c9001a00a410c829b053a0a64011807f26a2018a03fc1a3035614dc233849e804700a4026800d03da07d410c8395018606fc06f807f01d231cc109802280ff06fc10f8c67004701bc0a3807f0046013a074c217069d037e1a581668053013400681ed03ea00a2061c00d03ea07b402680c302ae0442061c04b001a07d40d181ed009a030c0e780df05b601dc0718b7d0b964654253814d000a070206fc1ed03ea012c06181a302b6086414e829b05220a6419980df1292066c25c82f5093e)) (q (ReplayFast.packedGroup 6 0x1d400280430371004e2cd808b0c02061a008c00b0aee0024043873d011e005c09d81b9015a02bc02f800501e20054424801d06d90026005813b001206e406a80110026119a008c00b027606e406a800b027606e4275934e8013194400b8011208e002c09d81b901aa002411880138a6a04f2004c13b002a1c3403b84fd00e232b4637812b0dd21cfc0da887b0d823e2400481408023194428486770ce6005c045800b027603bc22b845b037213f402f801300a2129400887ed1e4642043f4401180e213f400840138026000c0b0800d022a1b6c7044011811601441e280f70196003c2f881868017004439e80c500460054855800b10f1008e785801100431cf403d805501c1006e0788086803310a42a680e501b603ea008c73d002202a40c0801b071a4f1404f8015040e029416280b480231ba400d805f278a005404380770a9a0332002cec101de02bc0524003802a02fc00a80030c5e004411d800500320c240268e890051006602681df0612003c04c8894800b0044026823b00060014028830900622252002c0050022013400183091c12130407c8158800b00442e680d3047600140174011802218bc00a8001002e0d2400780af0042212c7838ec100ca0112008c0110ca200141a583490032003c013815101760054000804f0daa01ec76080a501de0952008c0110b96034c00c401180220b14002862f002a000c000801701ae214c7ae87f500460d2c0198349006e013c012800f00a213dc760850900de009c05282690411008e00b80230065004600280470c5e005400882370172172c01a801700660d241a5800f004a009c446850900cd00de00b8e0919a2009201ac0150c5e11a401980231052213c01880d6804700041a4800f004602bc0138ec101de0292019c0011d82011437480e680533b042a6930b00ad0046000801101a6172c0a280a90c5e000c00b8029006a1f4c0194035802e00542a6800504ce10a404383a70696054410480ef05b5004600a854d028a02a4002862f0006005c01480350fa6099c2138429010e0e9c0bd846701de44fc0084035802e00ce425802b006302bc0394029802e00a43e9884b0066009c0394029802e03a422180510786334470480f90049007e7608044800b017400f803501b2001200fc05d0c46187c31285a70b82011c3178015006203440ee801f058a08ec00080a502f60e9c0b180ef25be0a6c06a8028803f011c02e86250062187c2d385c103ba003c309801f002a000c05c8309009a3a241898099014200f401f80450d8a1b0c0ca80bd01fa024441a8093098d00c611e82430289008e0008084803f0cc4001c30b06921be403f801f06160d2437c86f5071608bc37d800300760a2a001c0c3058a003c00a86dd071600046378003002e013c01886d50046034c030862300f60294077817a8063030c36e805b006e0a5c1158101027e06f42f7401f8dba1b7c18583490df21bd41c586fb17ba007c85e800f187a2f7410881ff004e2fcc5f58067101a011c01b401f987a2e4410b800e802303e408240038b32007c00881d10b4e02dc030805a8003000c025800080173c1c0324003801e0cdc024801500023b0400180a307461f543eb8e7d1e0e019403b854d1d621cb404685231c61000e001800b0029000e0018001014600c4013826b001d00c6000800300623b0409a872500ee028c07281430be203bc1d380df061e172c02080d302f5012e051826a80630004051826b001e012400a8ec10096153404a80530d821b7c02b84f7038a0de41d9808d00621de2029c00f00de0cf402580011d82028c02981c504f613dc08193d300ad014e02580011d82003c00185f10256005c1bb8379011a014c0068e0900ae13dc04b80c109ba414a029c0010a120ddc131857a80970124983801480933dfc00040319e0e04a439340039d82002c00180170146012401088550fbe012c1d0837704c6000400580a3002e000c7608049004221543ef804b07420ddc42687af10a61db40188053001e01bc88d82810442088c07a80c103d60754054809f00b60b0c02380ff01b9014e1a480891b65012e19c80028063000400580031d820124297853700620ce41a485631bce083c0364049802a028c03580948063005c001800f00de0cf429b85350002028c076827f0fb61dac427809f024a03d401082f3015200c2005c09d0001000e000809d002e028c00a80770042212c7838ec100ca04d2000c00305ae018c000815f0659000e0018337001d000e16b80630a22020416b8063037e04c42b480a300060d4c005816d009601a416b8063037e04c40ef85690006012427c8055014617c4055862f0112014c04d828280d30224058400b80920b5c03181bf026215a40019135105e3f543ef8055014601a403c815500fa03cc07a800b04e9020607c82d7037e018c09885690005014e0ef858d016e0a0a024c2d700c601240af8000809301240df806302ee0322024c0b30092003c19b8344809302cc0248081021603e4012835300a6048402591e50105020604080890092018c1a9805303be055407140818112028c1aa404b80960484106400386a61444085808121460414001818d09d2137c31480ce820b032400683a707590076317802a800f007400340dd81ba001a080c55d000d02960528006817f02fc0034037806e) (q (ReplayFast.packedGroup 3 0xe001804e800b00147bf8003009e00140538015000f016403240058006013c03d85131046008402f81770035000e00580030276018a001c73d002e00240478003010e002c09d8005018203ac0dc880700be21f400340038a12384c8238015000601dc19380dd1c210016005813b000a003409e81b8801b003400585770012021c39e808f0ac6022c2988539005a345438580f10fee02b400c810b0112005415781e70295003600585770012021c39e808f002e158c09d800f002214c43858539005a03c43f68765109201d4063806f0056003407a843d1c0d00162848009010e002c09d8013001e004438580f10fda) (ReplayFast.packedGroup 0 0x400f8003002a00140114003800a000c7b980070071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29985 : (runProg 6 (evenMask 217) (s29985,get4 s29985 0) p29985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h38 h64 h78 h87 h90 h91 h93 h102 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z994,(R (R Z5073 u22 22) u78 78),Z994,Z994⟩,⟨Z1863,Z6518,Z1863,Z1863⟩,⟨(R u124 Z2663 124),(R (R Z7816 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z187,Z3886,Z187,Z187⟩,⟨Z1139,Z5273,Z1139,Z1139⟩,⟨(R u38 Z2061 38),(R (R Z6792 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2843⟩,⟨⟨Z455,Z4292,Z455,Z455⟩,⟨(R u90 Z1343 90),(R Z5494 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2270 107),(R Z7065 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4914 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5984,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R Z2485 u128 128),Z7474,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1014,(R (R Z5101 u22 22) u78 78),Z1014,Z1014⟩,⟨Z1887,(R Z6586 u30 30),Z1887,Z1887⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1183 87),Z5305,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2100 u72 72),(R Z6851 u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2876⟩,⟨⟨(R u90 Z501 90),(R Z4356 u22 22),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u27 Z1362 27),Z5768,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2310 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z755,Z4942,Z755,Z755⟩,⟨(R (R Z1650 u16 16) u64 64),Z6138,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z5174 u78 78),Z1032,Z1032⟩,⟨(R u38 Z1965 38),Z6694,(R u38 Z1965 38),(R u38 Z1965 38)⟩,Z2773⟩,⟨⟨Z300,(R Z4168 u78 78),Z300,Z300⟩,⟨(R u87 Z1199 87),Z5377,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2205,Z6910,Z2205,Z2205⟩,Z2946⟩,⟨⟨(R Z587 u16 16),Z4586,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1450 90),Z5803,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z828 u72 72),Z5014,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6260 u16 16) u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),Z5202,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2044,(R (R Z6747 u64 64) u128 128),Z2044,Z2044⟩,Z2815⟩,⟨⟨(R u8 Z360 8),Z4228,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1242,(R Z5464 u22 22),Z1242,Z1242⟩,⟨(R u107 Z2233 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2989⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨(R u93 Z1516 93),Z5855,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7399,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3339⟩,⟨⟨(R u90 Z923 90),Z5047,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1818 107),Z6362,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,(R Z5082 u78 78),Z998,Z998⟩,⟨Z1869,(R Z6534 u30 30),Z1869,Z1869⟩,⟨(R u124 Z2671 124),Z7833,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z191,Z4054,Z191,Z191⟩,⟨Z1144,Z5281,Z1144,Z1144⟩,⟨(R u38 (R u8 Z2065 8) 38),Z6801,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,Z2850⟩,⟨⟨Z466,Z4308,Z466,Z466⟩,⟨(R u90 Z1347 90),(R Z5499 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7117 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z4919 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1607 87),Z6002,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2495 49),Z7506,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3455⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1018,(R Z5152 u78 78),Z1018,Z1018⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z247,(R Z4126 u78 78),Z247,Z247⟩,⟨(R u87 Z1187 87),Z5312,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2885⟩,⟨⟨(R u43 Z519 43),(R Z4368 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1369 27),Z5773,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2315 109),(R Z7304 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z773,Z4948,Z773,Z773⟩,⟨Z1663,Z6190,Z1663,Z1663⟩,⟨(R u113 Z2518 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1036,(R Z5179 u78 78),Z1036,Z1036⟩,⟨(R u38 Z1969 38),(R (R Z6708 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u87 Z340 87),(R Z4174 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1219,Z5386,Z1219,Z1219⟩,⟨(R u43 Z2214 43),(R Z6928 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R Z591 u16 16),Z4616,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 (R u90 Z1454 90) 124),Z5810,(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u45 Z2335 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5020,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z6306,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3559⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5207,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2049,(R Z6765 u16 16),Z2049,Z2049⟩,(R u87 Z2820 87)⟩,⟨⟨(R u8 Z369 8),Z4236,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5469 u22 22),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2238 107),Z7018,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z613,Z4714,Z613,Z613⟩,⟨(R u93 Z1547 93),Z5862,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7406,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3394⟩,⟨⟨Z932,Z5053,Z932,Z932⟩,⟨Z1833,Z6394,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R Z5087 u78 78),Z1002,Z1002⟩,⟨Z1876,Z6554,Z1876,Z1876⟩,⟨Z2677,(R (R Z7839 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z195 1),(R Z4064 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1175 87),Z5294,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u8 Z2069 8),Z6821,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2859⟩,⟨⟨Z481,(R Z4333 u22 22),Z481,Z481⟩,⟨(R u90 Z1352 90),(R Z5505 u22 22),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7162 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u45 Z3119 45)⟩,⟨⟨Z724,Z4927,Z724,Z724⟩,⟨(R u93 Z1614 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2505 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5158 u78 78),Z1023,Z1023⟩,⟨(R Z1939 u102 102),(R (R Z6650 u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2736⟩,⟨⟨(R u38 (R u8 Z260 8) 38),(R Z4149 u78 78),(R u38 (R u8 Z260 8) 38),(R u38 (R u8 Z260 8) 38)⟩,⟨(R u87 Z1191 87),(R Z5321 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2175,(R (R Z6880 u64 64) u128 128),Z2175,Z2175⟩,(R Z2890 u128 128)⟩,⟨⟨(R u107 Z545 107),Z4564,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1385 27),Z5778,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2323 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z809,(R Z4957 u22 22),Z809,Z809⟩,⟨(R Z1674 u128 128),Z6206,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2524 49),Z7647,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1041,(R Z5185 u78 78),Z1041,Z1041⟩,⟨Z2020,Z6721,Z2020,Z2020⟩,Z2787⟩,⟨⟨Z344,(R Z4184 u78 78),Z344,Z344⟩,⟨(R u87 Z1228 87),Z5406,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2223 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 (R u90 Z2976 90) 124)⟩,⟨⟨Z597,Z4668,Z597,Z597⟩,⟨(R u124 Z1458 124),Z5841,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),(R Z7380 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5036,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1779 u102 102),Z6322,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2557 113),Z7682,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3878,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1126,(R Z5217 u22 22),Z1126,Z1126⟩,⟨(R u38 (R u8 Z2053 8) 38),(R Z6773 u16 16),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,(R u87 Z2828 87)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4248,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1334 90),(R Z5477 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2242,(R (R Z7026 u64 64) u128 128),Z2242,Z2242⟩,(R u107 Z3037 107)⟩,⟨⟨Z617,Z4720,Z617,Z617⟩,⟨(R u93 Z1554 93),Z5871,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7428,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3412⟩,⟨⟨(R u87 Z969 87),(R Z5063 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1849,Z6476,Z1849,Z1849⟩,⟨Z2628,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2628,Z2628⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R (R Z5096 u22 22) u78 78),Z1006,Z1006⟩,⟨Z1882,(R Z6570 u30 30),Z1882,Z1882⟩,⟨(R u49 Z2693 49),(R (R Z7847 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1179 87),Z5299,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2092,(R (R Z6828 u64 64) u128 128),Z2092,Z2092⟩,(R Z2866 u64 64)⟩,⟨⟨Z489,(R Z4349 u22 22),Z489,Z489⟩,⟨(R u90 Z1356 90),Z5756,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u45 Z2306 45),(R Z7185 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z749 u16 16),Z4933,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6110,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2510 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1028,(R Z5163 u78 78),Z1028,Z1028⟩,⟨(R u38 Z1956 38),Z6678,(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2762⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4154 u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u87 Z1195 87),(R Z5326 u22 22),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2201,Z6893,Z2201,Z2201⟩,Z2916⟩,⟨⟨(R Z559 u91 91),Z4574,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1419 27),Z5784,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2327 109),(R (R Z7334 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3209⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4962 u22 22),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1678,Z6226,Z1678,Z1678⟩,⟨(R u49 Z2529 49),(R Z7657 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5192 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2029,(R (R Z6730 u64 64) u128 128),Z2029,Z2029⟩,Z2801⟩,⟨⟨(R u8 Z354 8),(R Z4196 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1234 87),Z5411,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2228 107),Z6978,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 (R u90 Z2985 90) 124)⟩,⟨⟨Z604,Z4680,Z604,Z604⟩,⟨(R u93 Z1504 93),Z5846,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7392 u16 16),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3324⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5042,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1784,Z6338,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1131,Z5268,Z1131,Z1131⟩,⟨Z2057,Z6781,Z2057,Z2057⟩,(R u87 Z2833 87)⟩,⟨⟨(R u1 Z414 1),(R Z4256 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1338 90),(R Z5489 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2247 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u45 Z627 45),(R Z4905 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1578 27),(R Z5966 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2479,(R (R Z7452 u64 64) u128 128),Z2479,Z2479⟩,Z3433⟩,⟨⟨Z990,(R Z5068 u78 78),Z990,Z990⟩,⟨Z1858,(R Z6498 u30 30),Z1858,Z1858⟩,⟨Z2651,(R (R Z7802 u64 64) u128 128),Z2651,Z2651⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z995,(R Z5078 u78 78),Z995,Z995⟩,⟨Z1864,Z6522,Z1864,Z1864⟩,⟨(R u124 Z2665 124),(R (R Z7822 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z188 u72 72),(R Z3902 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1140,Z5275,Z1140,Z1140⟩,⟨(R u38 (R u8 Z2062 8) 38),Z6794,(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,Z2844⟩,⟨⟨Z459,Z4296,Z459,Z459⟩,⟨(R u90 Z1344 90),(R Z5495 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4915 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1601 93),Z5986,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2486 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1015,(R Z5148 u78 78),Z1015,Z1015⟩,⟨Z1888,(R Z6590 u30 30),Z1888,Z1888⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1184 87),Z5306,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2878⟩,⟨⟨(R u90 Z505 90),(R Z4362 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u27 Z1365 27),Z5769,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2311 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z756,Z4943,Z756,Z756⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6166 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1033,(R Z5176 u78 78),Z1033,Z1033⟩,⟨(R u38 Z1966 38),(R (R Z6698 u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,Z2775⟩,⟨⟨(R u8 Z302 8),(R Z4170 u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u87 Z1200 87),Z5378,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2206,(R (R Z6916 u64 64) u128 128),Z2206,Z2206⟩,Z2952⟩,⟨⟨(R Z588 u16 16),Z4588,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1451 90),Z5805,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2332 45),(R (R Z7362 u16 16) u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5016,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1731,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2550 113),Z7673,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z5203,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2046,Z6757,Z2046,Z2046⟩,Z2816⟩,⟨⟨(R u8 Z363 8),Z4230,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1245,(R Z5466 u22 22),Z1245,Z1245⟩,⟨(R u107 Z2234 107),Z7010,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z610,Z4706,Z610,Z610⟩,⟨(R u93 Z1517 93),Z5856,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7401,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3357⟩,⟨⟨(R u90 Z924 90),Z5049,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1819 107),(R Z6366 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z7756,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R Z5083 u78 78),Z999,Z999⟩,⟨Z1870,Z6538,Z1870,Z1870⟩,⟨(R u124 Z2672 124),Z7834,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z192 u72 72),Z4056,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1145,Z5283,Z1145,Z1145⟩,⟨Z2066,(R (R Z6805 u64 64) u128 128),Z2066,Z2066⟩,Z2852⟩,⟨⟨Z472,Z4312,Z472,Z472⟩,⟨(R u90 Z1348 90),(R Z5501 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2275 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3105⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4920 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1608,Z6010,Z1608,Z1608⟩,⟨(R u49 Z2496 49),Z7507,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z5153 u78 78),Z1019,Z1019⟩,⟨(R u45 (R u38 Z1899 38) 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u8 Z249 8),(R Z4128 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u87 Z1188 87),(R Z5317 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6871,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4554,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1371 27),Z5774,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2316 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z774,Z4950,Z774,Z774⟩,⟨Z1668,Z6194,Z1668,Z1668⟩,⟨(R u113 Z2520 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R Z5181 u78 78),Z1037,Z1037⟩,⟨Z1996,Z6713,Z1996,Z1996⟩,(R Z2784 u102 102)⟩,⟨⟨Z341,(R Z4175 u78 78),Z341,Z341⟩,⟨(R u8 Z1220 8),Z5397,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2217 43),(R Z6929 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨Z592,Z4620,Z592,Z592⟩,⟨(R u124 (R u90 Z1455 90) 124),Z5816,(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u45 Z2336 45),(R Z7372 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5025,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z6310,Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z7678,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3875,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1122,(R Z5212 u22 22),Z1122,Z1122⟩,⟨(R u38 Z2050 38),(R Z6767 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2821⟩,⟨⟨(R u8 Z372 8),Z4238,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5471 u22 22),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2239 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z614,Z4715,Z614,Z614⟩,⟨(R u93 Z1549 93),Z5864,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2435,(R (R Z7410 u64 64) u128 128),Z2435,Z2435⟩,Z3395⟩,⟨⟨Z936,Z5056,Z936,Z936⟩,⟨Z1837,(R (R Z6398 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R (R Z5092 u22 22) u78 78),Z1003,Z1003⟩,⟨Z1877,Z6558,Z1877,Z1877⟩,⟨Z2681,(R (R Z7841 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z200 1),Z4084,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1176 87),Z5296,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2080,Z6822,Z2080,Z2080⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z483 u26 26),(R Z4344 u22 22),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1353 90),(R Z5508 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2299 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z746 u16 16),Z4930,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1618 87),(R Z6066 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),(R Z7533 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R Z5159 u78 78),Z1024,Z1024⟩,⟨(R u38 Z1950 38),Z6658,(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2745⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R Z4150 u78 78),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u87 Z1192 87),(R Z5322 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2176,(R (R Z6883 u64 64) u128 128),Z2176,Z2176⟩,(R Z2891 u128 128)⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1386 27),Z5779,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2324 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z810,(R Z4959 u22 22),Z810,Z810⟩,⟨(R Z1675 u128 128),Z6214,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R Z5186 u78 78),Z1042,Z1042⟩,⟨Z2021,(R Z6722 u30 30),Z2021,Z2021⟩,Z2789⟩,⟨⟨(R u87 Z345 87),(R Z4188 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),Z5407,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2224 43),(R Z6973 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2978⟩,⟨⟨Z599,Z4672,Z599,Z599⟩,⟨(R u124 Z1459 124),Z5842,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5038,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1780 u102 102),Z6330,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3879,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1127,(R Z5218 u22 22),Z1127,Z1127⟩,⟨Z2054,(R Z6774 u16 16),Z2054,Z2054⟩,(R u87 Z2829 87)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4250,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1335 90),(R Z5479 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2243 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z618,Z4730,Z618,Z618⟩,⟨(R u90 Z1558 90),Z5953,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7429,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3415⟩,⟨⟨(R u87 Z981 87),(R Z5064 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1850,(R (R Z6490 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2647,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2647,Z2647⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,(R (R Z5097 u22 22) u78 78),Z1007,Z1007⟩,⟨Z1884,(R Z6574 u30 30),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1180 87),Z5301,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6839 u30 30),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2867⟩,⟨⟨(R u90 Z495 90),(R Z4350 u22 22),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1357 90),Z5757,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2307 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z751,Z4935,Z751,Z751⟩,⟨(R (R Z1647 u30 30) u64 64),Z6126,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z7552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,(R Z5164 u78 78),Z1029,Z1029⟩,⟨(R u38 Z1959 38),Z6682,(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2764⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4156 u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1196 87),Z5373,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2202,Z6895,Z2202,Z2202⟩,(R u113 Z2928 113)⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨(R u27 Z1421 27),Z5785,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2328 109),(R Z7337 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4964 u22 22),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6230 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5193 u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2032,(R Z6732 u16 16),Z2032,Z2032⟩,Z2804⟩,⟨⟨(R u8 Z356 8),Z4214,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1236 87),Z5413,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2229 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2986 124)⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨(R u93 Z1513 93),Z5849,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7393 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3325⟩,⟨⟨(R Z906 u22 22),Z5043,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1789 43),Z6342,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z7735 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3617⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,⟨Z1133,Z5270,Z1133,Z1133⟩,⟨(R u8 Z2058 8),Z6783,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2834⟩,⟨⟨(R u1 Z423 1),Z4274,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1340 90),(R Z5490 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2249 43),(R Z7056 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u45 Z633 45),(R (R Z4906 u22 22) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u27 Z1579 27),Z5970,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2482 u128 128),(R Z7455 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3434⟩,⟨⟨Z991,(R Z5069 u78 78),Z991,Z991⟩,⟨Z1859,Z6502,Z1859,Z1859⟩,⟨(R u124 Z2659 124),Z7803,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,(R Z5079 u78 78),Z996,Z996⟩,⟨Z1866,Z6526,Z1866,Z1866⟩,⟨(R u124 Z2668 124),(R (R Z7829 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3966,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1142,Z5276,Z1142,Z1142⟩,⟨(R u38 Z2063 38),Z6796,(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2846⟩,⟨⟨Z460,Z4305,Z460,Z460⟩,⟨(R u90 Z1345 90),(R Z5497 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2272 107),Z7110,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4916 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1602 93),Z5990,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2491 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,(R Z5150 u78 78),Z1016,Z1016⟩,⟨Z1889,(R Z6594 u30 30),Z1889,Z1889⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1185 87),Z5308,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2879⟩,⟨⟨(R Z507 u78 78),(R Z4364 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1366 27),Z5770,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2312 45),(R Z7293 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨Z758,Z4946,Z758,Z758⟩,⟨Z1654,Z6174,Z1654,Z1654⟩,⟨(R u113 Z2516 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,(R Z5177 u78 78),Z1034,Z1034⟩,⟨(R u38 Z1967 38),Z6702,(R u38 Z1967 38),(R u38 Z1967 38)⟩,Z2778⟩,⟨⟨(R u8 Z305 8),(R Z4172 u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1201,Z5380,Z1201,Z1201⟩,⟨(R u43 Z2212 43),(R Z6925 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2963⟩,⟨⟨Z589,Z4600,Z589,Z589⟩,⟨(R u124 (R u90 Z1452 90) 124),Z5806,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u45 Z2333 45),(R (R Z7364 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5017,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u38 Z1742 38),Z6294,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2551 113),Z7674,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z5204,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2047,Z6759,Z2047,Z2047⟩,(R u87 Z2817 87)⟩,⟨⟨(R u8 Z365 8),Z4232,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1253 u72 72),(R Z5467 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2236 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z611,Z4708,Z611,Z611⟩,⟨(R u93 Z1518 93),Z5858,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7402 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3392⟩,⟨⟨(R u90 Z926 90),Z5050,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1827 107),Z6374,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R Z5084 u78 78),Z1000,Z1000⟩,⟨Z1874,Z6542,Z1874,Z1874⟩,⟨Z2673,(R (R Z7836 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z193 u72 72),Z4060,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1146,Z5284,Z1146,Z1146⟩,⟨(R u8 Z2067 8),Z6819,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2853⟩,⟨⟨Z474,(R Z4330 u22 22),Z474,Z474⟩,⟨(R u90 Z1350 90),(R Z5502 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7157 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4921,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6012,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2499 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,(R Z5155 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1930 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2731⟩,⟨⟨(R u38 (R u8 Z251 8) 38),(R (R Z4130 u22 22) u78 78),(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R u87 Z1189 87),(R Z5318 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6873 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4556,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1383 27),Z5775,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2317 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z775,Z4951,Z775,Z775⟩,⟨Z1672,(R Z6198 u30 30),Z1672,Z1672⟩,⟨(R u113 Z2521 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z5182 u78 78),Z1038,Z1038⟩,⟨Z2017,(R Z6715 u16 16),Z2017,Z2017⟩,(R Z2785 u102 102)⟩,⟨⟨(R u87 Z342 87),(R Z4176 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u8 Z1221 8),Z5403,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2221 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z2973 124)⟩,⟨⟨Z594,Z4652,Z594,Z594⟩,⟨Z1456,Z5838,Z1456,Z1456⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5027,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R Z6314 u30 30),Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z7679,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩⟩,⟨⟨⟨Z149,Z3876,Z149,Z149⟩,⟨Z1124,(R Z5213 u22 22),Z1124,Z1124⟩,⟨(R u38 Z2051 38),(R (R Z6770 u16 16) u30 30),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R u87 Z2822 87)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4240,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5472 u22 22),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2240 107),Z7023,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z615,Z4716,Z615,Z615⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5865,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R Z2456 u64 64),Z7424,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3397⟩,⟨⟨(R Z959 u23 23),(R Z5057 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,(R (R Z6446 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R Z7782 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R (R Z5093 u22 22) u78 78),Z1004,Z1004⟩,⟨Z1879,Z6562,Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z7843,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4088,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1177 87),Z5297,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2081,Z6823,Z2081,Z2081⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z485 u26 26),(R Z4346 u22 22),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1354 90),Z5754,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u45 Z2300 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z747 u16 16),Z4931,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,Z6078,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z7534 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5160 u78 78),Z1025,Z1025⟩,⟨(R u38 Z1953 38),(R (R Z6670 u64 64) u128 128),(R u38 Z1953 38),(R u38 Z1953 38)⟩,(R u38 Z2746 38)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4151 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u87 Z1193 87),(R Z5323 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R Z6885 u16 16),Z2177,Z2177⟩,(R Z2892 u128 128)⟩,⟨⟨(R u107 Z551 107),Z4570,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,Z5781,Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R Z7329 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z813,(R Z4960 u22 22),Z813,Z813⟩,⟨(R Z1676 u128 128),Z6218,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2526 49),(R Z7654 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5188 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2022,Z6723,Z2022,Z2022⟩,Z2792⟩,⟨⟨(R u87 Z346 87),Z4192,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1231 87),Z5408,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2225 43),Z6974,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z2983 124)⟩,⟨⟨Z602,Z4674,Z602,Z602⟩,⟨(R u93 Z1493 93),Z5843,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R Z7388 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3321⟩,⟨⟨Z883,Z5040,Z883,Z883⟩,⟨Z1781,Z6332,Z1781,Z1781⟩,⟨Z2574,(R (R Z7686 u64 64) u128 128),Z2574,Z2574⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,⟨Z1128,(R Z5220 u22 22),Z1128,Z1128⟩,⟨Z2055,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2055,Z2055⟩,(R u87 Z2831 87)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4252,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1336 90),(R Z5480 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2244 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u45 Z622 45),Z4732,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u90 Z1563 90),Z5958,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3417⟩,⟨⟨(R Z986 u91 91),(R Z5066 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1853,(R (R Z6492 u64 64) u128 128),Z1853,Z1853⟩,⟨(R Z2649 u60 60),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R (R Z5098 u22 22) u78 78),Z1008,Z1008⟩,⟨Z1885,(R Z6578 u30 30),Z1885,Z1885⟩,⟨(R u49 Z2700 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1181 87),Z5302,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6843,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,Z2869⟩,⟨⟨(R u90 Z499 90),(R Z4351 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1359 90),Z5759,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2308 45),(R (R Z7237 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z752,Z4936,Z752,Z752⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6130,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z7554,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R Z5172 u78 78),Z1030,Z1030⟩,⟨(R u38 Z1962 38),(R (R Z6686 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2769⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4164 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1197 87),Z5375,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2203,(R (R Z6900 u64 64) u128 128),Z2203,Z2203⟩,(R u113 Z2937 113)⟩,⟨⟨Z579,Z4582,Z579,Z579⟩,⟨Z1430,Z5788,Z1430,Z1430⟩,⟨Z2329,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2329,Z2329⟩,Z3211⟩,⟨⟨(R Z826 u78 78),(R Z4965 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z7667,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5198,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2038,Z6736,Z2038,Z2038⟩,(R Z2809 u23 23)⟩,⟨⟨(R u8 Z357 8),Z4216,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1238,Z5414,Z1238,Z1238⟩,⟨(R u107 Z2230 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 (R u90 Z2987 90) 124)⟩,⟨⟨Z607,Z4696,Z607,Z607⟩,⟨(R u93 Z1514 93),Z5852,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3327⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5045,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1807,(R (R Z6346 u64 64) u128 128),Z1807,Z1807⟩,⟨(R u49 Z2588 49),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩⟩,⟨⟨⟨Z181,Z3884,Z181,Z181⟩,⟨Z1134,Z5271,Z1134,Z1134⟩,⟨(R u8 Z2059 8),(R Z6784 u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2840⟩,⟨⟨(R u65 Z437 65),Z4276,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1341 90),(R Z5492 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2251 43),(R (R Z7059 u16 16) u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u109 Z657 109),(R Z4911 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,Z5972,Z1582,Z1582⟩,⟨Z2483,(R Z7456 u30 30),Z2483,Z2483⟩,Z3436⟩,⟨⟨Z992,(R Z5071 u78 78),Z992,Z992⟩,⟨Z1860,Z6506,Z1860,Z1860⟩,⟨Z2661,(R (R Z7811 u64 64) u128 128),Z2661,Z2661⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z997,(R Z5081 u78 78),Z997,Z997⟩,⟨Z1867,(R (R Z6530 u64 64) u128 128),Z1867,Z1867⟩,⟨(R u124 Z2669 124),(R (R Z7831 u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4052 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1143,Z5278,Z1143,Z1143⟩,⟨(R u38 (R u8 Z2064 8) 38),(R Z6797 u30 30),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,Z2847⟩,⟨⟨Z463,Z4307,Z463,Z463⟩,⟨(R u90 Z1346 90),(R Z5498 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2273 107),Z7112,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4917 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),(R Z5994 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2492 49),Z7502,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1017,(R Z5151 u78 78),Z1017,Z1017⟩,⟨Z1890,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1890,Z1890⟩,(R u113 Z2718 113)⟩,⟨⟨Z244,(R Z4124 u78 78),Z244,Z244⟩,⟨(R u87 Z1186 87),Z5309,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6863,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2882⟩,⟨⟨Z512,(R Z4366 u22 22),Z512,Z512⟩,⟨(R u27 Z1367 27),Z5772,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2314 109),(R Z7302 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z772,Z4947,Z772,Z772⟩,⟨Z1657,Z6178,Z1657,Z1657⟩,⟨(R u113 Z2517 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,(R Z5178 u78 78),Z1035,Z1035⟩,⟨(R u38 Z1968 38),(R (R Z6706 u64 64) u128 128),(R u38 Z1968 38),(R u38 Z1968 38)⟩,(R Z2781 u102 102)⟩,⟨⟨(R u8 Z309 8),(R Z4173 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1218 8),Z5381,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2213 43),(R Z6926 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R Z590 u16 16),Z4604,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1453 90),Z5807,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7367 u16 16) u30 30),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5019,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1748 38),Z6304,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u113 Z2552 113),Z7675,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5206,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2048,(R Z6764 u16 16),Z2048,Z2048⟩,Z2818⟩,⟨⟨(R u8 Z366 8),Z4234,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1254,(R Z5468 u22 22),Z1254,Z1254⟩,⟨(R u107 Z2237 107),Z7016,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2999⟩,⟨⟨Z612,Z4713,Z612,Z612⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5859,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7405,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3393⟩,⟨⟨(R u90 Z927 90),Z5052,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1828 107),Z6386,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R Z5086 u78 78),Z1001,Z1001⟩,⟨Z1875,Z6550,Z1875,Z1875⟩,⟨(R u124 Z2674 124),Z7837,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z194,(R Z4062 u22 22),Z194,Z194⟩,⟨Z1147,Z5292,Z1147,Z1147⟩,⟨(R u8 Z2068 8),(R Z6820 u30 30),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2856⟩,⟨⟨Z477,(R Z4332 u22 22),Z477,Z477⟩,⟨(R u90 Z1351 90),(R Z5504 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2277 107),Z7159,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4922 u22 22),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6014,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2502 49),Z7526,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1022,(R Z5156 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1931 109),Z6638,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734⟩,⟨⟨(R u8 Z258 8),(R (R Z4132 u22 22) u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u87 Z1190 87),(R Z5320 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2155,(R (R Z6877 u64 64) u128 128),Z2155,Z2155⟩,Z2889⟩,⟨⟨(R u107 Z542 107),Z4562,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1384 27),Z5777,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2322 109),(R Z7315 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z776,(R Z4956 u22 22),Z776,Z776⟩,⟨(R Z1673 u128 128),Z6202,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2523 49),(R Z7643 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3510⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z1039,(R Z5183 u78 78),Z1039,Z1039⟩,⟨Z2018,Z6719,Z2018,Z2018⟩,(R Z2786 u102 102)⟩,⟨⟨(R u87 Z343 87),(R Z4182 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5404,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2222 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2975 124)⟩,⟨⟨Z596,Z4656,Z596,Z596⟩,⟨(R u124 Z1457 124),Z5839,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7379 u16 16),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5028,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1778 u102 102),Z6318,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3877,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1125,(R Z5216 u22 22),Z1125,Z1125⟩,⟨(R u38 Z2052 38),(R Z6772 u16 16),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R u87 Z2823 87)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4246,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1299 93),(R Z5476 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2241 107),Z7024,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z616,Z4718,Z616,Z616⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5868,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R Z2457 u16 16),(R Z7425 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3399⟩,⟨⟨(R u87 Z968 87),(R (R Z5058 u22 22) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1841,(R Z6458 u30 30),Z1841,Z1841⟩,⟨Z2626,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2626,Z2626⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R (R Z5095 u22 22) u78 78),Z1005,Z1005⟩,⟨Z1881,(R (R Z6566 u64 64) u128 128),Z1881,Z1881⟩,⟨(R u49 Z2688 49),(R (R Z7845 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1178 87),Z5298,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2083,Z6824,Z2083,Z2083⟩,(R Z2865 u64 64)⟩,⟨⟨(R u90 Z488 90),(R Z4348 u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1355 90),Z5755,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u45 Z2301 45),(R Z7181 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z748 u16 16),Z4932,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1630,Z6102,Z1630,Z1630⟩,⟨(R u113 Z2509 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,(R Z5161 u78 78),Z1027,Z1027⟩,⟨(R u38 Z1955 38),(R (R Z6672 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R u38 Z2748 38)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4152 u78 78),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1194 87),(R Z5325 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,Z6889,Z2178,Z2178⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1418 27),Z5782,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2326 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z822,(R Z4961 u22 22),Z822,Z822⟩,⟨(R Z1677 u128 128),Z6222,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2528 49),(R Z7655 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3840,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5189 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2025,Z6724,Z2025,Z2025⟩,Z2795⟩,⟨⟨(R Z348 u72 72),(R Z4194 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1232 87),Z5410,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2226 107),Z6976,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z2984 124)⟩,⟨⟨Z603,Z4676,Z603,Z603⟩,⟨(R u93 Z1497 93),Z5845,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z7389 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3322⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5041,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1782 u102 102),Z6334,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2575,(R (R Z7687 u64 64) u128 128),Z2575,Z2575⟩,Z3615⟩⟩,⟨⟨⟨Z165,Z3881,Z165,Z165⟩,⟨Z1130,(R Z5221 u22 22),Z1130,Z1130⟩,⟨(R u8 Z2056 8),Z6779,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u1 Z408 1),(R Z4254 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1337 90),(R Z5488 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2246 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u45 Z625 45),(R Z4904 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1572,Z5962,Z1572,Z1572⟩,⟨Z2476,Z7448,Z2476,Z2476⟩,Z3432⟩,⟨⟨Z989,(R Z5067 u78 78),Z989,Z989⟩,⟨Z1856,Z6494,Z1856,Z1856⟩,⟨(R Z2650 u60 60),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R (R Z5100 u22 22) u78 78),Z1009,Z1009⟩,⟨Z1886,(R Z6582 u30 30),Z1886,Z1886⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z231 65),Z4108,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1182 87),Z5303,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z6847 u64 64) u128 128),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,Z2872⟩,⟨⟨Z500,(R Z4352 u22 22),Z500,Z500⟩,⟨(R u27 Z1361 27),Z5760,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2309 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z753,(R Z4937 u22 22),Z753,Z753⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6134 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R Z5173 u78 78),Z1031,Z1031⟩,⟨(R u38 Z1964 38),Z6690,(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2771⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4166 u78 78),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1198 87),Z5376,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2204,(R Z6901 u16 16),Z2204,Z2204⟩,Z2942⟩,⟨⟨(R Z586 u16 16),Z4584,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5798,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u45 Z2330 45),(R (R Z7353 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5012,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6250 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),Z7668,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),Z5199,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2043,Z6740,Z2043,Z2043⟩,(R Z2810 u23 23)⟩,⟨⟨(R u8 Z359 8),Z4220,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1240,Z5417,Z1240,Z1240⟩,⟨(R u107 Z2232 107),(R Z7003 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 (R u90 Z2988 90) 124)⟩,⟨⟨Z608,Z4702,Z608,Z608⟩,⟨(R u93 Z1515 93),Z5853,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3328⟩,⟨⟨(R u90 Z920 90),Z5046,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1815 107),Z6358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,⟨Z1137,Z5272,Z1137,Z1137⟩,⟨(R u38 Z2060 38),Z6788,(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2841⟩,⟨⟨(R u65 Z440 65),Z4280,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1342 90),(R Z5493 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2269 107),(R Z7062 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u109 Z659 109),(R Z4912 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1591 27),Z5974,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2484 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3437⟩,⟨⟨Z993,(R Z5072 u78 78),Z993,Z993⟩,⟨Z1862,Z6514,Z1862,Z1862⟩,⟨(R u124 Z2662 124),(R (R Z7814 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29985 ok29985)
