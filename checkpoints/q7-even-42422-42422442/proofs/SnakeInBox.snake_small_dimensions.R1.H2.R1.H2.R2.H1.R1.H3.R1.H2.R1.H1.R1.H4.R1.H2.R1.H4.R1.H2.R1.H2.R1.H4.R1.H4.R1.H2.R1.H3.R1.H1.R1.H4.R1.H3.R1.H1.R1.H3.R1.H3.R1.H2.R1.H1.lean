import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s33722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8781713133058793504830) (lf 57349)) (node (lf 128105521160359) (lf 954873085252239432) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 8265042165009354391606) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 129749620326412) (lf 16443547845) (lf 16443547845))) (node (node (lf 900799099506311300) (lf 3473749) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071953479747289230) (lf 864793392700719162) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071970524325265550) (lf 8265069196502723313736) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315742797) (lf 140748495519780) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 107212988088350) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 7379535385880762466334) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729111) (lf 130856045183086) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 140748494700580) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15100813471) (lf 105564659515427) (lf 15100813471) (lf 15100813471)) (node (lf 1564831) (lf 918826691014000680) (lf 1564831) (lf 1564831)) (node (lf 1843421) (lf 855785093397463048) (lf 1843421) (lf 1843421)) (node (lf 1711434935858593852) (lf 1153051258790969392) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 1204363) (lf 3178801) (lf 9003074085033454960744) (lf 1204363)) (node (lf 8560118009301034123400) (lf 1080980466318344259) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 7527136375461634375738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 936836692953399310) (lf 16577781927) (lf 16577781927))) (node (node (lf 909820593553129611) (lf 3473761) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12953460905) (lf 927851484065415240) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573325) (lf 8855392031758801862734) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994217999302828) (lf 12349341756) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2080563219) (lf 107215269789760) (lf 2080563219) (lf 2080563219)) (node (lf 106115288719529) (lf 7822320294045380313118) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630359) (lf 140753864646772) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 101166210318374) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119008) (lf 900822191598796858) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 8560145008904202862600) (lf 141302345441441) (lf 141302345441441)) (node (lf 17248821441) (lf 129754720993340) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3244349) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1080950781652107294) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 7822347331036307374138) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487591464) (lf 101164599705614) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731956871) (lf 3162479) (lf 9731956871) (lf 9731956871)) (node (lf 8855301943827363070096) (lf 116557897203796) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085524113) (lf 936826793389326350) (lf 123709085524113) (lf 123709085524113)) (node (lf 1958123) (lf 936856485370658884) (lf 1958123) (lf 1958123))) (node (node (lf 2080595987) (lf 9664659491) (lf 2080595987) (lf 2080595987)) (node (lf 855786745484361882) (lf 1008893186003435550) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272265) (lf 828743704423596040) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1153029268155433002) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192706764834) (lf 900827140340645946) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681115941660810297348) (lf 1080973873275338824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 747675606019325964) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 140753327554668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 16040468647) (lf 109962706681928) (lf 16040468647) (lf 16040468647)) (node (lf 1062970472298815684) (lf 918839885153534016) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449976939) (lf 140748226986004) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559503) (lf 3539321) (lf 114910844559503) (lf 114910844559503)) (node (lf 12013838485) (lf 864785697058848798) (lf 12013838485) (lf 12013838485)) (node (lf 1990867) (lf 950367284923760682) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992432) (lf 7674593222366639472676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14765260954) (lf 954870333990141982) (lf 14765260954) (lf 14765260954)) (node (lf 12953575611) (lf 7527109343968265453608) (lf 12953575611) (lf 12953575611)) (node (lf 1728715) (lf 828753600028393480) (lf 1728715) (lf 1728715)) (node (lf 1693419988264484952) (lf 8560145030894435418160) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 22542605918217) (lf 900827140743299136) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912860231) (lf 7379535399074901999670) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 1044925280483049484) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1071971067906097212) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 1153035866970128452) (lf 548871)) (node (lf 128104984289445) (lf 109964249989192) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 8265060179407863906358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 936856480001851404) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812294115631236) (lf 3424599) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1450033) (lf 954865385248292922) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 8855392028460266979400) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 855777398426681386) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704425477) (lf 11543904323) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957911) (lf 8264979101420431556638) (lf 101717107957911) (lf 101717107957911)) (node (lf 974919) (lf 127550328823868) (lf 974919) (lf 974919)) (node (lf 141303419314353) (lf 8560226089090658467876) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12953329809) (lf 113262785298510) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028272) (lf 954855488033030184) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 1062950676256882696) (lf 794719) (lf 794719)) (node (lf 17249034431) (lf 1062947375842558002) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 1153052362329145452) (lf 7158066364012550996100)) (node (lf 1342130966965346338) (lf 123158389522528) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5302231115) (lf 8855301948771138011194) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 6493992582353198022670) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 147339658502154) (lf 3162467) (lf 147339658502154) (lf 147339658502154)) (node (lf 16174817457) (lf 109960827437128) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595529) (lf 1008922872817385556) (lf 132505178595529) (lf 132505178595529)) (node (lf 1648379043718709350) (lf 127555698163816) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 10671546503) (lf 112163273441356) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 7600977379558972555294) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288981) (lf 101164196659208) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 936839987327369254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1315106069458231330) (lf 918841538581725238) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 565315) (lf 102266125090874) (lf 565315) (lf 565315)) (node (lf 1153045214430691488) (lf 8560226073697495678984) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3187075) (lf 1044939579503476798) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 96768634470564) (lf 837761899331797032) (lf 96768634470564) (lf 96768634470564)) (node (lf 59928551661581) (lf 954865383637680186) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 140747018305550) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892722831) (lf 3441009) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 774711505487986718) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8265082710607389065360) (lf 107762877620292) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 1062963872007028816) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 878294296917508126) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 864785697729937448) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007709) (lf 936836692550746120) (lf 1007709) (lf 1007709)) (node (lf 7986896951) (lf 101166881407024) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282306727) (lf 918841538850160698) (lf 12282306727) (lf 12282306727)) (node (lf 125908377215173) (lf 1008918478260535372) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1071934784021839884) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 882809985133166652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899020807) (lf 3391821) (lf 4899020807) (lf 4899020807)) (node (lf 12819194023) (lf 123156846215264) (lf 12819194023) (lf 12819194023)) (node (lf 61028197556239) (lf 927847084408291392) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255266859) (lf 140749837598740) (lf 8255266859) (lf 8255266859))) (node (node (lf 114910844690577) (lf 3391869) (lf 114910844690577) (lf 114910844690577)) (node (lf 16443187365) (lf 1008900885134966814) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632900) (lf 1071972721200316458) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 792723698397610020) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960965571011592206) (lf 107212987891742) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 837761897721184296) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 828755799051681800) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 7674728336952530599984) (lf 1007723) (lf 1007723))) (node (node (lf 57727112241161) (lf 954868685058244672) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 8264979114614571089974) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 855775192826560524) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 1099005860212703292) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 8707908152260916215888) (lf 1138821)) (node (lf 101716705222793) (lf 1080976068271767619) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455598217) (lf 8855364996966898057270) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 140753058463756) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 167133284016168) (lf 900825488254632000) (lf 167133284016168) (lf 167133284016168)) (node (lf 53331750395977) (lf 1080973869785677896) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 882802294725836848) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220741) (lf 107214598701110) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 7527136360068471586846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 17180549180) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014896) (lf 1153049058962374692) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1008911880453079184) (lf 123158389948512) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 864791195556511798) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 855758700152324104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846282943) (lf 1153035865762168882) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 2483101701) (lf 2483101701)) (node (lf 12550774955) (lf 819742003264143390) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 7822320309438543102010) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 747675607495917582) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43432789794827) (lf 3211625) (lf 43432789794827) (lf 43432789794827)) (node (lf 132503030833321) (lf 1080976070419546188) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 950352988990685192) (lf 132505178595473) (lf 132505178595473)) (node (lf 1648378493627318350) (lf 104464342564924) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1543675913) (lf 116559172468820) (lf 1543675913) (lf 1543675913)) (node (lf 33539064487963) (lf 918821193455861790) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288969) (lf 1071931485486940168) (lf 6510288969) (lf 6510288969)) (node (lf 7852679253) (lf 8560226090190170095654) (lf 7852679253) (lf 7852679253))) (node (node (lf 11611218085) (lf 1080963977066709046) (lf 11611218085) (lf 11611218085)) (node (lf 1630403) (lf 954868685662224448) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1153035862943596552) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 1044949475108126800) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 129753983303844) (lf 927833891879370792) (lf 129753983303844) (lf 129753983303844)) (node (lf 121510062301381) (lf 7527172407557188288576) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789159081) (lf 1153029266276384782) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13892706439) (lf 3277173) (lf 13892706439) (lf 13892706439)) (node (lf 16308953267) (lf 7379454321087469649950) (lf 16308953267) (lf 16308953267)) (node (lf 8855446076609772716176) (lf 950356289404665892) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 1062977066146562152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550660251) (lf 878301993499017246) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 1080958479844114472) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 6493992579054663139336) (lf 1007691) (lf 1007691)) (node (lf 2023655) (lf 1098979475960266800) (lf 2023655) (lf 2023655))) (node (node (lf 127005875314855) (lf 954865381221621818) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 1008919577772163150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 96767761055756) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 936856480001851452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454791) (lf 3440975) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040583339) (lf 864791193677463606) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929432590) (lf 8855446067257749012544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 1153049057888632852) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845490254913678) (lf 3506557) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 134152768077988) (lf 7084369466302363254814) (lf 134152768077988) (lf 134152768077988)) (node (lf 134704470204565) (lf 936845485086998576) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 878307491728326696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911309471) (lf 864783495485456424) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 792708305234821128) (lf 6510321749) (lf 6510321749)) (node (lf 2056379) (lf 8560226095687728234544) (lf 2056379) (lf 2056379))) (node (node (lf 57727649128457) (lf 1080969471201902627) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 7527136373262611120182) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 1071953475719790604) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 140753326932028) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 1153051260938453072) (lf 1138823)) (node (lf 6789194545579406164104) (lf 1008919579315667022) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 8855446061760190873654) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 6493920524759159963662) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 1008911879311720512) (lf 11879686313) (lf 11879686313)) (node (lf 12396716465226540220488) (lf 8855392030659290234956) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080994218402152620) (lf 855781796473192498) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 107214867136570) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 1062965523287736382) (lf 1728711) (lf 1728711)) (node (lf 9445818463007429755056) (lf 828759099599880230) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 417827) (lf 837769590141796387) (lf 417827) (lf 417827)) (node (lf 141300197695649) (lf 1008906383632629814) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345474257) (lf 1062924286098374664) (lf 141302345474257) (lf 141302345474257)) (node (lf 140753999085758) (lf 104465953177660) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 918821195066474526) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 7822338323837052616762) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 8560081961807954444302) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365067) (lf 3178861) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751733905) (lf 1080977169931173966) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353741) (lf 116009885581324) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 17181179964) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261056275651919880) (lf 123158389719136) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 94905178124558541550600218) (lf 8265096195010743402526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729161) (lf 828740405888663560) (lf 729161) (lf 729161)) (node (lf 13724918087124272316500) (lf 936842186350624810) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15369347237) (lf 864793393975787578) (lf 15369347237) (lf 15369347237)) (node (lf 42336097181701) (lf 918844286689706056) (lf 42336097181701) (lf 42336097181701)) (node (lf 843843) (lf 8781713103371979554824) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 1062977067757174888) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 11879669903) (lf 92368641392680) (lf 11879669903) (lf 11879669903)) (node (lf 990906280989769924) (lf 8855337980866691924032) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1049465172316979368) (lf 1153049057485979662) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 97316511015049) (lf 3424633) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273685835922) (lf 8855193846986918133790) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942163) (lf 950357389318963242) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 140753864228980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14832378005) (lf 878307491057238046) (lf 14832378005) (lf 14832378005)) (node (lf 1432179320012849182) (lf 8264961092519480180776) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1810643) (lf 7674584199774221926408) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 1062946276330930224) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005875298439) (lf 1080966172666970147) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 1080987067414872160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 747687700647411724) (lf 1597603) (lf 1597603)) (node (lf 3211535) (lf 1098986069003108412) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110510650499205) (lf 3293521) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040386703) (lf 954863186225037366) (lf 16040386703) (lf 16040386703)) (node (lf 1071971074416656582) (lf 7822338331533634011208) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224444023324234301610) (lf 792723705108496420) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 107214597963811) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 116011631575108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 101166076100644) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 855771900802154638) (lf 1008913530189774888) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325087) (lf 900812292504485928) (lf 12819325087) (lf 12819325087)) (node (lf 761941) (lf 8560081958509419560968) (lf 761941) (lf 761941)) (node (lf 7315628093) (lf 8707908134668730171440) (lf 7315628093) (lf 7315628093))) (node (node (lf 128104447402149) (lf 107215269593152) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 8855301946572114755638) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 17181376524) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 8560226103384309628990) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 1153051259730493502) (lf 90117)) (node (lf 128104447402121) (lf 1008916280780783688) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 8855337975369133785142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 130849266171916) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454313395251101828) (lf 3490133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176731369614) (lf 900822189719748666) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1712209) (lf 8855365006862502707272) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 936839992696242214) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 92369916657704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 7527109338470707314718) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680007) (lf 134154580066420) (lf 680007) (lf 680007)) (node (lf 141303419347121) (lf 8560145024297365651492) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 106113677910161) (lf 105564660326464) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581121) (lf 8855364989270316662824) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 882806691161735176) (lf 14832804045) (lf 14832804045)) (node (lf 1711431637323710524) (lf 1153052358302613552) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335435) (lf 3211569) (lf 1153051262549065832) (lf 1335435)) (node (lf 8560118009301034107016) (lf 1080980471888609364) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 7600923351756606799930) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1071944681774759950) (lf 15503777959) (lf 15503777959))) (node (node (lf 147335430619140) (lf 3490145) (lf 147335430619140) (lf 147335430619140)) (node (lf 11879653521) (lf 954873081829687368) (lf 11879653521) (lf 11879653521)) (node (lf 132505178595533) (lf 954876378753957966) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 104465953980478) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 109960827043907) (lf 3691241495) (lf 3691241495)) (node (lf 12953526441) (lf 8265042151815214858270) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 639585914816921608) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 1044936279760633894) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 1153027620231053472) (lf 918836590108311610) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345375905) (lf 8781505937789120135176) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303419248833) (lf 130854232637500) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 86871083253790) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 8855364999165921312826) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 140749837549582) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113809185431687) (lf 3285391) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 1080987065535823968) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 936826794194632718) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040911055) (lf 1062957274937262148) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080595979) (lf 10939924600) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998078634) (lf 1080950780041494558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123159866671304) (lf 7674512142180183867400) (lf 123159866671304) (lf 123159866671304)) (node (lf 8121147507) (lf 1153035865225297962) (lf 8121147507) (lf 8121147507))) (node (node (lf 10847144904496058220550) (lf 918836583665713187) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115943859833552900) (lf 109962706485320) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 792711602964119564) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1099009163311087726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (node (lf 12819243151) (lf 112161729937484) (lf 12819243151) (lf 12819243151)) (node (lf 1695823) (lf 7822347334334842257472) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 6493992585651732906004) (lf 7315742795) (lf 7315742795))) (node (node (lf 97317584773257) (lf 3187075) (lf 97317584773257) (lf 97317584773257)) (node (lf 16443138213) (lf 900814494077878302) (lf 16443138213) (lf 16443138213)) (node (lf 1728659) (lf 950373881993625642) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 8560036937906308562980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14765211796) (lf 1008895937332641822) (lf 14765211796) (lf 14765211796)) (node (lf 12953575607) (lf 7822257249148155150376) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 747672308961034248) (lf 2056403) (lf 2056403)) (node (lf 1693419988130267224) (lf 8707718983484380266544) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 57727112241189) (lf 918839888039215168) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 7527109351664846848054) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 1071946878649925644) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 140751447654460) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1153049061109858372) (lf 155659)) (node (lf 101716168319113) (lf 954875282128011340) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 8855355989767643299894) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1071964470836232204) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 1008908580776837178) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 954873080219074632) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873069) (lf 936842191719497770) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1243039678052057092) (lf 13087637648) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802102669491) (lf 8855274911780210950174) (lf 135802102669491) (lf 135802102669491)) (node (lf 581655) (lf 127557509644348) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 8707800041680603316260) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100813457) (lf 116559776604244) (lf 15100813457) (lf 15100813457)) (node (lf 175926223011888) (lf 1008898683561574440) (lf 175926223011888) (lf 175926223011888)) (node (lf 778319) (lf 1071957875511640072) (lf 778319) (lf 778319)) (node (lf 17249001711) (lf 140749434224690) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1089541) (lf 3162419) (lf 1153055660864077932) (lf 1089541)) (node (lf 1342130965958639626) (lf 131954482544752) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7181279307) (lf 864793391090106426) (lf 7181279307) (lf 7181279307)) (node (lf 62129454243913) (lf 7231862345302922264590) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1207006482449645572) (lf 3228003) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16174686353) (lf 927853683088670796) (lf 16174686353) (lf 16174686353)) (node (lf 114912858284177) (lf 1080980466855444564) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503521126143666995278) (lf 129754721419372) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282224791) (lf 113259361976387) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 7822338308443889827870) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 74770817318920) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 1044926379994873894) (lf 2007157) (lf 2007157))) (node (node (lf 10773348921001831055364) (lf 927848737836482614) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 900825490133680192) (lf 581699) (lf 581699)) (node (lf 1153045214430625952) (lf 8707800026287440527368) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195139) (lf 1062953978012991550) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 864783497096069160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 8855446063959214129210) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 8560145012202737745934) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671480971) (lf 3457393) (lf 10671480971) (lf 10671480971)) (node (lf 11289920815357025861650) (lf 6715371534432717832222) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8855378520966094717072) (lf 114359947485264) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 1071971071261786192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 94568940027934) (lf 1269899) (lf 1269899)) (node (lf 4362575931) (lf 900814494748966952) (lf 4362575931) (lf 4362575931)) (node (lf 761883) (lf 1044923083607834632) (lf 761883) (lf 761883)) (node (lf 7986798647) (lf 936849889374634032) (lf 7986798647) (lf 7986798647))) (node (node (lf 11342766215) (lf 927843783054745658) (lf 11342766215) (lf 11342766215)) (node (lf 117111478853765) (lf 1080976072298594380) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 738671705165299724) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 1044939574134423612) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899020805) (lf 3440973) (lf 4899020805) (lf 4899020805)) (node (lf 11476983951) (lf 131952939237488) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 8265096213702441074752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 1062930883168141332) (lf 16040960235) (lf 16040960235))) (node (node (lf 792721505079378056) (lf 3416479) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16443187349) (lf 1080958479173025822) (lf 16443187349) (lf 16443187349)) (node (lf 102762089264516544363790356) (lf 1098994318964588586) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 7010555471708161441828) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777399830) (lf 819747494782369827) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581247) (lf 7822284270745919422504) (lf 1581247) (lf 1581247)) (node (lf 2056347) (lf 765686707470549000) (lf 2056347) (lf 2056347)) (node (lf 1007675) (lf 8560172052492199690288) (lf 1007675) (lf 1007675))) (node (node (lf 26940786647049) (lf 954870336271843392) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 8855274924974350483510) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 882802288551657484) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 140753058463804) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 8781695128555888640080) (lf 1204357)) (node (lf 128105521225897) (lf 1080976073842098252) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107668906181) (lf 8265096208204882935862) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 1071986461069115404) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 167133284139057) (lf 918839886764146752) (lf 167133284139057) (lf 167133284139057)) (node (lf 62127843418185) (lf 8855365009061525962828) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 936845490254381104) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295408773) (lf 102264245534755) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 7600923336363444011038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 17181597756) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 8781713118765142343716) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 11544060024) (lf 303139) (lf 303139)) (node (lf 141300197744801) (lf 900819992575541302) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517712) (lf 882780298319200264) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140754267586798) (lf 1153049059901898802) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 837756401773658142) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 8265042167208377647162) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 7674593210272011567118) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789794823) (lf 3228009) (lf 43432789794823) (lf 43432789794823)) (node (lf 106114751766673) (lf 112159850692684) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 116010825875464) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 114359947362364) (lf 16175194347) (lf 16175194347))) (node (node (lf 153933104447496) (lf 116557896908867) (lf 153933104447496) (lf 153933104447496)) (node (lf 34638576115755) (lf 7822347315643144585246) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 6051171642093026263048) (lf 8120967257) (lf 8120967257)) (node (lf 8121131109) (lf 1153035864956862502) (lf 8121131109) (lf 8121131109))) (node (node (lf 11342749829) (lf 1080971125167358006) (lf 11342749829) (lf 11342749829)) (node (lf 1663171) (lf 1008911881190768704) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 8781695088973470040072) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 1062963873617641552) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 129754184655012) (lf 954855489643642920) (lf 129754184655012) (lf 129754184655012)) (node (lf 130306155323589) (lf 7600959383852160712768) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 9002947934765865107470) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892837519) (lf 3252619) (lf 13892837519) (lf 13892837519)) (node (lf 12550824083) (lf 7527028273677414498334) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 950352991003951142) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 140753058922600) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627475) (lf 837759151492251678) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 94569275260968) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 828752500516749320) (lf 614427) (lf 614427)) (node (lf 2023607) (lf 140749837828144) (lf 2023607) (lf 2023607))) (node (node (lf 12282290311) (lf 954870335869190202) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 1008922876307046484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 114359947362316) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1044942872669356092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110510650499207) (lf 3457359) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040419471) (lf 900819990696493110) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 1008911877701107776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 1153051256911921172) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850312) (lf 3539325) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134152768077972) (lf 7379517371482252951582) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406084) (lf 116010826219570) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 8781442902787499622436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 720663361889681550) (lf 900827139132686376) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325111) (lf 7527172394363048755240) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 7010555456314998652936) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 8707800048277673082928) (lf 16846315707) (lf 16846315707))) (node (node (lf 97318121824421) (lf 1080969474624847936) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 7600923349557583544374) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 140749299908620) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 140753461166140) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1153052360450097232) (lf 1204359)) (node (lf 8560118009301034123428) (lf 113262784872526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 1008906380142968886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 7674512145478718750734) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 12953460909) (lf 1080969473349779520) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078771784) (lf 954875279242330188) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8855504637150434525356) (lf 936846589766008882) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 253975) (lf 105562780467235) (lf 253975) (lf 253975)) (node (lf 9076653868811560468630) (lf 864777997927317534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 1062957271447396420) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 792724797909237798) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 837769597188259894) (lf 1351843) (lf 1351843)) (node (lf 141300197630113) (lf 1080963977670688822) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890896033) (lf 1071931485487333384) (lf 123709890896033) (lf 123709890896033)) (node (lf 137455464202430) (lf 107764488110140) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 12550758539) (lf 927828394321231902) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162635) (lf 8265060181606887161914) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820840) (lf 9002803819577788989454) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 132504104607913) (lf 113259362320462) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085556881) (lf 14161477644) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974511) (lf 936853186835775550) (lf 1974511) (lf 1974511))) (node (node (lf 153937533648904) (lf 131952335257712) (lf 153937533648904) (lf 153937533648904)) (node (lf 94905178115550791936065562) (lf 8855392005370522796062) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 991321) (lf 7674485120582419595272) (lf 991321) (lf 991321)) (node (lf 16443662549) (lf 1062942977796046890) (lf 16443662549) (lf 16443662549))) (node (node (lf 8412490009117514285188) (lf 864793387533336634) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 927851485944463432) (lf 55531042054213) (lf 55531042054213)) (node (lf 942187) (lf 1153051256106614792) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 140753059119208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 16040468651) (lf 100067102031926) (lf 16040468651) (lf 16040468651)) (node (lf 1062963875027697860) (lf 900825486644019264) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080992019110232232) (lf 8781713106670514438158) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416606373) (lf 756691606870229022) (lf 12416606373) (lf 12416606373)) (node (lf 679955) (lf 116010826154026) (lf 679955) (lf 679955)) (node (lf 62129722499121) (lf 6494001601647080685604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10738679956) (lf 900827138461597726) (lf 10738679956) (lf 10738679956)) (node (lf 106115691405495) (lf 819747499211669544) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810635) (lf 8560027915313891016712) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583272) (lf 1071953475719888944) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8486322021408760414342) (lf 1080971125435793466) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 123156846018656) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 792723697592205324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244303) (lf 140750642249788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040583311) (lf 1008906381753581622) (lf 16040583311) (lf 16040583311)) (node (lf 936862535504150670) (lf 8855355999663247949896) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1941613) (lf 882795697656070180) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 13087211555) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 8855256897381701435422) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 127557510299752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 1044936279626416164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 855771350710796430) (lf 1080971124227833896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 7822338313941447966760) (lf 12819292319) (lf 12819292319)) (node (lf 761933) (lf 8781442887394336833544) (lf 761933) (lf 761933)) (node (lf 1711434936395595868) (lf 8781695110963702595632) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101716705222823) (lf 918844288233209928) (lf 101716705222823) (lf 101716705222823)) (node (lf 57730333745221) (lf 864791192066850870) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 107756703416332) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 8707908142365311565886) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1153055657777070142) (lf 155653)) (node (lf 101716705222821) (lf 1080973874818842696) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527523827993837576) (lf 900819989085880374) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 17180360716) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812293645844612) (lf 3539285) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176731336846) (lf 918836588229263418) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523156041) (lf 927851482454802504) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194637) (lf 801734202898137130) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 107213659177000) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 7600896314765679738910) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974931) (lf 17181597880) (lf 974931) (lf 974931)) (node (lf 132507057660081) (lf 7674728330355460833316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 123705863954577) (lf 105564659540032) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356260913) (lf 8265096200508301541416) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810645) (lf 936849886690279432) (lf 1810645) (lf 1810645)) (node (lf 17249034487) (lf 1153055656837546032) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 1597579) (lf 3244337) (lf 1153052362060709992) (lf 1597579)) (node (lf 1400875) (lf 116561319755860) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 7822284280641524072506) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 140748226936846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1207006482449645572) (lf 3514795) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16174686377) (lf 1008916277358231624) (lf 16174686377) (lf 16174686377)) (node (lf 114912858316945) (lf 1008919574282502222) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856929871) (lf 107764488863812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546515) (lf 109964250185800) (lf 10671546515) (lf 10671546515)) (node (lf 105565532897448) (lf 8855337962174994251806) (lf 105565532897448) (lf 105565532897448)) (node (lf 1108004269683425430) (lf 738665108095467528) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16443662515) (lf 1062950678270148646) (lf 16443662515) (lf 16443662515))) (node (node (lf 55528088969221) (lf 900819991971561526) (lf 55528088969221) (lf 55528088969221)) (node (lf 1153027619828400288) (lf 954865387127341114) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214430691536) (lf 7674728314962298044424) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 141303352131776) (lf 134152767569980) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 94569275457576) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 8265096210403906191418) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 1044913185855340558) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671497359) (lf 3342703) (lf 10671497359) (lf 10671497359)) (node (lf 11289668611578869858322) (lf 123154966970464) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353681) (lf 950352989795991572) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958119) (lf 140750643003460) (lf 1958119) (lf 1958119))) (node (node (lf 3959676955) (lf 9664659523) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078618) (lf 819749701456150568) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778333) (lf 792721504474628104) (lf 778333) (lf 778333)) (node (lf 8121147495) (lf 1153049059365027882) (lf 8121147495) (lf 8121147495))) (node (node (lf 88859811120682653817520134) (lf 918836589504331834) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 927853684967718988) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 78069352218636) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 140753461772398) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583345) (lf 113261241565262) (lf 16040583345) (lf 16040583345)) (node (lf 44535523139599) (lf 8265069192104676802624) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315742763) (lf 7231862348601457147924) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817673) (lf 3219847) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443138197) (lf 918828892587393054) (lf 16443138197) (lf 16443138197)) (node (lf 1744981) (lf 1044951123436044330) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 6567833613938326896676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14765260948) (lf 1008913529518686238) (lf 14765260948) (lf 14765260948)) (node (lf 106115691372703) (lf 8264979106917989695528) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728667) (lf 7674593206973476683784) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 8781505959779352690736) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663433) (lf 918841539252813888) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 7600896327959819272246) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 792724797103849484) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 1062977062656868412) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 954875284275494988) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 918834387595395126) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1071971067906097164) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 167130062790696) (lf 1080966174814896186) (lf 167130062790696) (lf 167130062790696)) (node (lf 62127843434569) (lf 8855446071655795523656) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 1098971778305130538) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220755) (lf 100066498052150) (lf 1220755) (lf 1220755)) (node (lf 105015777091751) (lf 837756400163045406) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 129749620514876) (lf 974871) (lf 974871)) (node (lf 141303419117745) (lf 8781587017975575740452) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15101075617) (lf 116561320181844) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389089) (lf 1080956277599633448) (lf 106115691389089) (lf 106115691389089)) (node (lf 778271) (lf 1098979473275912200) (lf 778271) (lf 778271)) (node (lf 17249001663) (lf 8707718984583891894322) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 872488965) (lf 3195187) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 756691608480841758) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167996939) (lf 7527172404258653405242) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755017) (lf 7674584203072756809742) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 147339658502148) (lf 3309923) (lf 147339658502148) (lf 147339658502148)) (node (lf 106114751766697) (lf 954875280852942924) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353743) (lf 1080987063925211232) (lf 132506252353743) (lf 132506252353743)) (node (lf 1648379043718709326) (lf 134152767930484) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 12282159239) (lf 113262785069134) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399003) (lf 8265060166213724373022) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901717) (lf 882780298318807048) (lf 8120901717) (lf 8120901717)) (node (lf 8121131123) (lf 1062940778772791334) (lf 8121131123) (lf 8121131123))) (node (node (lf 10773348921001831055364) (lf 954870335600754742) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 614467) (lf 918839888643194944) (lf 614467) (lf 614467)) (node (lf 1153045214162190496) (lf 8781587002582412951560) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3219847) (lf 1062957276547874884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882795696851320965) (lf 3473729) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1062946280693907620) (lf 900812294115098664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947084) (lf 1008908579166224442) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 7674728318260832927758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892706443) (lf 3482023) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 6862945487022662680606) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966672) (lf 17181179987) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 1098992669026058320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1532059) (lf 107213927727134) (lf 1532059) (lf 1532059)) (node (lf 173727132655674) (lf 954857690277511208) (lf 173727132655674) (lf 173727132655674)) (node (lf 680011) (lf 140748226887688) (lf 680011) (lf 680011)) (node (lf 2023667) (lf 1044936280431722544) (lf 2023667) (lf 2023667))) (node (node (lf 15503532199) (lf 927848738104918074) (lf 15503532199) (lf 15503532199)) (node (lf 125908377247941) (lf 112161729740876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 882786895388639244) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 1062953972912341052) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4899282953) (lf 3457357) (lf 4899282953) (lf 4899282953)) (node (lf 16040419495) (lf 11543904376) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 8855392024062220468288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 140747420958740) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155233928) (lf 3441021) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443023509) (lf 94568604172318) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 140751649718314) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 7231916400593078714404) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777399822) (lf 878301994170105896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 1126020867216195738) (lf 7674611221371986198536) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2056435) (lf 8707746005082144538672) (lf 2056435) (lf 2056435))) (node (node (lf 57727649128485) (lf 1008911880586788928) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503777927) (lf 837769594302578742) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 936845484885409804) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 1071986461069115452) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1153049061915164752) (lf 1335429)) (node (lf 128104984289417) (lf 112163273244748) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502109321) (lf 8855392018564662329398) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 140753326931980) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3440987) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154984) (lf 927847086018904128) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192781) (lf 927853681478058060) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 140749300826160) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1745045) (lf 102265521307706) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651925142) (lf 7822284265248361283614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 17180647484) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 1153051257985663012) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 319523) (lf 11543707715) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 918834391085056054) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348696) (lf 936823494652952584) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140754267586750) (lf 1153051258925187122) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 864777999537930270) (lf 15772000427) (lf 15772000427)) (node (lf 13893197963) (lf 8855337977568157040698) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 7231916388498450808846) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1215988393071165446) (lf 3309929) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 132504104607917) (lf 954876380364570702) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 116007604027400) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 127554087092284) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056275651919880) (lf 116561319952468) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 34638576050203) (lf 8265069173412979130398) (lf 34638576050203) (lf 34638576050203)) (node (lf 794713) (lf 6124958618387998687240) (lf 794713) (lf 794713)) (node (lf 8121131093) (lf 8707664936990316838954) (lf 8121131093) (lf 8121131093))) (node (node (lf 15369314469) (lf 107214598504502) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 1080969475228827712) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 9003056017858387312648) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 1098992670636671056) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (node (lf 11879669927) (lf 1008898685172187176) (lf 11879669927) (lf 11879669927)) (node (lf 130306960629957) (lf 7822320312737077985344) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461608) (lf 1153035863346249742) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7600770206283894702214) (lf 3375481) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308986035) (lf 7822176178857304195102) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 116010826121254) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 1099008062188847212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550627467) (lf 878304192522305566) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 6863008542915004121128) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 738665109706276872) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 936845484885508144) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503646887) (lf 1008908582051905594) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 1080980470345105492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 130852622024716) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 1062957271447273532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261111943) (lf 3490127) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819161231) (lf 918834389206007862) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967695) (lf 1080969471739166784) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 1153055654958497812) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845490254913672) (lf 3383707) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 134152365310100) (lf 7527091324072197799966) (lf 134152365310100) (lf 134152365310100)) (node (lf 8117540287063797563540) (lf 1044932977064828978) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363537) (lf 9002803831672416895012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 855771900802187414) (lf 927848736896958504) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325087) (lf 8265042157312772997160) (lf 12819325087) (lf 12819325087)) (node (lf 794717) (lf 7231916385199915925512) (lf 794717) (lf 794717)) (node (lf 16846250171) (lf 8781587024572645507120) (lf 16846250171) (lf 16846250171))) (node (node (lf 101716168335525) (lf 1080971125838446656) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 7822284278442500816950) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 12348522508) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 140753863868476) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1153055658985029712) (lf 1335431)) (node (lf 8560081976655523119240) (lf 1008922875703066708) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 1080963974181027894) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 738678309348737038) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 105562780926016) (lf 11879686289) (lf 11879686289)) (node (lf 12396716473473078755400) (lf 1008918474770874444) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080994218401956012) (lf 1044932980823097394) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 188423) (lf 105564056191040) (lf 188423) (lf 188423)) (node (lf 12953526455) (lf 7527172388865490616350) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 1062963868517163088) (lf 1728663) (lf 1728663)) (node (lf 7986913395) (lf 7674638259462424887334) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 837769590745808950) (lf 1368227) (lf 1368227)) (node (lf 869299194036617376) (lf 100067101835318) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345441489) (lf 140746615652360) (lf 141302345441489) (lf 141302345441489)) (node (lf 17248952545) (lf 114361557975100) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 15772115115) (lf 954849992085504030) (lf 15772115115) (lf 15772115115)) (node (lf 59928551710789) (lf 8855355991966666555450) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 1153018271159943182) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113809185431691) (lf 3309933) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030800529) (lf 1008922874427998292) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178579089) (lf 950352989393338382) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194319) (lf 1098982773421408318) (lf 16175194319) (lf 16175194319))) (node (node (lf 153937533632520) (lf 131951059927107) (lf 153937533632520) (lf 153937533632520)) (node (lf 105015911276715) (lf 954849990474891294) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 8781289765007005958152) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 140748897353770) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 954873083708735560) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 1153055654153191432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1071986466035187820) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 12819243175) (lf 102266125287482) (lf 12819243175) (lf 12819243175)) (node (lf 1062970472298815690) (lf 7822338327135587500096) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080992018976014504) (lf 936836693356052500) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 97317584773263) (lf 3473785) (lf 97317584773263) (lf 97317584773263)) (node (lf 12416606357) (lf 819749700785061918) (lf 12416606357) (lf 12416606357)) (node (lf 1745107) (lf 116009885728810) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 747687702123823140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120957017735316) (lf 918841536971112478) (lf 120957017735316) (lf 120957017735316)) (node (lf 12953575611) (lf 7084387486198430908456) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 8781388844198808289288) (lf 2056413) (lf 2056413)) (node (lf 1693419988264583256) (lf 140749300006960) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1384489) (lf 102262634995770) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 131952939040880) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 882795691481792524) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 1044949469739221052) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261177481) (lf 3391829) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780697633505422) (lf 1080963975791640630) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1071971074416656526) (lf 918844283200045128) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584194667) (lf 936838893184614436) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403094675) (lf 89620802043934) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 819742001653530654) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778329) (lf 129754720993363) (lf 778329) (lf 778329)) (node (lf 132507057856721) (lf 1044925280483246116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805829777) (lf 107213658980392) (lf 10805829777) (lf 10805829777)) (node (lf 1564855) (lf 8265060171711282511912) (lf 1564855) (lf 1564855)) (node (lf 15101305045) (lf 7674647250169005228040) (lf 15101305045) (lf 15101305045)) (node (lf 1711434936395595836) (lf 1153049059767681072) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 128104984289447) (lf 927851485340483656) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 7600959378354602573878) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 114354578489356) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8781695118660283990078) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 8781587035567761784900) (lf 90119)) (node (lf 97318121808009) (lf 109962102505544) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 7822338321638029361206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1044939574134423564) (lf 1892455) (lf 1892455))) (node (node (lf 900812294115631238) (lf 3359063) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176328683662) (lf 927843787484020794) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412365) (lf 8265096218100487585864) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 93469226270762) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5704425491) (lf 11544060048) (lf 5704425491) (lf 5704425491)) (node (lf 101717107957927) (lf 7822257243650597011486) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 116011630624828) (lf 679959) (lf 679959)) (node (lf 141303419314385) (lf 8781532974780047196196) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 123708011454623) (lf 107215270019136) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028284) (lf 8855392010868080934952) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810637) (lf 1044936277747367944) (lf 1810637) (lf 1810637)) (node (lf 17249034479) (lf 1062950679075455026) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1153055660595642472) (lf 1597587)) (node (lf 1342104577679573002) (lf 1080987068958376032) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1663051) (lf 8265006138411358617658) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 6125057700878335901710) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482449645572) (lf 3539297) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12953460881) (lf 1080973871396290632) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573321) (lf 8855446078252865290324) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856897103) (lf 114361558630480) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282159251) (lf 112159850332227) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 900806794946347038) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 792708304429219848) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 140749837746214) (lf 16577880243) (lf 16577880243))) (node (node (lf 1315073083908046852) (lf 900827140072210486) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1597507) (lf 1008908582655885370) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 8560172030501967134728) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162371) (lf 17181376572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 819747500822282280) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 8855392020763685584954) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 1062927584633257998) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124972175) (lf 3375473) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920815357227327522) (lf 131951059992688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8855446076609906966728) (lf 116009886548010) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1958095) (lf 1044949473497514064) (lf 1958095) (lf 1958095))) (node (node (lf 1302683) (lf 13087408248) (lf 1302683) (lf 1302683)) (node (lf 1126004372998013082) (lf 837764099965665320) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 101165808287752) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 1153055656434892842) (lf 8121147447) (lf 8121147447))) (node (node (lf 10847144912192639614982) (lf 918836583665786938) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 954875282731991116) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 936826793187459084) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 140753864425588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 16040468623) (lf 116559776448596) (lf 16040468623) (lf 16040468623)) (node (lf 61028331806735) (lf 8855365002464456196160) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 936849887495585812) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559497) (lf 3375485) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416491669) (lf 954857689606422558) (lf 12416491669) (lf 12416491669)) (node (lf 64327135043605) (lf 1062965521945559082) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 828759099465662500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 1080971123556745246) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 8855274917277769089064) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 8560036922513145774088) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 1153025970023153712) (lf 1007731) (lf 1007731))) (node (node (lf 57727649128487) (lf 927848738507571264) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 7822257256844736544822) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 91263491948556) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1071984262045827132) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1153055658179723332) (lf 1106053)) (node (lf 128104447385737) (lf 1008918479804039244) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 7822347328837284118582) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 140751447654412) (lf 7047274535) (lf 7047274535))) (node (node (lf 1812045835) (lf 3539287) (lf 1812045835) (lf 1812045835)) (node (lf 1369155863667154984) (lf 102264246042682) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192783) (lf 1008916275747618888) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 101166882226224) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408787) (lf 100065222352950) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 7379562407478526738462) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038938879508502) (lf 129749620613180) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014928) (lf 1153035864822644772) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 123708011454609) (lf 123156846370912) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744825) (lf 837769597792239670) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 140749837500424) (lf 1843297) (lf 1843297)) (node (lf 17248936127) (lf 8560226096787239862322) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 94568604368926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7181295691) (lf 7600959380553625829434) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642341) (lf 8781388847497343172622) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 97318390276241) (lf 1008918476381487180) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573265) (lf 116009886015530) (lf 123709085573265) (lf 123709085573265)) (node (lf 1648379043718676558) (lf 17181376672) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 819742003734659206) (lf 116557896908835) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064487979) (lf 8855355976573503766558) (lf 33539064487979) (lf 33539064487979)) (node (lf 729173) (lf 936823494652559368) (lf 729173) (lf 729173)) (node (lf 66528306159701) (lf 140748628918310) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1315106069256880132) (lf 1008913531129298998) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1614019) (lf 927847087897952320) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 140750643200068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 129754184655018) (lf 918826692624613416) (lf 129754184655018) (lf 129754184655018)) (node (lf 130305886871749) (lf 1080966173204283450) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 8781532962685419290638) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 3506545) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 7084306415907579953182) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906933904) (lf 950352990869733412) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 140751448309840) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579275) (lf 819744752982736926) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1008900885806055464) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 6125057697579801018376) (lf 679963) (lf 679963)) (node (lf 16577880247) (lf 1062950678941237296) (lf 16577880247) (lf 16577880247))) (node (node (lf 100616656707719) (lf 954865381221548067) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 954876382243618894) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 90170691190796) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 140750239547452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3359055) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819193999) (lf 837769595913191478) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 954868682172563520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 8781587009179482718228) (lf 15906726091) (lf 15906726091))) (node (node (lf 936845489248256136) (lf 3473789) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101167016476820) (lf 6863008537417445982238) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762974708232082422267924) (lf 116010826203184) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363561) (lf 7674638258362913259556) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777367054) (lf 878304193193394216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325111) (lf 8855301938875533361192) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 828759097586614280) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 1153029268558086192) (lf 2056427) (lf 2056427))) (node (node (lf 57727112224777) (lf 1008913531800387648) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1062946276330831884) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 1099008059235991612) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 8781713142954398154832) (lf 1597573)) (node (lf 128105521160329) (lf 954876383787122766) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 954863184614424630) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 140753863868428) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3490139) (lf 5033287691) (lf 5033287691)) (node (lf 1369155863667154984) (lf 954868683783176256) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192777) (lf 8265096220299510841420) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152652) (lf 97867272781874) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14295408773) (lf 102264245608506) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 1044939574134595646) (lf 1777815) (lf 1777815)) (node (lf 9445818464106941382832) (lf 1153055656032239652) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 352291) (lf 13087637624) (lf 352291) (lf 352291)) (node (lf 141300197695665) (lf 954863188104085558) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457315920) (lf 1044909887320457224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140754267521214) (lf 1153055656971763762) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 900806796556959774) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 900822188109135930) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 7674638246268285353998) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014781350232070) (lf 3342697) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 132503030833297) (lf 1008919575893114958) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724066449) (lf 950373879711924232) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194343) (lf 129753110380604) (lf 16175194343) (lf 16175194343))) (node (node (lf 153937533648916) (lf 123154966773827) (lf 153937533648916) (lf 153937533648916)) (node (lf 94905178124558541550665754) (lf 8855364983772758523934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 6493893499862860808200) (lf 8120901705) (lf 8120901705)) (node (lf 7852564565) (lf 1044936280029069354) (lf 7852564565) (lf 7852564565))) (node (node (lf 11611185285) (lf 864793387331960867) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 105564659974208) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1153049057083326472) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 140751448506448) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 12819243179) (lf 1080956279210246184) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898132676) (lf 8265042170506912530496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 8781695092272004923406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520417992841) (lf 3408249) (lf 88520417992841) (lf 88520417992841)) (node (lf 16308920467) (lf 8264898036627138740254) (lf 16308920467) (lf 16308920467)) (node (lf 680003) (lf 950356289807319082) (lf 680003) (lf 680003)) (node (lf 62129722695761) (lf 140753327358060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805797013) (lf 864780749256523806) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148511) (lf 7084369471799921393704) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 7231862342004387381256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440393833) (lf 1044931877553012784) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15503515783) (lf 1008913531397734458) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 116559776251988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 17181179916) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 1071964470836232252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92918464454789) (lf 3211601) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583335) (lf 927841588460765238) (lf 16040583335) (lf 16040583335)) (node (lf 131405532717199) (lf 7600977402648716738632) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 747687708834709540) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 10939924547) (lf 1204243) (lf 1204243)) (node (lf 134152767963284) (lf 7822239229252087496734) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002018649834406036) (lf 14161477692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363505) (lf 1153018272636338212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 855771900802187406) (lf 954870334661230632) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564859) (lf 8855337967672552390696) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749)) (node (lf 7852630077) (lf 1153035865627951152) (lf 7852630077) (lf 7852630077))) (node (node (lf 92919941079177) (lf 105564055994432) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 8265006136212335362102) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 129754720993292) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 8560172060188781084734) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 8781713156148537688168) (lf 1597575)) (node (lf 8560118005452542083208) (lf 1008922877850550356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 7379562422871689527354) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 792721504877281294) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 16174686381) (lf 918844284810657864) (lf 16174686381) (lf 16174686381)) (node (lf 114912858317001) (lf 1080976068808933452) (lf 114912858317001) (lf 114912858317001)) (node (lf 1067481769849749676) (lf 140749435043890) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 450583) (lf 105562780491840) (lf 450583) (lf 450583)) (node (lf 12416639145) (lf 7600959365160463040542) (lf 12416639145) (lf 12416639145)) (node (lf 2023623) (lf 140753327775852) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 8560081975002093977638) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400995) (lf 878304194132918326) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119024) (lf 864793394579767354) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709622460577) (lf 7674701293364533772296) (lf 123709622460577) (lf 123709622460577)) (node (lf 17248952513) (lf 127555697705020) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630814725) (lf 3195197) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 1008893187614048286) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 918836586618650682) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 7674647253467540111374) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607889) (lf 1080980468466057300) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 116010825924622) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943823) (lf 140750240350270) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269787) (lf 131954482741360) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 8855446048566051340318) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 1152999579059339272) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615636) (lf 8707718980185845383210) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10846928731713944436742) (lf 900822190994817082) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681079912863791333380) (lf 1008916279237279816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 738668406630367244) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1099008063799459948) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (node (lf 11879637135) (lf 105564660170816) (lf 11879637135) (lf 11879637135)) (node (lf 1062970472097464516) (lf 8265060184905422045248) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1925227) (lf 1062937482922655764) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817679) (lf 3506553) (lf 114909770817679) (lf 114909770817679)) (node (lf 16443187379) (lf 837764099294576670) (lf 16443187379) (lf 16443187379)) (node (lf 1728707) (lf 950363986388828202) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 7231871364596804927524) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120957017735316) (lf 927848736225869854) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691405471) (lf 7379535391378320605224) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 6494001586253917896712) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164312) (lf 7231979457584931782704) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 26940786663461) (lf 107214866939962) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528711) (lf 7084387493895012302902) (lf 4899528711) (lf 4899528711)) (node (lf 7315726437) (lf 936838887815544844) (lf 7315726437) (lf 7315726437)) (node (lf 3326223) (lf 1062963868517138492) (lf 3326223) (lf 3326223)))) (node (node (node (lf 756683911430455428) (lf 3424597) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176731369638) (lf 100065222787126) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1071971074416623758) (lf 7822347338732888768584) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129722712141) (lf 1071946882005975076) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013707411) (lf 86871082819614) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 7084387480700872769566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974937) (lf 129756533555308) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 1062939679261163556) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12953329823) (lf 107214598930486) (lf 12953329823) (lf 12953329823)) (node (lf 12819292319) (lf 8855355982071061905448) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 101164197052424) (lf 15101305037) (lf 15101305037)) (node (lf 1711434936395464764) (lf 8781713125362212110384) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 101716168335497) (lf 927851487487967304) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 7822320307239519846454) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 127550328635404) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 1153049060707205182) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p33722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35940d081551ab2064c40482dd05be350c6ca8daf067a42e46b690ef0656367c6d8878f21c736b4308866721c542e66ca90cf02aa35640c98d771b2a00ec0d3880111a61f443ff88e5104634bc8788d3b013608fc85c825304e6367c6d683850c220a3c0e186d3000e36a42f990e4a17305546ac803b217243c604680a2867b05546ac81931aee350c01d81a71002234c4208d65064e43bc19e8d6ca1df20544048229044e16d4876c00703850cf6193833d1b3e0e141a650eb8eee3652874c193044d43960aa8d59007609bc6cf8d2f1b2a0e14055828f087242063648696921314fc29248b38dce195a41ec1930bca06ba415c0490ce91eb641281c191a622ca0aac82b038207d46c2415382aa054c01441c19b0a0b6c0e047a9832e0cac1c2883c838335f46b2882b03ba24246b68197210236141068da90c1e439440b87ad1016070417d8d9f20e234ec40a87a9104235dc13d8dad0da60a42872cd65105636141068da90c1e24246b681dd21ca439e1978d94a1cb065c11482270b76001c00581c308c20b2a871c197101220540e180070455438647287cea1bf23d446a50dd90321ec483850db8cce36b23d3c7a7001924264848d84a1af054c1a2490985d236546d78909219f19c484149099b2a433c16d8d7d0652367c1738d4301f220ac0d88327041a36a40fa8d650c1e06540ee9081033608fc869826f0116202c69d80ef1a5e1eb402b8909006a1eae3d5800ca19f435c86750d98bfe1a6286bd0d7105607d46b2819505d20b9c6d78d430e3e03e416550d7905607740fa8d65041a36a4307882d0f5a202c869c1950382070c17d80571b3e42e61378d3a852b1d5414a508d875217b427383c2a0e71154227856c905742e46d78d8521a642340238d43217236bc0258da509ce365401580111b0a06dc16d8d7d033203e408587e10f5220ac165832f20e635b286ac8e310551fc609d87c18f821fc2869c71f219f0b6c6be508da11a433a853c56708b942368468d431b0a365485c8daf033617fc0dd824505b635b46be8197065e1c7c07c82cb214e434641788d31031433e6ca90b9210636ba866c0350145432e30e8654a19320543d49076a18f0ebc1ec50c58eda1ca2861c6170cad430630b865491a3230c46850bf84ee367a85ec7cf2177239441150739a5e36948408d7703360c9c194823f1b3e19c41378dab08b641ca85cc2e91b0941de3e680a2917f41dc11547bb8f7622fa85bc8e3101141ce2249072a16b070c02b8d3aa16710e405547b18f622032457c5bd0f7622ba858c665045142be34b866d215b19bc2b647559012238c41041d98bb600a40ec85db00521d54855c12d063142a64108290a14f34bc852c091044d428e40590a191ca205a162c0f905891ed63da8830907b02441a68227211620f284fc7031b61427684587cca1370ebc025860507a942661318d3a8fcb0ebc025860507ad1ee63dc87e4a117238c40a5081a11642046c2446190162394416445b88c2156c22d508fa0ae058a845d08b1b4a18141238dab1b2a34bc1208d6d036e19948468d43211e35f417187771b5d425e0559095917a1f4e44c87d2a12714fc848c58509ed423e01a83af0122065c19780f9045a20543d487cd0fc202ac085843909ca0f62846c2e71b09422e69782411ada02441238dab0cca065c6ca85e9089200e48458d7d065e08b483bc8150f5241da845c03907520b841718d431b5e139c05583c3210f1f4442cc8d310b14206102907f1b4a421c01580471a860b6c1748d7d1b5e36540cc80f90e3e139c08590810fc1422604880aaa10f08140cd81bb05d217fc6d790859b2a420e3bb8daaa1031ea441582cb065e0ca46b682571b3d41fe0cd804b0c0a06ea83ec8bb20f7234c40050798bd600ec0d750778f9a02aa455c7b1115616f283ac687102a238c45c5073851203bc53146a18afa14f42d3469d8d3a17043505071832e015c0e1506f91ea1fca836c56908b12aae8368aab0926121455c506d95562a9c2448aa095572aac558848d153d41ae029860f03852e365a9863717852e1e5c68735170d41a60db811105ed419e0a59065813e15b2831c7250bea1cfa592c3890f7f236446d884a8b3f16842cf87930ace11e232ec65d15a22c9c31a8b248f7b237446f87bd0f7e21943f784070a1604e2830c8dd20bf23344324adb8a8213042d34ad9817e104a32ec65d15b618cc56c465d8c6e18e45a1465b8cba16fc32d505d89ba14f42924d5b83ce077c6ad505b894210c423d4413828e05ca205c4130816149282cd0590dba1b6c7dc50599e9a1b5c7a747738eea1dcc2ed4425829e00a220fc4250a26107a33ac3af09e218041ec46738cea19cc2b650578292052c0145055913a190e475887c8c83190c2d78640a0a723ac44e421f8336067410f48758f7e21d2828c3e30862127c23d504f84620d1a826c4a720970f8c23f504987c6129c23d50478ee21e5a822c4b30afe1692821c7530ee21e6c43bc273068d215e3f988f50fcd0d0e42b88e510ed0d061a1856b068141062fa8652a07f05440ba503d8a761d7281dc3552069151636886cd1fc913f626a84fd0a8a13b281cc5890a5215c42ca5037828e05d281ac12302d540ce6d68dab0d9e35da818c5350b2140be0cb832b045140b60c981aa9a5b40b401b80311a5940b66ee802d1aad) (ReplayFast.packedGroup 6 0x234c13a45bb834a367c0048d7d066605546ac85b7032608a213ac5b3032609d2143c1a50b7605546ac85b7020217946d485eb1b5602bc45882868b7716dc08085af034a367c0048d7d02aa35640c9825b04c2099c6b68d651a760ccc17d8057012a071c851822e8b6f06946cf80091afa05546ac81930b6a167c6b282fb0b6e36b412d82671ada34ec1998057012a071c40588e5102e089a2dbc0091afa06946cf81af02aa35640c9859f1aca16d40048d7d034a367c17d86671ada096469d8057038e202c472882d0b760b1a2cfc25504c2436c6b64101834a367c0048d7d02aa35640c981010b3e0bec6b28d8504aa098412f8d6d1b5a34ec1998609012a36a411788191162234c6d588010ce9167e30381a51b3e00246be81551ab2064c2cf8dad04b609841338d6d1aca34ec199860f00ae02546d4822f0bea1bcc40c88d3101a06fc0ee86548b3f16dc0d28d9f001235f40aa8d59032618446b2825504be35b469d8333012a08bc40c88d304eb20bc16341af86523652002c005035d08b60c98333216104068728d95001235f40aa8d59034a367c1948193035e1ff44718809102a08a41168d6d1aca096417d81011a75095e0e38007045d069612b81a51ad9095e2cf81551ab2095c1348d7703be35920d2c59f02aa35640c981a511a620643938d7703be359413b82750e5d19d60aa8d59032622fa0d2c1a5100219d245fc2eb20f2350a33ac1551ab2064c87281ae834b20bc0048d7d02aa35640c985b3034a350c07c90e7059506960aa8d590bde36bc2f88da50b3e06942d88193009219d421c8d2f012222fa2cfc1551ab2064c2cf8d6504d209dc13a8d6d1b5a34ec33f881911a620041e1485b8326200440681ab000206fa2cfc85b1ada05546ac83c30b3e1ff469d88e304f6438a42dc0091afa09c46d6861121a632dc404400980123612393c26521b605546ac819304c6216a116c255045a35b2187c1a10e4e0c3c85f81da996f238c3fe83c291631bfc2f9861d03fa195242dc33d1a751cbe6d68d3b0cff199c19e43c382aa35640c983c28b3f015c0c9859f038616bc2da81a900c60cf22cfc1931012202c47188e50ffa205c0d485b106790f0e87281a6867f144c28a859e867b0254115422d82aa35640c9822c861316d40e341ad875211241e14009801236ac16f90eb1b5d018e84587fc80130024031814d035908b68178309044d018e004832700c605546ac8193067e35b416e82df1a8636bc01d85ef035e1ff447188151a5e08b411341ad80c605546ac8cb7035a10e48398da51a5e17c401f822d06790f6644c885a867b05546ac8193015642e43e8422d812202346b682591a7506b6004832700c606b412183471ada34bc1ec81551ab200dc0c9881911a6200416f833c835b08b4338806302aa35640c9825504b609646b28dad1a76184402b909f0d3617742fe85f31b4a36a401f81e3035a070c31fd0b70ff90f660aa8d590326099486d8228867b36bc2f781ae8617064c0d7422d9ada34bc0aa8d5900120c9c0318193006e024434e86ff0dda36a46d685e50cce43cc1164309812a36b41338d3a8203015c0e34009a10605546ac819305be36bc2f782dd1a8600ec0d788051132216c40188c30fc6200446987d10ffa238c40a8d9500c6068465b8d2f00121cbc6b2867f03c636a419e830905b2004c01380f70202042c27284e71b4a0c2c2fb83d7081618642ed430b8b8218fc21c83d8861305546ac82df1b5e17bc16e8d43007632dc184830b0cb60fbc20590f68e5f018c130825d04aa36b46cf902f1ad919fe16e8d4302aa35640c982df1b5e17bc01d81af0ffa238c40480630cfe1cbc308825b1b591cbe0aa8d590326096485a467f9a5e20544048d9502aa35640c98d6d012208ac87785b5065641c484c8d9e8c7f02ac04890cf1ad9002616e8d43210605546ac819305be36bc2f7803b035e200c46187e300c606840ee821303f60c7c6d48d6505b2004c01380f70216139c6d284e50c1e05546ac81930bde00ec0d7880111a61f443ff88e511621ff447188090cfe02ac21c83d907a617f41f78dab0c7e18f439780088cff05546ac819321d900260aa8d59032600ec0d7880111a6183c3e887fd11c622a440490f90012001c2de867f015543e630781551ab2064c0e1508380c60b746a18d9505be420c6d7508587ce00a2841c5d10b8605546ac81930bde00ec0d7880111a61f443bb8db11b561c0c34b86990872090c69790891ad90cf637f908280c706840aa8d59032632dc6bb833d03ba077c0f68d651b520c1c30e81db0036018c84282d905ba0b7c2e187271a8636bc01d85ef035e201432c889907de102c42d90f79b4a43d61d484e7078142166bb81551ab20cf40ef8d6503ba0c1c0d081ed1b5218740ed80611a76007c19382d505ba0b7c6a18daf007617bc87a8d6d047a176c2f99084a1eb064c04a822721e7206485cc8d3100206ba19ec33d217235dc19e826d04d236b46cf8d9521e61b2481986d31b5217cc865c201219543a604a90e8a17f006c16c50b99ada365485c87fd11c6205485f80951a7609e413a8dad1b3e40be333902ea1e742e41c290bb8ffe42ec14750bf82aa35640c9822b21d2199c19590bf1b590cf619e88e30ffa42e60aa8d5921720b7c6d750e582aa356401b8d2ea173064c2f781a8867b)) (q (ReplayFast.packedGroup 6 0x23ac46b4313859a0d0412a83118622148c18947f38cea1fcc18e836722620e728afc14d22af0b34841c77106892d3626a873509d92b261a583868fe72d4c29d90831592046c5a49157168e32dc3f988f50fce04dc0828b4d02c945761b98274a2b704148acc14d02bd455e5a69151829a0582841c6750256420c81b514f82d61c9c1c4508386fe19d25a6cb490cea2d4c2ae855f0ade16042c28b4f169a40e439a889d11d623a484c9083168d45163d1913ca2831b2c3bd5093a0ae05725a2c64311ad20562c485330aea205233ac67521722d1281ac4dd21252d165a291511592048c33a9035169e16048a2815f0f4245028a2cb4516a614ec3a38105228a453609b8155207940d68a88ac90b1a2d4c5a287470a6615d42ca889b114623d445287f311be45348a7858d168a04fc0a69034a2ab0dac1ce51518cea05fc8a88b4f22a7160488687a10a2e16a28a8c1470cea05fc5a98b450e8e162429985750b2a228c45288df229a453e0af9145207945365a985330b1215d42ca88a3114a237c5a287470b0a2d348a5c7352079452626a83b709d120d647a8834a28f235c3ae514596a61cd408a8b4ca2871b0475451418cea2d140a68b4706ae3afe1b58ebea1e70bac0af50e58a2e4432443c8f5110e143a754c74d0ea2176a33ac6751b5e3aa26b2c3551aca43ca848c2c306013aa65a28b530e8e2d3c2c48533064a047c2ba85951146227c45288db11be1fac81e81370e561cd40828b4d09ba161427d907f05ed2d4626e909096971cac3ae4a4591b64502429c4bf0a82169233ac3251d5e19d42c0879d16a62d445228adb1696196c3198ea88ceb2d145a98b49064a214c56486750a760d54091858d169e444c8728386a283227c2ca4d658fe60d2c6b2513b86ee0d12429cb4516920c9489d8b4706a20e04751485190a621426d2c8a306963692439c8cd10e544fe25e845ca06b2d1c1ab9034a27b13142d5513b86f205440bb80c5148944e631986851fc944de29b91358c661d82899c181225544c61538a44a25f0d6c1ce4365828e0d922c8c531092e1642896c61d0cad445e88b8ac8a25704ac1bd9036a253032c0145127896211fa892c57f09721692891c523207f0d7c81f5053a0a635b23fdc8530ff544862bf84bb0b4d20de46d8836a23f227c88ec8db0fd5446e342902aa233160487e511782fa291288ac10f00511cbe397816a9b4b36941c35113908e213c47a88a50fe6228c0b5854b0b2944461ba903ea21f1ae423c510b823e0d5c885510d86da40da56ccad90fe5442e29a8589028a439c0b551098ede1db42ed50c589c24312883c77106f21e6a882c0c708f5440e26e858309ed44060a690ff8b0e058a87ec4dd09ed43ee1e284f2a1f316246b650e58696439287bc587094a10c422c50f3824632da877c0670275436e09590daa1db137427950eb914a228a874c18b0b51439e42b8136a1cb0ddc5a350e3823632da86dc17d206d434e1c080898d761e62043c087001e0222459c6170be622ca867c6c10d8a176a85fc6bb0f2542e60c48a44a16b0b341a0509f82a205da84cc76b06961dfa841c3730d6b0b341a246b38d661ad42ed5053913623d43f99033823605aa56cc8f511350d961b2812b02e905ce0948ad8829f053c05c8172a05f16040af48318a5e13544184daf831629126d5d039070e228c6d2c8a5109d367e082815e9afb0dc4095903e9adb14d42ca4d6591ea211c1c34d5987c6108a6a1c80d0efd34ee47588e8996f16341a9814502d522fe44188a511e21dfa204c40910c321f4475886090ff236c43f485ba0aa40e2418c4ed026e20be43e88eb0fd120b61bb8794902f185c3c948158efe1654406d05311d11fe645287f890130d3c0b548018eba1f3e45188a511bd1cbe1c387278fe623d4423467586aa3a8a0d5c03f0355188e29f858509e916ee2c183c509e916de29d813a8b3f01bc40488e30f850a4e31186210a4909d63b881af8ea61e520d2c2350bb5055646f8101914a1fba002c005034a367c0808d77070a3652004d0d50ff900160d781011aee06946cf80091afa05546ac8193000a34ec13a8d6504f209ac6d68d6d0cce08a440b88e510460a3414981dd03da1b242cf427585f6077c146882511a609d442d4005820235dc0d28d9f001235f40aa8d59032600146b282fb03be015c1468755037d00166c28db10b6e234c00245b7835e04046bb81551ab2206441290e9051a0a4c6b681dd03da1b24136859f9b5240cc30e83098be61952002c1af020235dc0048d7d02aa35640c98801105e0f0c0f68da90c3a00141e181dd0bea195437d86751b5500166d785ef0e3e0012143c5f50ca9095e47287cf21e106be0d28d9f001206bc6be4101834a367c0048d7d035e00246be81011b5e1c7c0aa8d590bde064c1438d6d04ae359412f859f1a760254117881911a620044178005800a0b2a12bc2871ada00246be81011b5e1c7c0aa8d59034a367c0c982fb058e20c4461880f10360c2469d82671b5a199c30882568613025402b8309045d0a1e0048d7d020236bc38f81551ab206946cf819304b2095412d8d3b1aca36b417d80570c220b1c23081c6820305546ac85b7020217742f585e51b5636a437f8287048619c434c42878b6e04040d28d9f001235f40aa8d591ada0ccc1438d3b04be35942dd82fb1032) (ReplayFast.packedGroup 6 0x162488947bd8a721ef2461c36f208512a62549170835717c40d5433d832a0cf20d6c5e9035923060f28d5a858b066416248b783d241aa456c197214922a60cb90b0914b064c83c416d8b1a05b20dfc195037d165e2c485968593066416442c783320b1a165c1990595070e0ca81c2838f06540e3422b832e08aa113c197044d08a60cb8228845f065c11743bf87520efa1e0c3a907810ef61d483bc89df135427741a9832606a2236c58b08d913b626a84ec89d3135427441718b1a05c20b4c58d02d105be2c6816e88e7162c23944718b1611c2235c58b08d511be2c5846e834f064c0d34891914a22423d9c8a50f651ebe46987ae8f8f234c3e347ab91ca1eaa41fc8e5107d1ffe47287fe90db2334436488991b6222244cc8db11b1222e475888a90d323ac434488f91ea223a41dc8f51075211642288c4912f211445b485d908a217243cc89910f11f7644c87dc8f9322643e448439186210a3f1c8c30fc516f647185bc8f4f238c3d3489591c623023ebc8e30fad16f645485bc912722b42de4557912a155a448c8970aad223e44885569117224c2ab450f9116143a446c88f0a1d2226444850e8f672234287400d8f6600323d7c7af001907163078195038916462c48590a2eb048c0b5c58d02d5451629a85938b12164a87dc53f0b0643ea89ec747207940ee2c6903aa21b063c8a2462382fe4432310c4dd0c450c3e310830ea11b00f4846467f832e19fa1e8c3af07a10f5e1d783d68e531384394410389c6040a0ddc19b0375076e0ce81da89f7137427d44f589ba13d227cc4dd09f110de1d9843687a70ebc1e943d5875e0f5211fc19f047d0b660d082d8a22f15048ce437186e2445a1b2c17f06c943163a690c4a08b150482244f3a2ea2ed205fc0bf09e543a62c0818b227902fe05f8a5f1d8716040c584c50f3a16aa05fc0bf14be2edc33a8bb50c6a16044c3818b21d22b6c2d5853d1756196c25d8bb100da36dc5d683b71d86402a05fc0bf14bd41b643e8762a0b7032482d4ec3808a0f4a6a5d06d236102fe33a818b0b022b6c5d5806d0cb62edc5da86351a9602fc289859d1d8e124c2468bad175e416c87b80c3008a021205fcadb175619d45da8635017e3b0a8dfc12b06f605ea8dec6851f8146ee4c1898722ba44245cf8795028a0d3c81951b98d3a46de3428eaaa36b046c08f8ae123562e428d9c4b1097a2ebc5d683dd076e100a8d8c58702b936ee5da8db1096e2eb434e86851b75053e4c18987020a044c08781370232046c570817d02e6053a8d7c1690aa611b28d6c3e30956108a8bac48f22ea03245d750318852112a522c11f114714d42c4813b223e40c23f8c53520721fae3f888a6829f053c0144595818a05441ba817d02ed13ce5d98675176e15d427985750a6a1624522887d0b2a1fac4518bb5114a18d446f876290fb1cd45d884dd09ed1fae52285750a6a16244c189870b2a21f4451889f1762229446d84dd0b0a045446f87eb09ea13dc3b1875d0796189c286813b00ce297c261842307ce423a522c5750a6a162429f8bb10e6a46b45da8635148946b629f887d176146ae1bf90daa33f0394043487d89aa15d429a9039113a228c44f88eb114a236c43e88df0fd6467a8d4c5f50e7e172c32a44f78b0a1cac08a84f6a33f1cd4274875d0ec60ed428686270276019c8cf841e902f1d4440b51a78b0a05828d2c639017d29165228762a3470f8c29251a1876a10728cec57f0966169a761c67517562ed431b8bb1130e3b0c5d6912114bd3b0e21c8685076e1a74768919d1d85466644188f09adb1a8c36f48658bf2195a416c77110591fbe430840089e72eac202c5891ada228c44f88a511b6237c3f5917a817f1374036853b23321434284813b0fda1fbc46688a510ca237c2028763076a1cac27940b9817202fc014519f8986297a8bdc53b00da18e48bd519d8bee0f428cdc5890b29466626e853b0c72465c3b0850b11ba237c46688a510ca1fbc2028133076a041427a51978a7601b431c9195827605543b051938afe128422b50338b1a40ca86fc10521f921be86f886e90c7236c4315191a23e04ca8c7c539027546363f588db10960e1a8c5c06d14c145ee8bd813aa31303140795187890a2f228bfc6bb22fd46163e78760a3070df43cd510587c612ac88251818e8e1d820d7c37f035d45fe1c08796a2fb0e040ba44eb89aa13aa522ca4511b1453e2c6914ea2f714343b051798c6a18e45e0440787ba101a8bbc6e511b2236c4645175892a125c2478bad175641445d747b7801a22643db50538b1a414a8b9c11b026d20262c687410a1a202418a517187c6443a8b7c40722db417c3f64883914a220a8b5c65b1da545a647a886e827b0a2c5354133827a140409950fb89ba43ea2ddc4dd0b75459e428838aa29b1aec3cb48cb919a232a898c4a9209536be08f830303d204ea397c58d0e5d23a689888e88e4f0d4c08d83870e4e32da3f9c53b229919d633a8daf0fe542e65a2875c8ceb19d485c87f2a2c71cf42ed5115822e445288bc12b16a705440bd42758ea609d25a7c4310ad909d61b9827516931dc45a3d1650f351ad61da83dd0c66100233acb53169e2d2429985890fe619d45a385750696165445188a5109e0e1c1a991168ceb19d43b89163029a1ad28b2c6bb0f49458e1be8674a2c31e8418e83a0a263))) (q (q (ReplayFast.packedGroup 6 0x22748cd47ef8b0e423a14bc297051911c61db84eb089621b444041b389d6190c44e859281e715dc1db87ef09d5001600280f3036611c42628bb5098212ec5d6869d0d0a3b5c72f859d10f921d623586df10ea233a43ecbb517562edc3198ed110fa3b542fa90410b96166608a873e88e3131426084af175e12ec5d68429020a2ed45d58539175a1a743428ed70b3a16645da8685176e2eac3198ed10af641b443e88d71daa21a482085f50896172c39f83b509e906ce0028bb3176e33c444d916903660464285811f02362e44570837f0ea605e40ba80af018e15ac5d784710f3506ce5db8bb30a6a33c444f911d036604da5cfc14702c106ce5db80f3000a02fc0d9806700e201dc03e8bb30a6a33c444f8863020a2eac4c1898720ae46248d88bb107a62eb48d983b70f4a3b120d9d1b5020a00140d98bb10b0a2e7c57091b9828e05728d7c12500512e7e0d98bb10b0a04145d98bb719e2226c8378005017e45645cf814523750f0e05780ea83672ecc5db8cf1113e226402a8b91036646ac57041b3817e00145d98bb701e633c444d906f113e226402a8b9122d246e45d680bf063e2ecc0798bb719e2227c44c889d0c86226c8378535000a0f0c0d982bd235d11c63518470a37312dc2528bab175e0f748dc88cca383028401451b3898646cc5d551bb82d246e605782a301d546be5d691b9176946262c29092a2e30b3c08150b18c020f52098c37f02e903ce00280bf01e604c485851478f7a1d8285dcb4509d142c65db86a11d4e42c472e8bb717621cd41758ecc826304c400280f30d422ec45db8ccb8a5e1cd42bc84ed1062190c28691468263001407986a1176202fc0988ccb1d4e160418f8adb176e2e445d590ab8e8e14bc26a87350af244f446a88d7110e190c1f984e881e700145d980f31cba42ac08a8bb081e703cc5db8005017e42c60ee8ea71a92085c105821100fa3b1c73e8e93175618c401d8633217640b2733c42908d903ce00280f31cce2ec408a8e5c81e7019c00280bf01e62b8476787a5057a4622079c0051d4e00bc09881051cce2ec403380f31765390e057816881e7001405f81dd0b0a45645cf80f30ae6374c07a80ad040a084c3e88e7d1c863b1a856c5e5205903ce29a8593113641bc00280bf028a05a405782a301e542ae2b88535017e3a9c2c9889f223a04dc08f831f172142962b887350b2641542764e67976615c45db8535000a02fc7538593113e226418f80551721390e2f2907b205923d647a84fa9b771edc4494d2f87ea221a4c2c5f707a9260641781349053072414244f7839e42aa0e8d1710eb100165db853b02fa062c5708bb3023633c444f911d000a04ea034c899214a444c1da872b09f500165db853b02fa2b8408d818b176615d48cd889f223a04dc01781d1000a03a407280df017e07740348b91063e13dc3d287070392088227bcf531c8637e487887d3029f209c14640698a76046c2ba919b113e447409b802f1762053c44c889b20de161426e858d130a26043a3913d0ec21cac27b84fb0a7e0ed45d590a500d20fd45da88870962153c26d8baf02d2042c05887e18f4e1f820e8c17d15c2046c0c58bb30ae2074445143c3976615c45db873509d20edc5d584c30f4a36ea0e8cbb70a76062c5d985710b26227c44c889d0c86226c837800501d203940be8ae100aa2e440d9c0bf063e2ecc2b88bb70a761cd43b184e90eba189c1fe87410442088c5d581d1036a130c3d291ba80ab1cd489e4005817e260c4c380550b0a06cc08a8d2f00090a5e457882883670f0c03380550b0a13740be8ae1023616340c58bb3176e14ec05f8983130e0454678889f11320a5c395873d0e763edc89e87630f4a2e4431382bd0d66088c1108713036607440e785db2212415c8564297913e218c733858509ca43f47da84fb0a7e0ed45d582970a121d5c20043c382fa2b8408d818b17662edc29d90b102760f0c09b50b1976e14ec88e90b0a33b1f3c2cb51718a121002889c6330ec542c644f8596a14b218c44c8633080214243b043c380aa04141e18bab09ca05f4570811b0b1a062c5d98bb70a7602fc18f8b910e8e0a5c678c53b0b2d0a5e44d889f11321d8401781dd0c660fd45da8887057a136c678810b052e1ee441343c38b0a062c5d98bb70a7614fc2dd90fd175a1cac2b98593113e22641e1483f885211aa1e1c0bf063e44f45c8405583162ecc5db853b17620f0c2b88593113a227c321889900aa019c5d885710a7620fc39584e9076a42945d583fd0ec5429620f86270ec520fe5d887351f6901565db853b03162ecc5d885710b26227c88e8899113641bc26a83c302fa2b8408d858d017e04dc18f8b910e8e221c02a883f07ea1d8241fc02f023602fc0ee898513021eac03781430f8a1f240b5883f104e0d5c1a6828d05463d5283cc2cd0621382602483d487bf072418843c383162ecc29a817d15c2046c05f898513022ec42b89145113e218c88e8135020a041c08483c3175a001406b807700fa0f4c5d583b70806382472683df21e20234835c7af0fa10f0e0ee8983130e10e42c383c31a5f01c403b908e87870f0c6979043900a356e3e980ac91eb426c17b47ab805e041c03787ab0f8923ae020804509e9239602f852491c71cac08284f891b715f42d248d985561c4a469c127005123362c591ae918b) (ReplayFast.packedGroup 6 0x18fc0e1520580fa4812950c27302f521f62b8887ca3f347e41df529f898603d294ec125206d4a6e0c483a2a53318f403792978f9222d294ac47509994a4e243842908dd4a461188340a51f159c3cb525d823e49728d7c129235d4a360628176a50315fc940528b855a1a728f8d1f10ec146d62af855d06da46d41b68794a1731cd485c52898d761c42928c57f24a116b62a084c10b594a1e3198ed2a50b495c34e528391321d826b6c67b1ad94a0625d85aaa4ff1a143b58780a4fb019c20e50b9a17213a2448c89111e149ee1b583a2a4f3051493bc35721cf048c8739174917f15e439a88bf09d949d63a39252a4e708fc13992718ede1e6a937d07b0fa14816328875f8986107a097c0fb025d0fce26a83f310f6221432188870f82235c09c83f50ebd13f608d90e7206513be02490c687e7135427e84ef07e604e43f387c1110e238490243f387e60ff444388d50ebd186e30d86190a4949b629a8ca8a4d721a42265269893e1162933c11f026d49961db84eaa4c71d74930c7cf0b25497e29d8899223a1d842868136a4bb046c57e525b812a089a92cc4ad0b55495e1ae904ea4ab0ab412952538a5a470e39a857923851fce08f87f2a4a312e42d5524f8a8216a2850d0a1104549361aa8123118a0e1a925c4b701dd49260a69082a427484c8cd43cb8796044c310522ba456106a923c7bb0d0d491656c9220a317462c33a5243a23a227c81c52418e6a1d7291fc4bd01dd48f669d87f488e314ac238523b887e223a91cc09b005101d603a8028a46f17b46dd523581a61202919c5bd10a90cee115833aa46319c486c421f800a063410f522f8e0a1692916c753011148ae02290c6a3fb0ecc2b646c38c061cfa10fc005043e1b0c00281890ea60d9c535879f01111b0e36191fca40b0fc43af46c3a40a1b0a914c79f06c2489e35d9046a44b01543e79038a4470d741cf52218ae2164a90fcad92071087e002818d043e47f4002521d8e6a0552900c36b0d8e1e628fdc52302f5087e8fd80050d860014900821f031240e444f889914c21cd4889521b83a600a28fdd1fb000947fe3629108843f00148fe8005240247fc10f80050a2e145490e836706321b0c0029039113e22648fd87352435487600286c3000a481681c889f1132481402a91faa43748240e48674a433072410d407b80ea01ec01452178c92193c2ed52158cd6176a909c7cf227948461b58794843f001410f86c2a41f1b1c14247ef91260f641df401180221fba906c1010275482e84383bea41318d43b15207827e058a5c8c23d068d20262c3856c87cb227c88e889b106a047c09b813b020a019c1798221058606f4181421f800a48048ff8005240647f481c889f223a226444e8d3b113641bc2bc811b0276019c8fd8735172201543b1875d076a481431386350e82108433a852107620f9410f82a11f8e189c7a982230db20b8c3bd85551011087e313821f07360e4c1118315036a0b8c16885db22123d443cd86d90cd63efa902c18914b5480e0c4817f145d4806297853517a547fe36191fb23fa40e444f8899064619d431a87350ec547f60c48a68a3f7062453651f990ba201a361c18914cd1afe36186bf0bb547de2fe83d4a01b0edc80651f591ce1dea8f9c76b111d47c63d988de8ff71fec47051efa1d6466a8f6c7710f3547ae1f18478a207160c88184f50e560ed40e851e99132218c0e845518d0a154422551e791e243ac8a24ea5876e3a928f2c429111d478e2b4845ca3c30f7441f41b38ae214a424883b70365477e061802890fb21f427651dd8b0e43dc21891db87ae17f422e51d982f6033e06580cf0051475e31c9180a3ab161c0b251278d7a449a0e5c1cb00c9474e30290c6a3a33b1c74181e31cf9418e177906305ed473e43988a0a39b121c41f51cb86ae05148ba51c98cd61a6a8e3c8950d51471628f848088130edc2bb840909d5470e85c84eca33346643bd51bb8b0205828dac52302e946ce25f85810a82169a098c12b026146b64c084eca34304ac20945518aa21dea8c4c11502c5142e29c872b09f60ed42858402a2e31d4c1bf879a96972d2c87e50df80b20202836c38120b71dc43ca44f389ca0edc279900c905f14343ae4133905e04ca3a7c74f05a21ca282ac75306fa1e5246dc53d11b5410602080809c871dc42b645cb8bea41042e5873e90c321842744bb7824e45c25dac7f710e223320aac8cf02aa44f252fc52f09aa046c2c68747227a235446b88870c860f6c8d084e88d071a0c3bd4005800a297a285c50b02752ece39590de88ef19cc23b843697630f8c23d4bad876e2e425d5c43308b1233e08f813a89e701141e940bf8bf61a62002c0051d8602fa002c0bf000a13cc4678bad176a124c5d5858115b52ebe8378e4291a704b446948cf817e0014241857f09e616ac3ce91210a26445c5d58bb5091a416c5d744f3831602fe0028bb3119e2eb42488bab090602fc03e84f30ca2121c5d78bb70a6a107c1da91ad0a7e2e445d84ed1827e261e0828162930741bc44d919a919f00145d98ed11756122c5d784f3176e120c21885351306261c2c390f7076a2e445d883cf119e030c05e8029021e423a768c0bf09e62edc5d98005090601f4328841f076a0f145d88e5f8a6a2e462b8873520722b8682a84e889e72ecc2798004919f1ae423e487d8c86)) (q (ReplayFast.packedGroup 6 0x2eb62988baca41314ec90451358a6244d2204c52b081103ce29580f2a22714c4889469b8ce21a6a9b2c323272d320e0ce936498ef31dc641538f808201fa97bc5e525ed49b629d926ca2af0dcc8ab515f8a76460289fc587227d233e29d88ce8c0316049c744f18c0213c25d5c587175506ae1b9915e8327064c0d541ad807206b28a9c58127851e0e29e8782830f061c8a9417382fa05ca962c47f08fa0fac96245918b22125c45088cb0dc94f163cf839e92131d443a691090d661e5a283c4dd121111ae24583dd08d511de837858d0ed632dc0a28507111d02762b6809d08ed4f0e0c58adaa7830bdc17787250e7d4efe1d793bd8b0a4eee08a84f4a77310a49854ea3869649fa747cea3070a3a3a946c17d028e4a329dbc14719254e8e1d783b10b9a171429f93a2a76b0a9c1ce53af83120a9c9d753b38b0e05829d8c2b304a54ebe1ae839ca75b0ebc1d98587097a116245fc529117d4eae2c39012a10705341b09082a75334ec3bd5193875e0ecc8c953a7875e0ecc2bf84bb08ad4e961d783b10b9a17142a084c12747106c20e807d0ca94e8639a9026a73f12ec22c539d8e6a4662809c3af0766117a808d0111ee21b3c809539b896e116297ac20703754bc62b5815e9de31d1c1f94ee38ae64bd26b3d2f1144d23066af8ef111823b8c0f58d66a73312c4887c3b30762443a78fc4c300fd3bc66af8d791de2078478f52458b0a13d20b5d24502d51a6e121869aa72f06c41568222a72b27941db89eaa72702f421a847aa7234c1c34b866d0f254e3e257818b0b5546662bc919909d91e0e2be84f489e313c41eb477d846206e412445498efa15243c150a58a6642925a5c35716954e3697c82f0a7170b741a24b7196e21cd45b55389821a00a29c3c1a1033e0d2233cc6790bb522de0ca88b6a70b017403f5383918a0e229b4c03726d14e060a29032a6f717e49bd537f90164df687080a6a6f7083c02181baa6bb080c9ae537980de4dde3e48804a6eb18749b653738c3e076a9b8d26f21e14dbe01680a2a6db1bec184536b806e02349b4d34d06154d9e01c90f0a6cb17340eb8028a6c70b84124536180ba0164140521b8466486a9afcb15076e2c3a031c67f00c60c2a9aec61d00ba076a9adc6650455465608d919480130024185535985b60d129abc6610d0d4d560208082a6a741ec992535187de131a9a7c63f26694d3693780a2a6971f4c87853498fa6028a9a3c053265d4d163ff882305214d0e04a822aa6830ffc31e533f870a0a3299ec66704554aa62f286d30c124aa40d4533b8da6182431e53398daa0a4299bc00700dd4cd602b932ea6670174014533180ae070a3aac0070ea94cbe30881c2a65b1b24983532b8d1a176a90cc31f24314ca602b860f03854c4602b9310a44314a49105327912e204a850c09521420a32992c037034d0bfe031822a85fb0bfc28682fca64707b40f78d6ea64300e4843c3bf210e029298fc031205941f62f5931b20fa1a1a98ec60926394c5e0489316a63b1794954931b806e40b298cc41121354c5e333829121434284115531380ae4c4a98ac291217a029a989c60f26230a443aac75503854c3e2d785b50d0d4c36048822a99270da4649530b87ba122c2365309941a282c0144c9383064a32641cc8318f6122c6494c77892a123c24b8c769907121c2488c82a60f19ac34b530581b61342981c4170bee01141eb40fd8a62122c2c9409981fa026401453018a62165a8f4c5370c6647a20aec58502b94bfe02285f7082e0f527a5cfb31e961b647d8529b8ce217fc122869a96eb18d43198b74a2f30afc94d4edb87de194a6afcd5f03da079c0f88d4e9abf3b6c0f781e31abd3b6e76d8d50971b19d48bc8b8d17b94bf60208084a5f70bdc97cc0ff05b14bde0f181a8a5eb14cc24a92629337266c4cf8ea8a5e7078c0f38ee8a5e328a43198a02a5df189c00f8017075e25ec4be807f084218cc4b952ed803a007c75452eb82ae15b26e6c03b007e00dc6e652e9a4c625a2922c5292489498693087609db707a476d51858a6618d48c2919aa5cf49bc81652e58afa14f42d452e382fe2e7a970c53323354b7e28a90d2a5bb1e5c3cc875122114b6e2b98592a5b30db405c52d78ae612542c952d58e3211d438852d3808e012c27a52d18b0a43b2967c14d02c5153e017903302de153c0a1814100a2222408583ab0fc12ece44c911d176546762998497233a44d2935c19503320c0a3dcd26b113918b631687b8a56b1f8c08551298a7604da5d9c53b227a2ecc09b47f38e8e1fca089d29d256a40dc0a38177022604a489450e78aba157c1a34b4b8e8e14ec8e581450fee439c44c810516954b36118824aa5971aec3cc87970a2a1d442ae84f521fa180488452c9871a3a52963c4cf0b761332962c435005116ee29f85baa58719bc21b52c18f3e0db41d141658b0a044c0b252bf80e24af606080ea81734a7405c52bba0ae469a05cc0b9084b4a740bc81770252109295ccea90f314ade05d80c100514ad62c291b8a56701dc038802882b7056c2af8164a5631dac3bf52af828e056a956c4b701e94aae88491438f2a450c3cb47b9892215d429a8589114604dc01783f507fa221c2a684db08961a0444987b902154aa631e92a7912e201a90fc5170a4210828bad21f22e9030e1f580c308f54a962f2902d2547) (q (ReplayFast.packedGroup 6 0x226489e87350f3e501c44f8899227a1cac0918533223a04ec8b98747113620d4935906f0b12153ca1f834f16a2145404443e5836605741f294232425424641b9090a53f15cc8cd52138a6615cc909872b0e6a40d451e43e5a80e227c44c911d227a233c3958067206a0f9415f8189253d0f9639a943e85770aec1f2543f8a66227c88e9173119e1d1c091889b106a49ac83791cb0b12153c1a7943f15110f9619183e4a87f1e7c913543d8f3e4572484c909011150ee8b18a30a78b0d9c9e241b3a84606ca486c79f074506ce0ae81b322c62432a1cc1b704a550be34585da921b1e7c1b5890d12224b2aa13c36b0f3e2424a134bb782922edaa13c79f06d60222a07c73515c106ce8b181b286c70d8c1ce5241a56a003290dc28524360a0a916c1b12431458e1b3879f24592ec60578bb0836706cc653c2bf031232863cf927a991b0c8c1ce47f386d60e820d9c7f314f21d043cf81b306c2416a3f9ca790ae614cc8cd83c9913e226492041b39462509c537415d879206cc6388c8d17f21d1c0ae8105022a494c636415d828e1fcc912815d18d932361e4814702620f240d987f382fa2a6a0d9c7f30366323429d8ca106ca30643a3942e99430d9460c874702fe051c9e3815d194d06ce4f88ca106ca27c408281b324ea300a3f9c7f322c547fe08a858502fe46e28b1c36518321d1ca1789f182fe056a3f9c9f10fe6328608a8ca08fe727c43f9872b206a32869db8abe93e31cd43f9c36513e232841b2817f028e057c08281150fe63052650c5330ab6161460a913d11be43ac96d8487157e441465049f18a6615cc0bf919b113a190c9e78b4c91eb041496743c9a81e2c6463887a5280e227c44d906f13e22fe488e889913ea27cc21c875303560f246148c59284e4e048bd8c6d069e2dbc2c281150f321e5418f88f50d821b143b691628793501c44f889b20de27c45fc89f513e61d4c0d58c29284e4e04636834f022a18843cc8795079247fa4f8d11d1132046c299858913e21d1c4679225227a472c8b9854f18da1cac6148105069e2d44a12c51520b513be2fe84eea8370174041443d9a76190c2bd852d0e6a13a421e886095c312441db8ae10b25503ea0d942515f60d9ca075425967e15ec21c811f0a76466c912889f167622642c28115227a457c5d9872b0a7e43f4191865ca837506ca12543786820c1c13f5435864213daa19c6c70f36159c23e848107c61342a18c5fb24e34c1c9388696a85f041408a9253194d5096a128105022a332c6535425a8462b0a339c56d0ce65092832c77120ca0d1aa16c29b073d50963638436a84345ec553541ba84214cc2bd919b113e4474a12941aa85706c492a54278af614cc8cd84d51cbe1cd4a13541ba83650a618e9410a83750ac21c831d0b0a43f439d873d023615ec299919b113641bc1b38753285205140b480af127e24ec53590cf05361e6c14281d5221143f6a0d90fca8572afc2bd85332336135472f8735284e50a60d58a8ca84f227469d889b0b1a15ec0a2876b111e10f621e877aa84315ec299919b113e4474a109423284b04148b954238312056aa10c57b0a66466c44d906f14fa48948e58abf151a507e2c2941d822a4b3aa0dc53f11e9506635f91eca41f0724150920ea82f426c27d541583360bbaa09c491154d50461b193b4a81f0c749da8a40a81b15ac0b153b583124ed2a05c073084550260da82f6a80f15cc87c5405a2e6500e88f90f8a1274f84849540191d21d6a426c8cb10994f5e39a93d6a7ff4f841e953fd8c6618d452653fb86961c9a6acc541094e356209ec13d0ce94fe6867879aa7db4fb475052bf8362047c3a38899106e4afc89e8301020a1cac16182f4a7ef05141a9914ea7eb1d1c08d88d511ae237c83788351a76040481983012252155416181050ef61cac17a53f1a7e23aaa03ad2170a82129c1f1841b0846011403a53f39fe2168c7ef485786a6046c9c088570b6d4fc67e085a31f6541e61b79078a777160429e93baa7df14ec3b051958a7646529f6cf9d0b463e9a9f5c1c9053206c479f841924314fa6474877a8c8f191c3269108a7cf1aec1be8284a7cb0ddc3b8904ea7c70a640e488d3046609f2827c14d209d4f86088815aa7bf052c0b04f3f863e06c410c4f359e6a3cfc7c6832f1f993cd69ef8f3b06523cd29efc33306563e2285dc52d21754f76130825d0f352d2606081d316914f6e7d78fc1089237e20e5c0c107ce072a978c55d25e14f662b581609cd33f1c73484e71f5d2d261f38064905b0ddc5a4882c9f233d0c7c8832f1fc532fe65f8524956f12542448ab690c313542bb888a880314dc2bd83b70e6a2184200475b8eb613fc3b153d78aee14b431983b7217742ec3b151f3828a47ca9cec52d27394f5617b82ef0e4a0b624a8c28b0ce9253e4a7895100514f4e1a9835514dd4f461ba909ea79f04140ad53cd8b0a05349e5c11502bd4f260648bb189562ec29e3c57b076e42e29e1c72b24cb16049325397895e4c4c28985a6a6270324363847ea0c343f43c1872b076a1d8c8308400a4cb14f408a90fc825315dc93240fb825203ec01452bf823e1d1c29d8899223a20dc8af8139060a189c03381bd03620872151c2a3257d4aa60f692a893371d4c4cd518583ce4c4a82cc74723093d2e82c8f4aa4ff15ec93f5273813649ca0aac53b02a9) (ReplayFast.packedGroup 6 0xdac2bd830f03661a142d584390b921b248de91a905d60b94415858d24922e1c0a2876b0ef621044734b8796ca18d47dc45ab8b920c3c0d986850d9204142bd8439170e2f542d583230a760ab41ce83610f1e3d447e186d30eb6235c3218d3b169a1dec3b58c4497ab0c8c1d2928b20552e1e2e48323061e06cc3648439237a46da5bac76b273a304a486c63311321d8a336c2a10739172608a830e8b571a7476a443b8ce21a5a1adc5c90d2d06ce082838302ce06cc0c68581022a0d6c191843b0a7619b439a8b87063a30543a387a10b56493c241890d191119b61ad81150706059c0d9866d08760c8c2c0818d08720b9c3d0924f1e2e196c9ff9027201e2dd45c680871b7a07bc1fe8b76971b0acc93d4b758cb62e34813443b8706059c0d9818d0f46329c21d490d8c7201b48a3443b8706059c0d98581022a443421d873514cd10ee1c1816703661e8c0c6866d1db10d6e08a866d0706059c0d98581031a0d6c21d87a1249e0e941d082ad06ce3b6439a8b87182a322408d8747232d10ee3d182b507490d6e08a866d0706059c0d9843b0f4224347e3431386b60c4c897490d8e6a2f52336c38302ce06cc0c682eb0cd922fe28a8517062910ee1c18167036606343d1843a90833eb467e923b1bed1fce02c807e8f531a1476a430f861e06342c0815f0ad61e8445f466d8f421fca2e8c5c10ba21cfa1a6c18d0f420e92187cb75121a15ec1c18167087248a4342815b03123d2c187839906460e341ca945520563fd47c290050d3a4fa418e834d048a385c3d48f46869b3fd473a8f1705ea00ec3368327069a210483d81a703d6514a336c2d90036004c03f8dbd03d62d643a3943c861f3d2c1c1816724521a144868439061e19b417b8fc11f2b091c34e466d85ee3f0434e85ff03621a5c98385c928ad0c3e7a5815b121a2dd41c18167245206241c9839b08720c3c34294551f7d0c3e34e93e50d3a0bdc17982450bfe06c434b93070cda1e6c187827e9e97056c0c4838302ce48a43428b75121a10e48de8f4b07320e3416f8ff1200649247ca4f4b96ea10e448691bd0706059c91486851f820e0c4868b7502ce48a40ad8189073610e48de86851f7a46a47a54f4f976e1d4c469802903a60c627a5cf4b1e9e1b1c2664fbd870624345ba81672452056c1cd821f087246f434281b120c6092c10d826d1e9f3d3c7dc86d31f79515639a8abca37b4fa4a264f158c6a408a5bacb751ce706343d092e496eb508c2c2890d0706059c21c92290d0a51548de945f1ce63fc45ba832722b20e547c0831d28b23c5401d834d108241ec0d3830b03d61ccca29c15514f52dd61c1816724521a14a2a8439121a508c8de945f1fe23b5c1c6900306463e5481a8b750cb6408a7cac2df28a63e52a2fc58528761a5c338869d28b2056c1ca8248a8b316141749178a37b51541c1816724521614486843921fa1cf4a2c91bca8bb1d4c3cc545b91ce41bc9c051f58ed60d748fa54598d3a4c1c34b85c90ce20a6c12481b128af0c247a98fc50da63eeaa2ad4550732056aa2ac90d0706059c91486852846161426e857b0872056c1c9839b21fa1cac39e944328a908fe3b7823ea8ab10e42c290fd0e761cf426e8a6928aa05343b8924920ca0d1c2b681a104720ecc21b8ea92831515621c858521fa1a145348fab1f42094c1718f8728a70ca45455443a60e1a5c3b7866f0f3615b43a0814d287b14ec8ef876b151550ee2fd85fd09f54fa62e185d10d2d47ce1b38f9785360e72486c38302ce1b240d9818d0b02057c2b5890c994f0ad493d490d8706059c36481b30b0206343d188bf8b521454908443b85520e921aec58d23e50afe2968537190d06ce0ae81b324524fa415f8747020a494c653843a857f0afc1ae943d146110ee08a8a3c857f50ec08a8589020a0afc0c4879f121a0e945778af705d60b743b58735117e10ec1988f96a7d34fa43a3810524a6045459c53e995f20c7457493c5856a4f12914c1b327d2510c9145451890e4b6aa21c10524f3048ca03911f22511d7e31380670ebd48a69f4815d036648a43a3810524a614ec08a927918890f0e0a2883902020f0a9f4c1b328a2510a1aec79f06b910ee29985730875477e9f4875c817b02f48ef443b89aa42945a6939d087621fc2ab54518a660414a03889f223a45caa23c237068d510e0d9815d020a04548b18ccb18250f9638080f087871fe409c817100ce0f0a0d9c1b328860f940d9815d2452511aa27c4b108f9505e2c29179a06a505a1aec35d22f151362fd873ea8971d1c44c8837227a0c0439582c305e551261b58fcea88f511c1b5879f22f22a2aa23c76b028a0d5c29d81230b1a1d1c21c944723961fd43fb843d1132447441b915f227a04ec18083050c4e1cac03382c303d24d9417a8b85036e06e42c2903507aa13eaa23c79f06d645e45345445871a3ae2a21d423147d51062c2856ca87f0afc909c189073924361b3890c87eb08c413f43e5836605748b1942314f50aee0688028836706cc0ae83e507ea1e7c74a853305764b6c2488a368577227c44c913d0e56457c31387470a660aec51b863914593a5615f818924f52d7e2c284fa87eb14cc3a39407113e226489e872b22be189c15d8123223a04ec44d906f239616243cf9213057e06246668e95074622240f8836107ea2d7a909d407113e))))) (q (q (q (ReplayFast.packedGroup 6 0x73e216818b039d246e24991e910d623b42a848ab8d0a1dea216c9f3150249949dd80050e560e843b583af0a7a13742bd853b0b022474538842d07964ebc21a8a9b152a1a1421491df0a0a47d2216c72b0a7a10e4548909b216246944758a4b085a19ec342825305622a6a216c91f0ed605142bd811b0a761dec8ef88e711e223b428287450e8641bc080889906ba05a409d875b085210ac21680510c4e246c54a80b71ab21f6c5488631115527ce0c58fc6839f046c2c691531d864e343b5800502b604140e78c5518b21a149ce41cf8b0205842b4815b020a4f848a9853b039e1cd44f589e918da415c2498633121a318c1ee82a316d601b48b78138921b12bc06141cf8af614ec486868513ea27cc6369057076e3bc485d8bf90c72073c5b744358ea616048d183e3094e04b446985a520ae10d42b6878708f14ebe3ce8852a71b309461493d7183d24363bd939d11da31b44868c54a71701248fb53638ea60df43cc5333820a4e7297dc89925f31d1c3ae528b8be6194a0e7c31f03620abc0e752858d760a024f6c42910c120de44c911d106e457c89e91290b6e0c04182871f01f227b2941c8b700a6167a92ac7c900dd3ef61a98fbca47749bc0d34f3f83923cfa5ccc105225127b61658461116d0b364f682cd247606cc92a93e5029a046c5cc898f13221d1c3b88377105a49241a385150e9a1d44161823d0bb60c0441c883502022354894913d020a1cd48488bd2a4ab27b49fd857b059a48ec0d99005221a2a2c9fd8be90e8e046c29d829d24aa0c945b2944b232e1fdc4258c33207605bc09f80af02c616141c48c4505164874625806724f7130c0775255a7f62fa40d892bf04a61fdc33d903b27ea04fc89e81630e6a1614622523b86a60d54911cbe927ca2e628e9c11521210b360d582cd036640148aac37d23a50b364f6834f0366455491182cd2521488e1a78fad23a71d4c8dbcb4723131574a06515583560d4c5d3514785ee17ec9e0512f8e6a1dfa886d3fb174d401608d8105022a44a43f3906f2702332c62250038ad2058a4f6c11b0366400c5fb9005184e44bc0a68bf70e8e27bc4f6877106ee20b492483470a2a147c3a68751058608f42ed8301221a20e40828101225144be0d9900317ee4014613814d13de27b41a78771249220b41a382d50a2a147c3a8823d0bb644340828115199631aa886cbf70e8e15ec4f789ed0a764244635921d21724f1c03383b518ae108490b85f9064a418a848c73d16a140161ab8747023606cc21c91cb07421fdc8489004a00706ac80150058e561cd46358115282e0bd2801c1b3184e1d4c1be8b470aba15ac80193810fea3d1c8c48c6aa00706cc5a3856b0aba058c7d6c105022a332c7d64b47968e1e527e3c11502b53f0e9f280049f7f12ac82548c98e5640d243ac6df10ea232428492828a0710a48b4888f0a0620fa7dec35517d13ee635c944e9f5b31ac1a98c448a0f234c2834ed58e6a3b527a8c5c50b9a1952292c5650a490d6e2df835a9e9717142e686528b9f171c2e786549e8f16340a2876b08793c5e121869c9e2b18d47694e758096474a70bc7a1031a49ea2abc8890aad37de97d82f099fb06248aa4b8d8b0a058a420c11520691fee2c2811521f917260b281150a7a446485887828b5714ec08d81388a0f0f9c28341cf80e2073c10c43c38336067c12443a1a27a0c3e3fd91ca843706c412441b3861e086c2e483c3031a16040d9834d8f420d84a1285a8836716040c6873503661a1436485ab07420d343d0924f0cb63c54529434d874216ac39a81b30d0a1b248a9865b069a0b9c9d887a11082408a1a6c2a7069921063198bbc874316ac2c0818d0e6a06cc36484390d3a21041d082e70f42493c32d808714a618d47888db703d60a6c7be43a183661b2421c93e9031a1cac3d083a507423e541b3938c908306cc36484390d3a06343d08b8c8787172410d8735061e0f0c55e93af05ba420a1e1c21b0b921cd429d830f03661b246228841170a18d455e83c319fa0b9c9d88bd299fb062467e8bd28787062408d810508721a741598cfd05ce0c741248c130ce21d1c1ab91810d2e0f0c46f85f3060a04040de813900ce230267ec2b322a921062e4821b0e560c3c0d98383087233f44208439061e06cc10d872b19fa0c8c8db4cfd86461b2434e93e9055a06c417892f926c619c434b85f3243126162078984968b074c18d421b861e172410d8b4519131e840c68ed8968b06cc34286c9087246f417587a11f8119b62968b4c8b570c8c0c687a105420e921c8c3230cd9086e2e4830f03661a14082857b0b56055c10d8c890eca1dac5a28391071a4e2a1c8c57b020a1a14644876b168a1d940ab86c908720e449428fbe87230b941a283930722488a10dc5ab0b920e0c10d8841a856087a11bc0ff0629086e18781b30b9216ac420832302ae062436484390d3a0ab467e83931bee1dc49248347034203fc1228671046e1a5c2e285f30436088c02093329bef10e436493e90d3a0564342857b1a0606c4a2182f10be6486497c4cfd86463f1a420c6c9070610e48de82ed24aa087a2d5c30f03661a144208ed50af60c3c08281b30b9216ac3428c890ed62d143648439194f4f9434e4b458a7631145b28b4d168a4822644d39d0ef62e14476889924112f563b5939c970f05343b883469083) (ReplayFast.packedGroup 6 0xf9e9fd8c3c877705b41c181d10f4a3f1c19b86851dae3ae41a587531d5e4e4418f85f31e2a2d8a19bd3fb188d05b61c181d10f4a457419b93cd0a76325c64c8c07023615d49f8835520b22f1c44f88c5071205b45bd4339906e227a19bc38303a21e948ae83370d0a329c76b433783664f3429993f1182a226c44f88a720de20d444c885124b105b614492be82431dac84c8477196e0ce40b683370f021cb43318121012a434416440098bca00220e8c3e7168a0f9c7e3853b11d631049fd852515121cd42bc811b222e074485d8a8283a3332c08381090e6a15e426a93fb0236163424184a1232a18cc0e887631226245c54383bb11ae237c44c83dd1a761ecc5da87450e8602cc0588dbb0ed219f43bd5195a22e2a0a620c8eb222e3f1c25d93fb1882465466592d3820a47528cacc4717ce30c43a383550c6644dc8ca88e100ce214407a8289071131069fd8a5f097615fc88b8c47186218cc7d9848d272e310285dc63321761d8c46f81010b6e0fe42e54ecd8be20c2a475c14d0afe05822e5cecd0b963b1a1e7c3cf11d64b4a2e4c58122b10f9e91683e70b1a046c29d93fb0b92517c5f18c39243a42aca1e8c2ca8bf16040a6815f020a332c43691a28b934fec9e6943d0b912716082925287cf1d4c0d5922d27f60f9c52f8c3887cf27244e2811507ce1722969d2d30099478624291e0a8af07243a9837d0631515629993f08cdb15e4336545383da0e2aa27c7b1265d505e1e285bb1756505aa21c579213150f68a98a8496e72dcc63d863916fd2dce31a863316e5509610b8ec6a82f0f2c2839114a7eb1d1c0918301107243ac3fc93f4a81b05349d953f9a5f2235446f906f21d64fd681d854b233520063a0875317d214cc40093f18aea466a9f5c57524c714cc931538d8d76246a965c84b11321d6a928c2130cb5459e8b388e0968b1e74928482f8ea62d12280c501105d4346868822aa4b31d1c1aa8123060a1d841c4918502dd48b62c781b2a457046c0b4522786a60df475846e185160e2a318c6310dc147d611890e6a3d31d1c1aa88369ccf121c73351df8d720dca8d1d3e514cd45be1db916ea30715dc1db91778c66074288cc377223145be296857709d14466091874706020b0c92450b1a1223aa233bc6770ad9421631a815c9a431e9469043738ea60dcc8f650658bfa0f420e8c53703a13f661db8fd8859b15ec84c41b3836601d41664d198f621f425cdc3b727fe3b125ccc541094e1692440c75306fa27ca0e8c4e91102190c82f88d703a12c96592875c8cef1dc48328347086f19dc21b4893a0de40ea426c89300721eda19fc581067d08ee0a6884c839f4f945cd40758b0242149d79153039e1dc45cc814d064e10e485881ab270e4f941bb869d0d0a49241a382d505a608f411d8a5b06aa10b468c89510ada242c03a8436a16316049d7915327ca29aa842c1cf210a4f940a6884d10da29849eb8a66a12718cc8af5085839e046c2c681ab029a213429d907910da2afc5538a7d2156487283cc79d20c30ddc913504d8a7a44627dac1b106493bc61d890849ab31cd45294b999f86073a43ac31f039241e2426c115109921b62c0818b22a121ae18f84f6909b16040b146bf8f3a4572318c84d0715122625383e30a8248ac6ac4435a1c21f12216c11b1de10ee60c5815a839f073c9fd84350d7e21b41dc842d0e6a2a22216c63127f61494342848910d64fec2bd8439149210b453793d3227a29740d893f4885b0c7c21693f127d61a72435c28b0c6a45dc904448989122a1a292d3fb15190f9e2a085812126057c1f3812d0a490ee643686bf27f615ec08d853b22a6062c5cc87350e661cb44e789d11862310462384930c6610a434288750d4a1a9c44987d307724f3c92f43b987ba10a4249886b176a112c22683b921e13ece7638ea7063e196a5ccc18b22a63ecc5cc8a5f18612e66319875b11be04045cc815a9f67311c52fd3cf199521b643691530a82129c52f4ef18e8e0d5441b884b0711297e9fd857b0a762a2439a86c723d6159c48d8a6f243a019c52f491b8ea6460a436c6bf27f621b45448a8327ae2a32436c58103164e5a35fc5811d864ebc19f86308d031d4c1be80888c634fec2bd811b0a762a2448b891315062a1c39a8ccb076e12149e383dd0852041c08484e921761d143a1888110fe18c44368bb5089602c405986811b7510d69dd83b5075e499439d873d0e5614f49fd857b023614ec2c0891b22a64ebc48a8a8d0d0a10d454384290912112c435886d11322ecc477875d14de1dec3a0837d0eca4fe221ad153122a0f2c29e84dd0236160421a86bf14de4f4c8268bb3015e1fdc0b7491ba7760ed4932872b27f615ec21c90b11de23ecc541891b15193ece0c581649de34eec93290b1002a426c1d7873b0e7a1cac08a853d27f614ec2c08ec30f3a0cfc3598a8311b62a1c8d2848307ba2924830862725960a941a7837d0e2229bc33d93f5227927ce3ce8088885b3ed48de8fb2839f10b40e789f3150216049d7811b028a15ec54b8a9b09aa1cd47a386850fea47d40b48427085202bc8248a9493e72a0429d858113e5316614c922c93e71dac2bd8a9713e6135439a887b10fe0d7447684290ef62a54342833f15352dbe14c8f3e867f1e7435c84ad24b20cfc2d24b6b83920a949f349f38af62a5c54887352291)) (q (ReplayFast.packedGroup 6 0x4d403393648c9f0d9c90741b58bea4862096c32128ae04b40e482a105a2433c0da82f72432086432790408ff70c743fd44f785420dac3a981c909ee0a1413f92731e7e410487f51eb8b0e1a54129860508bd450608a84fa8eb345043ac449f8862127c8f55277a4e609fa935c6c728b9497e3a983670f31400e2c384e909da0ed40828f31a0061162784d381184936a66d48f0903c23cc292cc6352301490e612835717e947be9d689f4a3d317f486351dd829a4e1a8d4d1532351476e082910aa3af121c76751d5806247362f5902ca363120c07851a989764ecc2b489d889e301242785195892e165a8b6c2730e2542a685b90a8a2b70f74980889b22d247325bec1b316f9449e8f7884ea23312948ee50d182460d540b750bb8342067418d505981d603d4057848308d9414e0db8248a00b07949a3482f825a20ba7dec3e326252d26039812d16910d060d0819f06813ece9e784fc9daf03248934cb78ed615e43218d3b09d21dec1da867b08b5308e2fb865488070f742428402975f0a0c5a6c06103b5297e2fe85fb21d91a6609c916d080d172e14e80ea85470a8c76b800914be32dc76b82a30976002434c940d0e6a172c61446998e6a15e429d811b028a475408291ad169a019c43d8baf01d9172e890853d0976445c2bf8c1f0c662d842e58699091a04448ee8c22996f448429e8cb7281a309265bc145224214f4636911718aa18cc25d857f0a762d8465b869917ea041493b4cb7a24214f488b8c5518da12ec2bf8b611f661a64246811123ba318a52fc009196e3f1c52f4f1583620abc1294a5f94be3c527d6c53b0e8e47c278ac1b318b93b660d892cc9daf3b0c1514dbba79e49e265bc58f0545329e14e94571e7e01dc9f14c8786ae16ca5c2c569227d2d9e2b48160943b019c95b80ea91bf1cec3a745b38aea414a2d5c7090f490d8e3a38f1486730c741b142a3854650349e683390b6606ac65b42a38a76321c0048339194e16cc7e38dbb02b6041408681111dae3b643b58587276615a40a582a30e6a19b492991990c861d1c33d88d7227e11743ad8c19096e18cc60042a39dae051408d8c1306ae0a8c46a88df20de04040b885ab015e019c15380ea8547287c50e80291826457c31382a3170a2d9c25b8ef1281536ee29d8dba994f00242d98fad285214ec6138c5f18d6329c3b584d50af21cd462b91d5020a19b48cc887b0c8619ec1ae88d7084e1d6c89f863318e13eb62d98009022a50a48ea8c5e867314ec19c4f15938a056a65bd3cf1db1321e65b8fc70a86149c0048c871b76153c0ad81051db2161c25b93b30ad2116420a82a725593b666049275192d3b5e5f49275188936ee2a78c5f17ee31ac3a392d324a532de0d58fc70a86149c0048c872852329e0ad81051932317c6138c6b0b0e12dc3b584d50af21cd4336919910f619ec1ae842708b932662ba9404990f149c19cc1b30672501a620cbef2396307a61ec31f28ad1a66890851509761a848a9858123624bc4761856908b211742fe869907ae19ac022879b01ea098c07645518af61542616c537278d2ed629b91d696cf0afc60991d7190d2d860ad93e102c204542b4845d08b21a541eb49d9a3b61162475c11b27ed231625d86a0914707249f347b3a48645ca292c57908c31cd484c4337824214cc9f888a710a2227c44c889b106a41bc3a3835502464fd49fc903b060a1d841c4816f0e5a050402b860f03ce0b2c23081c28243359409041d18ea60df45a34009801207442928337023606cc3d9835502b6041489487e7106a44623d9d3cd18263024665858722b50cde29280090a664fc444f93cd11320c9c0e88383105a4f9419b87410ebb1d7439a8b968a4b16cc0e883830a4a056a2d9c5330a9f4fc419cc89f223a4f3c8b94337823647a2004c009066e14ec9f8889f223a0ce48b9433782da4fec0e88383036630ec19b85259f5a40121e6c73d079a13ea19cc10525e24e32090c53327e2227469d889b107641bc2ba814506a60d2c0904337a71a15ac8d8416d8ee24e32004c1d1070616343d2816d08721494004811b0a764fec757832503ba0cdc2bc873519963b64084810705be0ba474f8e81034e1ff440290d507b216cc162433783a20cdc9fd853b0236163419c93f11136227c8378835223a44a42db81050b0e1d8c3a3835524d6153a3b1cbe70b760f9c5f043399f7a40140ad4337a7f614ec08d8beb0672312a004c38303a21e9417c833709ca1cd476c93fb19963abc084831f05be0ba48d48e9f1d023b4c00482c4866f14940b6838303a21e9408d853b27f63abc18f83370ec64fc444f911d25a644a23b1cc4516ca045431a85bb22d50cde9fd833718962d9c08a85bb0aea101461a45b385961d1c90e85b3217242ac1df4525a81a05b219cc74706aa0ce49f843e7892e01a21ddc10524bd05b652f81d102da0eec29283e70a764fec5f18c39187604543a393f9233a1cac81a8c2c8a4b0e0c0e887a50af614943428ed70d3a4fa408d853b1d5e06cc19293f1092a07740d8889f11463a0488e8031034e44a440187e3021603dc07c82d91d3d14962c683370366045429993f11cc2226c44f906f223a046c9fd813b17d627643a383550a9d0eee0b6838303a21e941dd83e70a764fec7578c3b063e15d49f88b61113e101431a8899185a1d6c39588411871) (ReplayFast.packedGroup 6 0x30c0ec864f820a1942317c6c305dd11a631986de8863117c22d8431099d0f6e14b816286770684a0a41d98b1e07640e841cb886211f2061c469066e11a419d80970b1e059c0c880c3020a04540e587470a6645cc8ce911d113e40e42cb8c550906123c7de8c62839714cc3d98c6c8187161c967862f0c9e161c3a38533233a072c81c859713d627a462a8483091e318c0b190f708620f8c9c98149078e030c01441cb8e8e46742c392cf024614cc2c6889b113e41bc44c911d2396310492c915f119e2d744de89b9184a12dc313806709aa107c44383c707b6423c21185170395193e2dd82e50c52307a317cc290c53051464344698a160cec327850b0676161c29992cf0c521a3c23486b5113a227c3178643113215c409087352006444c25b8be08d1f161c29984e508d24fc4317c89f024218ba314c62921fe15ac2b4813f0a160cec04b858f134626843478bf52072226c8379033069e0a748f587a522851a3e5fc85870b760b945f746298a160cec314864f820a0454327868f0d6b14cc81c8597232a120c2478bff1f7a303a347c89f223a1a2608d91288ca314cc64c464f982a06d681c889f223a06d2314c587012e4b3c314462f8a661d8a314c00527f62e3a2aac76b0aea4fc440687808a17059c2c78097032114162b884e8893f1cd45f3446982422faa217c2ab01dd0cee04b858f02ce0cec0c843e98d262e1219dc33b0e8e0fa425e85330aea4fc444e8643085e127c23484f78e6a400a24fcbf517be1cd465b442f8a664fc444f911d1132226c8b4906f0e8e12f408d81150b7610bc9fd85b717c2019c8bd8b55057a03bc05781690aa603249858be4885f16ec29993f1113e44744318899113a34ec44d906f0aea1d1c28284bd0236161c5f78bdf22f605143b5835d16ae05a421382bd015e44fc0778fb90cf6019c5f9877b0916142a19dc3e90a664fc419d889b20de10bc23492431e1111a69fd833717cd10be08a83e90b0e163c0b1813f0ad215ac2d9913f069e1a3c3498689000a4fec19b899b168d0fa62c38533259e041464c43e78a7e106a1e4c65108350cee29983c927e1025e04b879f06d61aec3cb856b0aba14cc4c38c9885cb14cc3199195092e227c1dd806885773f8c3bb9018819b033415d42978b0e15a422f41d98ad643fa0dac53322e5025e04b941f07064f9410f412d91a60c6204bc1890706163c0b38097025a48a4558412d812e14cc9f8889d1a76226c837889f0aea0624096876b239606d453a8f470d0a29e43bd8585022a1cac81a83e714e506d629993f1113641bc08d814502d202bc9c0834f0aea227469d876b113e447444c88690312163c3a981b50e561cd439687330ff62ab44978933092a0764a198ab483b31a143b581450b1a02c405984290a060d74226844b0d4e1a9426d884c836b0624904877b0d0a293c79f8a62825b14cc9f8889f11322a140968a6f00aa44f48af927915121cac3198105206a2a0a096ca851226245c096872b0e6a1fec544412d86ce1d4c34284950a664fc445088cb113e226444e8d3b0aea0e0c904877b0eca1da43b3879b0d461b7c37186290c5e0a5a04bc53327e2227c88e8899113a34ec44d906f0aea046c0c481b5028a472c9c08169069e02bc04b8a7d03b21cac39a8abf025a43eca108a5683b3062418e893b127e1dac3bd867b14d60a6c129824f22e606dc11981051e9d025e29993f1113641bc08d81b5028a05a40579381069e15d444e8d3b23961dac44f88631132062404b843120a20b9453986c703b218cc24b84810e6a144c53c811522050b963a984310b0e0e0c363879b0f3212042b5876f0eda0e6c29083b107d242ec2ed91eb02c6045410f40978aea14cc9f8889d1a7606d444d906f23961dac2c3889f10c622640c4809714ee123c0ec872b0e6a29e487d811509f61ad453941d9a4121dec523867b2856296a04bc53327e2226c837811b036a05140b480af27020d3c0c481d90e561cd409687330e5a1cd4395853327e2226c837811b028a05a42ba876b1142232c44f911d113220ec18e82e50c6a45ec8b98761020a14143a282f306ba0b0c1d68097093e2ad4497848f085e11a445786df103e1ddc19d449f8b1e43ec9638aa10cb6123c7d842e58e56161c2998a511ab2123c87d811500d22932096c32105420724a2b8311050a145c0d0812d277e24d20ecc53327e2226c837811b028a05a40579381069e15d444e8d3b0ed6227c44c92090ef619ec0c493ab05ca240c33a831d176e0a6c129824f073e06e40db823504663d3c90d81d905da1e1c3a742e583124eac1c1832105420724a2b8311050a145c0d082d1025a50ac86782e52122087a0dac53327e2227c88e886311320624546849f015e06d45439051150618cc8bd915f1492193c53741b5815e14cc24784f7241206d489e8a6e836b2924150836b122a246419081c906220a142aa872505c606d4867455586d60c840e48311122a246409644f78b0e1cac39a8a8921f6045454186b509f5127e29993f1113641bc44f811b031205a409f8555150e447444c86c7093e2a0c319917b22be2924537832109ed155629993f1113641bc0b485550aa6227c44c889d1a7645a42ba848f119a4c2c237850915061d64395873521f62a225dbc10d176d3cfe3a9942b28620c843a981b128560bdc93881050be6))) (q (q (ReplayFast.packedGroup 6 0x2b0684e822a957f2bdc5798afb0e6a460a55ec05d26a92ad60048a30955b259c0048a2a95472f740048aea952f2a4c0d98a9c827b04f40024a89946a06cc5494a7994f235649fe8639154d29e6563893514b1299e1a9835516a9294e7b08f650d963d8a51ec3fd264124d631b8aa88ba3112499040bf8ba202fa498c19d033e0a02339c7870ce521de0048a2e8c3314e4933440b8c32102c32d454590ee15147ee86cb1fbd21de7f08fe70dae3fb20a9c02902a6511a437c04104220e6e06c87f282eb17ac98d40fba34605e204dc09d152e026c3d08abc813705e404e8a9707362b0429d89351262326451e835f02fe056c0a88175136e044407d81610136439a1cdc179013a2a5c1cd8a3d06be05fc4db912310ed0e6e9e78ac1013a2a5c006839a8e6712548a2446f8e6623c21d1c31d1f2d0e6e0c68abc82f305e455e809d152e1e84533836b053606341d1417994ce2b04a2a809d152e2a2451e8aa310de2b04299846f157e227c44c8aad07360e5c1568a5324b229e43a9812b0632097c0bc4aad913e22645448a3d013a2a5c5518ac10a6611bc0bf8ac1157e027454b839d06720c8c53c925914a52a265448145013a2a5c56085b306ae29e4533829b001a0ce2551c09d06d62a5a437c09d152e15d44378a3d21f22a2404e8a97113641bc53391cb14f20c74a16446f88de2a22437c17f236a4b8a237c09d152e11bc51e856d86da1e7c04485230c4511be04e8a970f3e05142d9835721b902762378a3d028e02741c189351262468c54491b702560dfc0bd81d10aba31b2237c09d235a2af204ed1fb069602743938a3c813b2b048998a790e8e41b455f809d154644dc437846e813b41b40c085812266445c55f8147238a2a2488883790ee2147429189b7013a1e6a237d06d157e06040a3858122662ab48e28a8922220de43b885170a3a148c4db879b169e15b42d380af0d462ad4213848308dd2ab6560913314f241b455f8747226e235c69d8aad101a47ee8d18a88a0db1e748fe85150a2e41b44c38a89069e0d2c8fd51fd8b0206042d451fb8f3a0e047e751c5a3f62ab440691c511e547ee53c8ac10e8e46dc8fe91371546445c6b291faa3fb23848e2c851238947ee0c08a3ca38b244c53c51b794f22af4893c5750a6a449c48951ad958246a60068008a32b04ac4c34cb786f632da8a6c12b1879440e8fd879aa1bb1a0453c47ef87521fba747ce8f1d4142ee86e833c8cf3137c27085610ac619e2858ca5300da2a8a855c5f707ad42463329342888311041fc83bea0b7103c1e84e879d123ac419483331d0d3a26194832f1d11411e349845aa083105c7325037a69e40b2814c24526f540663679356a0071b349ab4fc38bda0c2c2738fbda56a200a607c033181e01ba7dcc0950cfe02dc3ee881c9f63204c40f8f4f8386001c1154f3f8256266c784c56b02f53a8e0c285ac82df048c0b74e658bee196204cc0f501e205840ad807900e602626e6c4bb1b964ecc0ad8569009211626e5c8c52351356e0be8412996f04ac0698c87828e05ea636cbb7093e033a099c1330251318e6ce83fd1fb5310636986d9205130a61ad8308983f10a426a8890981f4ddc0c94bff8a6649823dcc429090e1a143dc914497e70de40a8905b208e148c9504bf1804a008c00c818910c52f962bd8780971b2e347be86d11eed2e3636a86d3202905c60a2812306ae05c25c2c05116bb00b40374b47842201fa33bc7710ced21de0a8877110ee441a564c147234d2a1e0a381d894ef1a1c6ad88bc93d307b498d49bd811a029a4ddc05d03ee02124dccdcd1372372c01e8ddc937300d401c8e64936f051c0bb49a18b1615cc8f2499d87060a8a4cdc7530f3526662c0818d0b51261e0c09036927700b42ef844912670ff41df492f90a2244e1a88ac88c5f18bc17946df86d61b7a282c5290a090afe29982be825314ac09443f38a720fca034c53700d1240e1d892ee89e70fbc27948cd823e42aa457c17d255d218e0b292ba909b14b490e483b8a5e46b2406c57b1d4520068e287988ff31c5c22987108f670f141e585bb0a7e2eac082810f1de249f409a47ab8d26117a25ac693096a11723b4c37723d91d8e88f81348ebb08c414e824e8eb3161c967874f820a1ad2399d0eb27e11cb629a924c8a971f9c88e906f113e152a371c32328111b7e3cf914c8d8743ac3fc854ba1f2152c81946b58a6a3262327c11b02dd142e29a93f0893f04440b14121822a2e32061c64b0d690036327858f012e030c285833702421b0c37191550a664fc444f911d0d12046c2db802f114e214444c889b20de048419b858f1332267424f872d069e40cc0b7838902860504028800d0fc6042c39a8bad0dbe1d6a396c58f236d127e28a88010e562d4424f46e3a2aa2f8a361c14d0a664fc444f88990a160cdc04b858f0ee220b49f2837703564e1c1a38741047a1b0c3ae46df83e21eaa316c7350ef5142e04b80c30a16163c8aa853327e2227c88e8899113a21a444d906f0b1e3f0c36f86e302461d1c8e589b7137644f48af92250e561ccc3968c25206a18b460f46e397be268400281451e8e046c9c0829d02d22fd41a780af0b0a058c2b58b470d861b0411a82828dbf30848e58bf08d8714549df90b08d6b19142ed468fa3124e32328c355071110ce21980a083b3137c8fe40c3812e) (ReplayFast.packedGroup 6 0x2b260c2897113f20ebc00b85cd0b8a007c751928125ca278432c8085272a18e40368da68f5727e429986a712e20d343d589f5091e2b842ba8593113e226492c8ac88f571eac570c95915f627e23d5c6c915c227844fc87ab13d62fe629f93be8f5747bc8d589e51346121c3d54ae192e227e42459301113e22645da8ac9a356268a50dc73513d51a9e490834d075e286c4fa920513c21a9c4f78ac90872121426283af0f3a236c9ca90088d4f27d44fc91ef13ca1a9c2b983af240a27844fc853b15c2503c4f54ae182fa3f1a564d1ef13c9286e4fc8a1b1592268c5708959168b0c3c8af4ae193f22b244d1811f0e8e0c9c01385d505b2286c364853b12420d342c58ae11e9627841ee838123e2345c67a83291a112b8636489f9069a4e944f7848f0aea2ffa564c92113f246ac4ac82a312b200340c589ee94371b2449089f9069a0ebc1d886270c6627849d2807d13de108490f848f0a7e27ac3d58c3d13451ee61bf8f3e8f57488444f889900a91a9e57d89588d4b14f49df45038b0e0ebc1d987aa87930ebc1d88541097e0f2226dd2df23f913662948ae081673ac47448e9881631a1483785750ed6123c2c5814502d202c405989a10a061ee426c84db1a361a943538039246d28661d783b30b0e4e6a4f3c36b285927362478aa6938b029c84e935a93574eb449c495f927e20344944457875e0ecc2c38456925b46ac49c434d943624b41a689e7075e28644af8ac9139a060489589ab0e8e4eec4e24ac9942e24b250cc34d13ce24b49fd89cd142f1dc44c4c581029a0762496c989143628644af834d001a0a8c49649ff8eee112a4c4ca1913fe27343b88379209e26224ffc34d13ce27fc4af9127135646ac49649ff869a26c44f349c5942e25d68a5873511ae1abe69d944287e705440ec434d869a286450d86af07e64f341a68a1914361abc9e78a1b142e0d3450c862f8a662fe21a6c3f3031a16041a643f394362d144d5874707e6257c0bf8ac9142e271431743f3968a26ac4e68357028a0fcc2d98a188c5f508c49643f394360ebc9dd8a170e6a17542e2873f0b0206345a289ab024616343a3802705b2005c2e6801f0f42493c4ff83f3020a18bc19189750cb2021431c806d1b692d165a28a19063a286c357836721ea0e725a2c367168943d614d89888d5f025c0bf895e8d5b1ab42da86ae9de31a44a1746ab8cc21aaa76ac5e107fa43d2755c24123592606332930c90e714ac4c0812890bf047c894911f25c1143e3d190e888070f7426a83b7110e143c42f8873080534be31a848f17fd323615c8c8c906f20dc4254c0b8846107c1e38ef09787062c5174bb983160a8a5a2c18d22c124be08f874722be34bc4674907a7c24b62462c4d51f5922461c0928c9107031c6ad4877a4ee4d1a2a7ca2f2486298a089c89124fd027604e8bc3013a044c5e0879d168a2ee42c78581036616a496f8ae282270274530809d181600140898bb922422f0c1518ae3118a2ef4293873511062e848d5944317264bec4764113813a21dc5718113181600142a7918317422e4c406892f11e521de089809d18160a8c5e1411394c202769388c0b22a61b2488b869d14c61a14483890b0b02001443b81471d560e04536811321e63b5404e487790ee29b231fc63f116d49de31f931ea4e346cc8a98a6a9817302c930c5410f422662921c1b314d90c4e18e83129817163c5e18a61276e2b8c0d98bb90f424a02201c40300ce302a06ac01d00460354498522994c6124453052138af2484a90ec189074948666b78d6103be354a499c03312650c661b38318a42714ac276520f896e11728c7c06d231d47ee1db8da6a38b01b45e1485780ce215a8c3d1c50916461a8e2cbbf090e2ee28dcd11f24cd1f7e207913688cb119444746ab8d9a184423380b70d5621143ef51b7912a1aaa87ac03d21e946d602781c2a247183c02b912283fb07f489651ad80864bd28d1c04523ed46860168443126546462218a9e906f1d1c41b5183830a30420b9c17310c5416606591aea05f0414803c581030246e260ec52d0e6a244c3df92f89767047c5d94c198532092260acdad07fa401a5f5cbeb0251304606291a098170f7421490589807060c2a74bf98e6a21f25f5c87b22d24782400d28f100112862bf84a108b12bee00682a295b703146ad4a7d822a2d42441d1210a2e44422a7c0c527a1073e2a781cf17d5153e53e88830a9e2fe40be818b15f630644d8c14506a616ca441cc1d0a9e2fe40048afb028e26c460a8735288623c487588830cda0414a2a902f183126c62a78bf900122b2457d454f95b6306429a8a7d031226c42a78afa95b729f40c4858115b6300c60e89b115f60d3473987a117d63054940860109aa15e439a8c0b182245bc214835d10f526ce0a285b2936329f40bf8369136226cc9f080b8a0e3161c971445f8b0e2d9c22f43118342067418849338bc624ca7a7c1510ee20de41a345138c22199c7a7433da16e422c83885b50679103628985210a32186c10a840d0cad44de1098656a247070c993863a9caf395c72783fd1a7934b60198d2ca1cf00340d950dd8be61a5a451c38101a61e6c2b3856b090214840bd41c98392228c35d9276a0db0c7c1b382b924253d968c8919a93e70d3c4f94f6386962ea264cc35506a62fb2636c03717bb19940488b4f8156)) (q (ReplayFast.packedGroup 6 0x15b62ae93d888af115c319863912f5115e502863512e50ab604d81790d4a163c2ea85c503661cfc15687a108ad136e39a8a2288af1a940c68581002e007c9278f4b1d5e3b4c191808516e63534940873521610ab6644809a830b121c48093ad12b905e60c2817901360d344808ec3275a25944ae84872846041408a90a512c106160bc856d013505e604d8185030e026c0c286a50baa17144b389610e7e1cd40bc895b1e9618cc3d0902682f3063488b8178830b026c1a6818512ca259c24782ad129233c444f889924121cd44b0890107cf0454a1142ad869a06144b28967091e14cc04d845706421dac2ba8593113a34ec4a682ad0362136c3bd872b0e6a0f9c17b44db8cf6094a230c9670a6615d42c9889f11320ebc974913522961cac4ad84bf12c1115e1a6818512ca259c247809b064e005c2ea8027004a007c16c894f0e8e0c8c9f5872b0e6a0bcc1f3c11512c1061604d817f06da0e442e285cd0caa026c1f3836d0c46061419380270baa0d9416c8383075e005c00f846100fe487c26784571556136c7fc8f8f06523f7226dcb73210a240a230d3b701350f9e2e985c520e21a5a0c2c09b02fe43920bcc95d12ce174c2ea85c50d4a1cfc34b89610e6a1ea204dc46102f20f9c26d809b030a1a9c357892d12c91abe9d2913312011a9e1d783b1036618ac2a093a5125212cc42b841c88c305e41f384db0136061423081b30c564e946b289108c5724e450c8a0e88c305e41f3809b08c226bc9d2891088c3061404d83e702f211843158965274a2402315c913109234ec31589390302445c4af462ba74a28644068a0e88c324fc9d28a2682f30f9c26d809b030a0d340bc862b08c119f68e5891088c316f429984610b2d18ae0bc84db0a6606141f3809b069a28642308cf128a2123c509446188c22fe43154461913a34ec2b884608c57449c4d645bd891e24fa0bcc4db030a026c8d4834b0ed60c9c1d788150e561cd425f8961235605e21f3c34d030a026c26d83e70b7a18ac19383af0ed60d2c40a872b0e6a12fc0bc462ba75a46ac57d895d0a6615cca28889d1a7611845fc89608b7b0f9c26d809b079216f49d68a0f235606cc4b245bd81360f2449c43e789b6026c0c283e7079226bc29d8747075e244c425889925f2452c39584bf143d0f268a983c887cf136c04d8185069a14cc1f385bd0b2e227469d876b069615d4230877f0e5626aa2dec48712224eb44d444bf8a7e4b421f3c3e717f212fa1f3c7470a660ebc00b80270762009400f93ad0986244c425884f113243ac3b0903928a2189c1f39308897f0c9c489884f21d640e40bc43c9875e005c1d8801f0a820f2425f86a689b7061426d8a2901362fe45129039113641bc8718969224e26d48d5894689b7026c8a989468807259415fc1b3141d026e04d84031e9606141a683a70f4a136c35782bf145223ec5048575144a123c980876b0696227469d90990f021cdc398867d132e231431b862b0db225f42de81b10ffa06a414c8ef6857f17542e2809b030a100c3d284db0e7e3d2c15f8d672742287a15fc34d030a100c04d87a509b61abc24782bf1e960d2c2ba8593113a34ec84c8735140218cc7f546af940a28ac5138a230916488439a86af1139136e26d8a051456289c1a585750e4e449c2028967039e45344bd44db869a136c5148a09091e4c043b5834b0aea227469d880d0f02285433d8583202523161a58fea89b713947a583af0b0a1dac1a5811509f61cac46284db1f75231640a8d6689b7136c1d7900b0baa17142cc82df05d239c47c98f11007a03e47de830a89b70ebc80585ed0be2409c1748f108803047c7d641138ed6162c21481128137061404d8a090a761a9450093fb0e6a510c4ad88ed030244ac44c92f9134d026e2018185069a0f7404d818b09b61a94556848d0f724e9c46282a30c662584200895c918b162c4b48a25142a1dac2bd880d028a307a3dcc581075e0ecc2e985c5273e1a5a26dc581150e03143dc409b869a0f742c584db030244ac3528381130e145c08c91fd128e24fc04d89110c6623123dcc181082626dc28b878923f9100e0c284031d8611dc26dd3fb120111de3ce84da880706142018a0314120d2c3b583af102a1cac39a89591401100e2018971069a14c4a28889b22d24ee40578573085206144f787b908ee449c4da447788ee25a40958d5a8f7314c4a28889b22d2478435193b9015e229c428889d1a762b2415187b89593439c3dcc5730ed60d2c3bf8bad12261cac3dc49ef880625c41a681850a62514444e8d3b0ae61dac1a5877f128e1cac1d7873512b203ea3dcc3af13561ee44ac896093570ebc4ac89ac934704ac6434971869a100c0c2897112520d340c2840312e2140c48541c986fa1d4c15281c892e3122c9d6876b069615d4980889d1a761dfc39583af142a1cd45068959822a2d7a201c4030a6d237625e90468a6f26ac5074403869a24e42e685c50a6e19644bc8a29080621c43d5c899223a45ea201ca290c72121421483dd08da02bc0d9896502fa356c7698ec70e1a100a29bc2bd145206cc4b2817d15b6100e51485370b16145c08c812b135e1d1c20193bf143d1a9e03f841c830b248435387ab13de06144ac8bb913f106164b889f9069a0614564879d13ea4e94608863513c2268c29b848d176a237482f806d080d) (q (ReplayFast.packedGroup 6 0xf3a15fcf8705f63eaa156c2ad1ac23c640f88f22855b0ab40f281e71b0d0ab66b781e91e9908a681685af2661076e59c87351681061658a8735163504c6333832f045102c68888523220d026e14c8ed8812f0e0436380d31002228c3c2910280ab06c48314027813601541988055004e0ab40588097279a0ab401380b1012e01541a685d50b8a1cfc09883130e6a28346dd89aa8263025c2998131141a514444f8899227a0c4c4d64131812e4f3c31740b18162009c15f82ac8137026c02a8027055a02c40d98331141d02c650b80548137009c156809b2352001204dd3e500ab04c40588027055a026c1a6858b0f421e7c4eb89db0a6615d424785931136227c44c911d03b60e8c4cf8055030a274a1d1c09b055a009c058813103b617542e283a313a61cfc39a831d1d590e8e04d82ad016204c43d0879f13ae276c2c293bf0a7e0b944e04185875e06141e4853f1381076e3d0809713ad04c601382ad01360e8c151818b054600344eb40b1813604c40588027055a275c5dc8918826302c401382ad15f60e8a058c3a3013604c44eb8027055a025c058809b0262275c1a681db1382130c9d691d71391076e05882ad013604c44eb834d0916076c4e484bd1d9d076e24585330b160ebca28915b1136227c3518899223a0f2492f899e826302c428783a281630ab404d813103b624640c780b083b70ab404d8131004e275c04b80b0826304c4082809b13b60ab41a683af0baa17140ed89d7091e166485284bf13a5076e2a08998816302c44ed4131a8460e8a058c9c11e964a1a013c2ad0136076c29d80b113ae009c0a38581030204c4352899f13a61d1c6cf91c283b7285c1d380b1804e02c404d81db276e24621ddc747023e221a0edc17f03b50d7e87682ed09e90b8e17082e309f5076e81f8517277e0d7c84f8c031afa0eec00f80170102163c156834d0b9a17140ed82a10552097c14d865907e6115c26785bd037636a20edc017003e02042e685c5073a0c8c0ed865907e6230416d929103750fce4bb922512d90eee1dd815119260fcc39583af097e0fcc15684618e6a03ea1f9cbf907760d940bf82ad069a0fcc4d687470aea498c243940d14190fce1dd817f055a0d940a88533207221f444f81051132456489e855d24ae25fa1ddc2ad01362fe44e98365244a267a058c027055a14cc04d834d075e0ec405883f308c2019c2ba919b113e13fc395850913a614fc21084f90c4e0eea284c0b1055a1cd427fc2ad0a66026c2ba919b113e226497c899f23562462230c5750a660ebc8cd8f65113e041444c911d0c4216dc4e9850d22950fce4e083f302fa24621f9c48b2602227c88e8899113614cc2c583af079244ac4cf43c9919e457c49783fd19910e9639a8a0081631dc41f98585055a1dc41f9856f0a66466c2c7889f113202c44168741229626320c2d13d11c6499a013c3c9069a0ab404d8955074a25942ba8533030a164c44f8899002e009c012801f029a11844b0805522ae253a230c14d0766137c2c28e42874b026c4aa834d079225944b3848f055a0e9400b8027004a007c1b9894f0e8e11821d2c34d079225944b3848f055a026c4aa86a3066225741d284608793026c50b8954874f4f944c843a5890e15cc27f85090b26473c41f43a38136246219cc637080d0cc63b883b309be053440442ad8136277c9f2899682f3139c73540b18ee20fcc1bc91f4813705e404d80b112d24edc4a340b1816205e419c8a29013605142d98357055902c60bc8339145223ec1a683af074e174c2e28a2b0746285434b83310d0a15d43b590f90236226c44e80b127510cc60bc8a2b0ed60ce4514834d0746285421486850b8a174c34b85d501360c9c2c5802712d20d941b6862305b2145c29a93bf28a2289444e8d3b10c249fc19683311f190e8e1a68179067228a4515809b074641c44b443a3891e15d48a2889b20de472c4da83670d5e251a19cc09b031a05e419c83a30f424a044a343a382f2026c3528a25031a16042e985c5142a1a5c3d08a2b0d0a0ebc927900d14110ce604d81790f4643a44a342ada2c626d20bcc09b055a05e43d1818d0b8a0f2487485cd003e0e8c1d2815b06460b9c32c831d03b60ce21d1c7a321d20ad44854339802e007c04088c1120905e619c8179055a06cc29b433982f200341568339064e009c2ea82d901361e7c74f83a306523ae21d1cebf01350ce6156916301350ab60bc814501360ab41d18a27001a16cc1ab81cf127e0a9c19c43a382f20d34315867d0746123c1d783a70ba6171434b811b19e2226c44e906f1a76472c47c89a90ae602c4372c76b11550e8e1d1834d0c56123c0bc8cf1113641bc04d9381069e1abe18e93b487470d34315848f02f2003404d8cf1113641bc1d1467d869a18ac2478179001a026c678889b20de1abc1d1c67d091e33c444d906f27020d3c1d1890a8d5f33c444d906f23962284465800d064e17540138a1927563d2c33d86af0dca0a2419c82d91d3a4e041948eb48d5f18cc22b906d134d18ae156817903661abc3158d668d5f026c1568179023606cc0a28017003e2d144d783670d5e05a449c862b015e062415380eb073a0c8404246af855a026c0bc87f711321abc39587308d5f1fdc44c81b3141e161c3578731a41225e483689388d5f0ebc39a9141143d1a9e1b387530f2a) (ReplayFast.packedGroup 6 0x106c2b2851d04ba05ec24d8190817f02fc0d18248849b02fc0d182490ac6146c13182670f35084e02291e8840317940f1860f0c7907ee0fd811d09ba4c0c67085f1007e336c10b808707de10641858ce3100a0f641df8443197107ee66381a3017e04740718248823b11cc16f82c519c632c41268cbd00a214642b0847b03f6335c66d82010426047401881a714a22954402848b24a90b7e05f81fb053a335a126ccb103f6335c12f8cd303c200c412642c583f6335c6588031058a097c66981e104990b160fd8cd719b60b7c10081fb19ae1c2c66d8213023a158428c8559093a11cc66384d319c2137c1f784d1099e120430b82c50861137e2b285610a3214741a68439032213340bd82650901134e38585610a32103c2fb87df099e185c240449d83f622ac66b44739962078466981fb1146335a100c20119c909360d387fd216e18fa100ccb1006207ec66b81ef034e20143e4820119c61ff485b80bf034609343288250849b01bc028863f197908061ff806f00a2014c65e825f19a507ee658803103d6069c3ff882303f6338c100933919d1080665881fb19c600c40f581a7100e225c40287c9040233942f286dd07fe18f424c860f197a09e46694201996207ec671803103d6069c40287c909ba185c10088c5033a0054669805300de0fbc1fc90ab19c1080614480bf034609320fdccb1006207ac0d387ff10461ff485b82890906137c1f7849d19ca11cc0fd8cbd00a214e4269820119a5134e14480bf034632bc26993310c2a184c0df8291023e221c4638d6d049507ee658828909be127467284730de20fbc08e847503f6133a239ccb10512137c24e8ce507de11cc67444df996200c40f581a7100a1f2414480bf19b6068c24c8cbd049a01bc0298cd309be33942f986fd2195137e66b8cb904f233a4369931c893b02fc0d18651049907ee06f8cc6823b07ec08e8cb08937168c676411d99ae173c08e42018de2336c100865a88e700c40f581a70ffe208c3fe90b719b6401466982010c3a0b1467386cf05210b162f986fd0cad047601881eb034e201c44b880510f21f243e987fd216e163c657856109a613742ac851119c6169408e8ce5058a0fbc1fc8ce10bee0f4421c845d19721bec94580a70c0e187400381c319a50b1666d803103d6069c3ff8823100a1f2424c806f197a014c66982010c3a09e49b68ce919ce1b34148411d83d600c42f286dd07fe126431e8641093601bc24e86090c1a182c29d8429023a2224438847283f732c40188cdb09be0b140ee821303f6069c6728cd3100a014c3e485cf19c60ffc5ae8cb88b9f173c676465189ba0fbc1fe8ce108a6419226fc0310d92194467385eb09be33940f781a7100e225c67686f70e1a33a467186092681137e2ac85110e121c2c2d242c589be33b42e78cb100620b140d38ce30ac214643fe8805216e1f2431f8cbd08f601445288a57091a01ba31fc26704be33a49a38cd28c77185c46245cf8b46331a26fc29d017d0b1665885190a2207bc0f08ce519a6196c30e8c23083902fe66d863b0b9e07ec669821319ca137c65880bf0bde00c4162863f2059173e162867489bf0b1431d8cdb042219d2162c0bf0bde18ec1628ce503c6334c12f8cbd26d632e2162c1dd19da0b1431d85650ac6158426f84e30a361c2432d85cf05824f7466981e1196201cc06c807923811c0e26f84e3033a017401485650ac201fc06c80a0858b18ec16f8cda817f0b1431d887d19d60b1426e80be8ca315642888703245d0b7e1ca8cc6858b339c675863b0512336c2b285630ab233b41cb800505d60b7c66e8cc519b20d2445287fd21aa23e41a58f63058a14ec97c90f311c20604428865115bd23e62b1856519b633ac16f834919b20bac6628cdd19da0e5c00284dd06963d8c5d382c5244a2e92471c5650ab2058a31dccd719ba336c4718ce503da19d41918005070a337c676863b0f1e33a231dc8e319ca07b42f28cdd19b619d419180050352201c44b88030fc61ff486a8caf0da61824954863b11f21cac17582df198a336401d80f90696042c16288cd02a923e666e8cdb0aca158c26e855919d60d2c39a8ba506920b740b148e399ba33b466d88e319a6077c33a8217064632c40028031070a337c3c78ce9200a202c3ff81a691c7337466d82010cea07ac658935d061a337c1c2831d0009231627084df0be64852455c0e9198d228e2b1851b27b921f63818cec90c31b74148449980a201ba1a1c3bf0686126242bc05708ce213e99a883f90221f7405b482f89ba5102295c52b229120268738c5e8f530fe48c847a387de47da3c2c667268e428c11546ab80ae0234355477f8b02493a398c73522dd1a66535868514c519f637c92948c5700ec7e1418383064b6222bc57908ad0d3601f834c8aff14ec93344418bd2110226cc0e3168d0f3e2bf83ce804b15cc26c4011804a0042310c245246116f60c493e08b6f019c6964537808626ea21bc37d105d027e04f84368a5b4e640134509a326009a27fc31f194d13ee498921a89f3047ca2544f58a721a62034c49700d113ce2c38b60897f0dbca1b447182fa03c222bc52d21710fce21c84f2879f062c6e540238aee11c2008c02300210f2629a9172874f0454a2c43a38b0e1614863434d8be247e40c94331866249bc0ba4331806e111405343138b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ae41c98aab0316324c61c8727189530e60d98c391899324e3938c3a9873203491e90e287272aac61c8393162d30e65558c390727062c1c94c3998be06cc6394aab955630e45208a3919260d3c3428ff10d3a240451988fd101a0d444798a3110a21dbc37085f318b228b2649ca39070e212469d880d146530e661c81b319261c9c5464c939872324c1a98a8e99272a3ca2d880c98731c9c5424aab946a30e454981b315361604649834f1a2232645558c2b06ae49ac5fd4aab9556132c7f14c99973230ac2bd8145022631a2649cc2b28b649fa2d6c18b1d710e4e2d692e527fe324c7ed82a30725325e7f890651fb5324e2d692e527fe3f6c62d8c61076e31ba644c6851621321e0c68eb898f349fc5964c5d967e1a145964c3983223ae2611c0c9100a4d2c7244c1f9c0a1a747368035049a092433886970bf617f47fa8fdb09ce31ac59c87271889093694d85ff1e7a4c1c048824d1fe530662c28e05022a39b4a1d80350d2e197c3388f3d01222b04051487990f2317a287cbd90d0a2f221c9d35f16210e3e1c78392817b02f4078438f8a1e0e3ca2243939d423e9c1c98f988a1f143c7e74c1183620ac410e4837823e20dc1c34c0ba2962b9a1bac6bb039d05460a88374964b1d1c5924c038516300a603d2cb071501ee90b84b300f6302a601d16724111efe1c387bf2079244623c92c48b57177c4884397872e16aa198c08d066119f6070867c86331d4c18c49e984de49ca359c3b10d6523e601888f89217112448544418066110200cc5e513d1004600c8010925f14ec497442da7f610b227fc37d09fd0eee29d83ba86270e043b74117822e0c4a359c5c50baa1aca5ffd1090f352fe61d883b3068d1dbe3b7914287eb08c41fa4bd180da351a5e3c37d12360c445704bc5a18a2b825ddc4872526473c8a242bf857e3c925dac53915b52ebe1a88ada975b009c95b4b7b8b164792359c6b3076648d40134b7396020edc581421b8532086a5b0c1b1046230625afc2591e792d4e2978ada969f1e748924b4d8d2a4caa5a3c3b7164d0fd65d783f481e70f7424280f28f332d1c88347978f321e5c2918f08968f0de42918b52968b26bc33a4b2b9a864fc2570c6c7004e433a19cc48d06712b6e8c6926695931c4c2d1871094bf0df45b780d709fd28360f8918094171b647634871856a1a444384a018da23d5a3e7c48d08d11b8e3a992008aff0d5ca244127824e02ec959439f856a0e7a287c3991d6112063e792f8868f1204013423d84424d6410e418f84623d3a0bbc1771656297c62e850f1872063c64b8c9b0aea43e444f911d1132226c41a853306c21dc45068a0b249205340d582c305aa0d1c60387470afe44f48af81050e5636bc444823d16f61b8c2ed450f9936063c64b81771656297c62e9455113641bc8e58c0706ce0c745e3800d1f2d05de287817f27c22834505836d028e05fc0bb90590c4518e61548870831f063c287cac918b9063e0c781871655063e64d8a0118ba03ec2878a0118ba03ec0c78adb0b5a31e45708b7b0c7245aa570ca0118ba0c8c56d8a0118ba03ec0c78eae95b728043d08c5c9593297c5958aad912203ea52fca5f18724f945e34a5f940226c464b4a57831603ea500cc9b07062ee407d49ef87062ee24f6c00d054603ea4ebc2530492297c21d49bba1360d7a19cc53900da0ce24dac491260126be6ce8f0103de3faa4d5c5351ec926a62af8348933f1d1c5ff429583ce0a524c3c0530c1e4a6214ac295265110961d9842492fb156c2af80a0918b0ff4462497b83f218745a649798fba209a23cc3b1076611e4013497785a6435a295c5770a5525ce8c38bd1178a12445dd44258762109401346b38d7a009c35949718b1627b2212c4b108f5033e067842492db14cc2c943158a3a146c18a495f8852008a4aac14d068d19562fc865491131b143a887688edb1db4390879a816702cc743888906563a124a7c323010d1e462b38791090125267a681eb1df524fe2ba880d092a479a498d11d09f204142bf492d99322bf41a88b0c86f704ac1bd91d892231b2c9ab490b8bd200e41df48fb8bfe091c8d6845311f5240e9be87c491f7091c3f2907f0412108a47cc5e503de40b2470c05303c201ba462c1e91189231e04881e10f0923160169282915717e41048656914b009c95548a38a5e49b23b7c76d0ede433c95c48899d0e3a5a199cfcf06663e2a43ec19d033e09fa199c3331e79185630a8d6290f31a1463848718f3e4a223efc7471dc51c0e52f87110bee17d487646518026020a320c37d1f9d185630a8f2a8c7f09e479744f58c6e13d230ac1ef1db90dd61ba91d88c2717dc82d460da17a0a42305c6cf0cc2112434340a78892029a303c56109ba156473a87e5081e11722e7c1e7265116e602b8195216e1e9c2dc933089bf1f4c41944d383ce3464994449d867a1f3224dc5ef061511ce36993168863199c99e86d30c12207c42286a885bf4cf49a5881c858b015c05a424da1924cf20fdc667169d068e021820b00fd047642e87d5015902fe06b87f28077336c01d8ccf05ce238a01dccdb023a07ec672803b198a010405f821110de1c0c65e8cd303c6183c02b92a325ed00ee663824d197a00ec0fd8ce5017e068c66981a783c6183c02b92a3034d068e08e80e319b60844043839503f614642888703008a) (ReplayFast.packedGroup 6 0x29c24180f502fa0ef47ed909b1e0207ac23e88050fa61f2405680a30922001c5ae447da64a3c021dec3f908862c740068c7c820303547ae8e051b3a029c2c78101077a3f8c26886fd0dd61b247f58ff303e210347ed909b1e0211069a28018881b07c498b8f3d005a0ff42f1933b130e22d479787c9170a09ac72443bd9eba38143d48fdb21363c040f582bd0d920a449a98824857b1b8c24a9412820338146ce80d51eba029c7f887510d9204047f182bd1fb6426c78081eb268a475215ec0a71b3a1d4401683b5089217a454f80ad18c61f547f587bb0de2182c7f941019c0a3fc42229229153e094c1fc850e81ab035415e91a31fb603547028101057a1c147f186990dfe3fac12b803907ee178c84342bd8202035470282bd1fc6039c04382111f4d0af67f884830d320ef406c8e49011a0af47f5870f04c23cbc1578fdb21363c040f18330855f0fdc15743bd8d32021c1588a628627099c72442bd8de64bfc7f98fdb007217a4155c0ad212a400a080c0d51c0a029c2c7813d1fc631dc34c81011fe21b8c12b80e301b2056c7ca80411e0247dc7ed85f126420fdc7f582150be622cc206847e827b039c268410181aa381405384450d3a1b8a06ace0501aa04047f882ab02790abe22181fd8bc64c8209ecd9d0e0a3f8c37f8feb07fe2a7c2218fdb213626bc1528a4c82031b246ce80a70b1e04047f1870b0df23fac7f9813d08c6132415b82bd01c2392404681fd1fb6426c5a241fd8bbe112451e413d8cc23fac3048d9d027a3f6c84d8f01135e47548db87fc827b1984304893b236e2152080c44502020aac54f4101888a1b2401683ff07f23fac7ed86f321363fcc78086610bd629da06acd9d1c0a029c2c7810103fa3fac06a8fe309a203a4070815b1c92014409e938b1fb504f67ca8d9d07fa3674780813d181d0356702810104ae07f47f58d9d014e120c63b83ff01aa12542218313154e3f6c2c2909b0bfa47dc7048163027a05942b48b7701ba11f415791c881ab00b405287d120f621648d08fdb2136035212bc091011a16b20fecd9d005a029c2c785f30d3607f479e8f2f0122014c1de8fe309a2131c07084631c9202dc12b87d8877b029c1de84950922110c5538fdb213604f45bb82af17810ef66ce85f303fa3cbc029869b1e7a02440cb802d014e02943e887cd10b21f1c37183bd1fb6426c83291f7027a059419e80dd1c910ef66ce83a907f20ef43d383bf00de041c2f6813d1cda0bb47fa41019b3a38140538ff10ea204043238fe282033fc422281011fd61b5c1ff8c7a82033fc4222802d015a1f4483d885908823f6c84d85f71e0207f42f5810126351d462c784d11fc61114371cab1092e2a7a34ec0e31d711a6622284431fe2468c7ed464781d23ae22d6cb5f1c910e3e22284491fc60b062088fda847f097c797413d9b3a3c044d781e10be607f479740cb84e63922053c23f0b5a08fc065838f20f2029c64382c1027a3d72053c5810462029c323814d1a2642bc2ff82488c8f08c4127451f8c3a2192053c2311e7a053419380a7048e38147808091006e432411340a79e7a3fc44548819103a41ec42c87d3014e0fbc12885811c0a058c48582ed1fb6499473a40a7810e36740538f010bd600c418540a7a13638147ed8091005a029a1c7c23f019641e41c7450fa1363f6a1c7c0cb16c21a7434c8ff0862711142218c96847f032c83080cb27ca143a06ac8f91e01032e06a883701aa1d4406541ffa30a3cba065c38f0d0203540a3838f21a61aec1c0917f012e1454291851f0f2e009c31180cb0dc60a9443e8fa70626191c38887170d2217f4264823f084207fc13f484998c63faa1c7c0d5071e20de0c08eb890134f849c44757846625f21c7c757071e1d4406a47578c2603523a8c17d1d71192e2498aae8c27051c04b438f958613347f18ab7155d04060f08f2e81ab04041c780d51102192a06ac64b21d23ae406a8a970e4e2a3c0d98be30b4b0d5441b40d5a1d228cc874833f0d761b8c15280d51f4e43a42c08853067e28d437182a510120e1c4258899109234ec01386bb0eae42fc28a87410ea21d342d28a5f0e5649943098ac91de241947ed8c0b1679184e313861327de2cf47ed4757867e009c2c088530eca191c7f58ac90cf621c47fa926520ca3f6c59e875717ca25d40bb487185d64622404c33f004e1aec1a789f3125a0d4443e85150e821dbc4ba870315ed1b8e1928fa68c973ae43718681162e2c245a0853b1a22345457c83510e8e2ebc3df8387020a1cac0ed8847109640d444c911d125e2c8a2bfcb7d17150e3e64381010c9620248b1838f0afe306a1c7c1b3071d192e3258b231f4e0c8c56b806d1b3a3a544a7464b92c625941b5876f0c9621c45744b4783662aba59ecb31168e2cf25b9cb73160d2aae78093251c09297e5218a3314620d443a387be8dc71b8c404cc3b03663132371c6e30e4e31ca371c72710111b861308f2e8227439c55741019d72044c080818d031228fa089c10102263ae2287c69d0a1e3fc2089c18d03122b0c0c48a8b031234440a28aaf036615ec93f811311ce41bc8e58ca50dc6306a1c7cc0906ae0e3a080c1011d710e4e39a9400820330e41c98aab031625944b18b09167e31e462e88f111e63fc408088510d3a1b8460c8ad7053a2ce460f852f020a499c52f8af89873)) (q (ReplayFast.packedGroup 6 0x4747ed83af01aa0fbc7028ff1014e104402292ff071e3f8c7f586d70bbe04040cd86051cea0e8c3348719156201cc19e46698c0a3aac79e8115066302443328e6d0d0e00d484b41019fd63fc47f186d71c0a3c043348f2f0202094c38c8bca82030cc4080466983c608049538174866300dc2ef83310556078c2d6c6e11fe5029e70280d5023a3f6c7f88335014d0cf608a908e866b39d4126c3a71f4d029e6ce802d07de3c040538f5d03d647540d6c8050fa61f2499b80a2814f3c046ce802d07de029c2c781ad1fc6103c7f589af11f220143e990f11c9219f47f986cb263906b678085eb1b3a00b422282ab015a3fcc3e8907b205a07744d785f70de6430208ec0d5035a0fbc08e833d1c0a3d7423e8ff10b5a10647f58483014e163c34e8f3d01220cd472480db049a10c47f943358bc60244990843f0ae600e46888d1521e21f443e687b110b2422c2e783c104564cf492d8f2f244219a47f9889b04ee223c19a8fce8d3b17fc34cc0430c7f09140dd820b1f4d16b67028fe30a1f110c01c823f015a16c42f187cd1fd6422c81484b1a61a3cf223ec3ef07790cf608e81ad067a3fc41ecc5ff048e46b219ec1ad01aa0fbc702838f067a3f8c20c8feb12160f6445e85e9014e163c99085ab011a3fcc33e8e48855f0234157433d92160f6445e85e92642400c048808d03833fcc0658f3c823b06b4702803901aa0fbc053858f1e0217c408e8ff103823d7411f8fe308323fac00c81ed100a201c3e9889721e24cec7248ff301b609363759294847f00e4221920b0159070670280d5035a04747f882571e0217c41f780a70b1e4c842218fe30e0a10647f58f171e7a07047f9824d067a078c11f433d8cce0bfc0c9424d9fe617c4702803900c7018c72441c18cfa09847248f2f03c60cf43fe8192823b00e41f7838f023906b670280d507de06b47ae8d9d007209347f581f10bc607043e890f101463924003809100de3cf43e58273112e4cec7f941c183e207043e3933b00de12647f9834d80a618fc724424d9c0a03540d683ef1b3a0d3423e83bd1fe200e437e824c88fb0fbc1de8ff10bfe00e47f18443015a1f443e6885921160efc2d8930d1e7a19c4122869e877b00e4224811d823a242a1a6ce051eba00e478081eb0326303c4028007269106b606a81ad069a0ef43828f94881b0ba47d343bd876a107c37f8f94869b381401c80d507de3fc4224890b10ba1f5487880ab1c9202445af41ad9b3a381401c80d507de3c042f881ad1fe2095c1a68fe304ae029c2c783bd1fd623e43fe880521161f4c8788e490cfa09647f9933d1e790ef612b80a30fa241ec98f81e111623cba1a6c443264106b67808d9d00721124485834d10ba07843ea8f2f21e2040612f8e4881ab381406a8f5d020206b47ed909b008a4bfc7808feb006e006440287d321e210347248fe301b6437a0d6c10101aa3d7470281ad077a12c423e44c9811a173c02b883e8963010c36484b11fc61bf43758feb1fe613243e687d32116209c2878e4900b216b4305c0db010516b60ee82908a1f17fc33f8f3d052209140ee81ba89931824021803921e2392402c80db010607740fb8f2f01461d5414844b180721a6420687d10f9a216484584b11fd6178c1fb83be89631b9c8148ff309173cf4048933c88fb0ef436481ad1c0a00e408080d51eba3c0423588050ffe1f4c411840d1fc61bf47f581ed052111ae78085f100720c2a1dec1ad1c0a040406a80a70b1e0ef494d8f3d08d63f8c24584d088d7024401c840d055e1f347f5908b02ca4cf47f943bd9c0a00e47ae80a70b1e3c041de88050fa643c4724840d260a3f8a206c69901590ef60c9801903ba077c7f58f2f0be644b20d6ce050072040406a8f5d014e3fc42f48449077a3f8c20686c908fa132406d80e5096202b4724815b0fa21f54046810510b21eec99081ad0c161a1c91090a50cc6226c8b4846b192913267f885e91eba00e4053858f0992143c72490f10faa1eec30586bd1fe5143e021805925aa083c041447d877a3f8c70280d50202094c23e848b81ca3ae223ecff10892298a206c3bd1fc638147f884490bd203547ae80390202029c2c784d101b602b472487d10f9a1f5483d908b0f7642443058f3d1fe610340b28feb0db246141368f2e82cb185c0b2440d86163c021dece051fe211242f480d51eba00e408080a70b1e1b6c15580ad1fe61f443e688590fae242c24583f71fd6185c1de840d0086083c042804f00b2143c724440d84a61af44b943bd9796094c0b2c20f10c9040606a8f5d1c0a36740168101077a3f8c2068fdb21363c040f585ad20ca47dc0b280df1c924dc423e45ad9b3a03547ae840d1fb6426c78081eb075e0ef47f181011c0a00b47f891d5100a1f4c87880a31c92024406f8f3d02b64ffc0cf8049021e4ada206c3bd1fc6367406a8f5d1c0a16b47f8869d0d921bf43758feb081a3fca34ece0501aa3d746ce83bd0b5a3fc47f18101005a029c2c784c708c61a7494d8f3d0122028c3e6908b0fae4cf47f984751c921b8e02880b68d3b38146ce802d1eba3c040f585f1184640b2323ce05005a3d7478081eb0be24b9c05645ad9fc600b4053858f0bd2112405687d10f9a1f5442c87d70f7624cc3058feb1fe61bc4263846308ea3924028850f811a02da1dec1011c0a367401680d51eba) (ReplayFast.packedGroup 6 0x32c79781e302ea3812031cff11fe6020c053843900c617e470281c11b3a3aac79e8091061a4cf20e0c0831c0a3fcc0538439005a070410485f90cc209541208f2f037641fc0ca8611008e3f6c7368fa7075217a417482db1fea3e2c0ffd08d0e3e48ca031cff1014e10e47808e05006e018c0e0cbdd1e79018e0418ff31fe2018c6ce8e05042a095479782591c921aac7f180e70832021a031cf010bd63fcc04181ff1e7a070401885eb04be018a0ffc5eb0196070679781e110ed032e12a80839eba020c7f182291fd61b7410182ab0382032c05384391c0a07fc79e809101521f343e9908b104e22b414881dd03ce3cbc7d3805d26e609dc183833283ff17fc021824504e606ec72481f703fd08a610182ab01063f8c0e080cb041e22cc70283ef082e143c7ed42039e023d741018feb014e10e418442039e023d7405380cb03820aac1018f2f03be10e41148f3d1c0a00dc05687d10f9a41ec845902d0b624c32101c6170be6067410188b304f212c2114c2ab1eba029c21c8e05006e02b43e8907b0f6209cc724826d1e5e077c11442ab9fe6029c21c834d055607042ff869901950d3679e86671c0a4c34048830d8b5a2072184c30d1c090aae78082ab1fe63d7472480831fc6119c36a80a70872381404680a90f9a225435642ab81063f8c7ae8ff30daa029c21c82ab1e5e077c70280370c1a02b2155cff3014e10e41358f3d1c0a00dc0fd422da6fe4cd2041c1c1045a17fc065819b014e38142298fdb00723d7421c82ab1fe605947f585e306123cf404880ab26421f441f787b101063cbc2e78e4908ea009c13d876e8107010c0cd805d03ee187c0418277094a2292184c0cb045a0aac7f981651fd607042ff8043014e38142298fdb00723d741228273037639240fb90f109a63cba155c1c1045a17fc0658043014e38142298fdb007210e40fd863f1e7907ee04881fa845b07040538e0508a63f6c11687d120f611aa116c22d1fe607040538e0508a63f6c01c843921e202ac724809109b108b60e080a71e0238142298fdb00723d7421c846b0ffa201485b87d321e202ac724800701223cf41358f2f03be4cba0e0cf5d014e10e47f8834d1fd61b642ef81c11fc638141558ff3045a0c22155c5df0b560aac45e80030b5b1f4c05444d984e63cf2116c22d1fe111f60f3829083833fc41a68feb0bbe3d7436c81c10196029c21c8e0508fa13647f9853706133cbc0f3860f06123cf413991851c9113667f880a7069a3d747f586d90872198430484d888fb032c23e82c089b316ac245d1c711710d360e080cb014e083c1a6861702ca410422d434d8382032c10780a71fe60d3438a845b086b105c32d434d9fe23d7470280cb0382083c02180a7087210641a68e49011a02a43ea8fa70f760ba480c85e71fe90d3602c860a82cb10640b2430d806e410c00c43098cca491c7d8422d84f209b47248f3d0cca41d484841c19fe23d7478080a7087238140e08f2f045a3fac36c81ed20fa19843328ff304da3cf20e0c0371eba17ac053843903be47343fe8805100e422c3e987bb13020702116c0cb1e0200dc7ae85eb014e10e49ae8fa7061a0c1c7e78f8b06161ff4402880721161f4c3dd822d038343c480c81c0839700b404689031709032e06584351b3a3d74053843906123f8c702802d015a1f443e687b10f8e422c0e5848b1fd607c41ff8b5d071e0d32245c0a7086a032c7ae8d9d061238140168439015a1f443d887cd2116072c2458f3d261a16d426c8f2f00a6070e0f281c289b3185c2ff819b04f207e445984b1a0a209dc452448b8196029c21a8f5d1b3a0c24702802d087202b43e887b10f9a422c0e586e70c41072e7028d9d1eba3fcc8028f2f09163fcc7f1824504d6392407781cb08ce2992184c0a70872114c7ed8e05006602b43e887cd0fa61ec442c908b104e24cc7f583091e5e014c0f290051fe6136479e840da61a16d40e143098dfa18740fc8308819710d46ce8f5d014e10e47f88e05005a02b43e887cd0faa1f4c3d8908b0f76209c4c08f3d09621034702802d014e10e405687d50f761f343e887b10fa6209c84589811e7a12c47f186db261e09b479781e52662032a206cfe31fe23fcc80185e7081a3fd2258c43909623fcc26cc7d7005a09cc7248051011a09b479781e5037e16e414680b5023e05041aa872e8963406480285ab0bd23cbc7f58fdb0c3a07e42078e64886b36747ae80a708723c0401881eb086a38143238fdb015a114c3e887cd0fa63f8c83d87b12116209c98f85af0b624ce47f984b104e609b472493311e5d10d66ce8f5d1e0207ac01880a708723fc48e688050fa602b4702433580624d3447c424d8bd217420d6c40f213505963788164827b00cc2f18499252e4cea08ec70b083204f2080d33b0f5a0a4206acbb70051029e08e8fdb014e0404109824d1e0204747ed810125fe3fac70280d508223f8c05382130b0a01141d781ad1eba07b436e8440835b1794702803704ae028c3e8907b205a078c7d38f2f033a017482b84d902c1040608e8fdb066a38146ce802d023a3f6c05380d507de3c040808f5d03d606b4555438f805a0cf68788435093104066ce85fd07de381412b8f01005a028c3e887cd20f61f1c84588f91fd60404724825f11c23cba080c6ff0d363cf47808e05170a19fc0f085ac814f))) (q (q (ReplayFast.packedGroup 6 0x4f9433182b30312508c2de83c3020a0b9c08693b10cf602f40da86b517aa2bda0dacbe7036a2bba05ec68322161d1c2ba927516762b544b086351a5e267c599848301791a0e35a9275160d198e2c788a30ea2073c5378a31028a1dac9f8889d113e226407d8d3b0aea162439a914b1996397c21e86830d3248243bd91130e861d14084866312d61fba3a8c74706c600349f8889f1132452c3b08b3b0c6a2b521b1c36301f51cde6268be906c63112397cc3f0b7230da394d2c91ecd030e06186388e330b9c8bc470f88a6094a2bfc57f15ad1c160ae8b7e8793500c1e44703a44a03ea37fcb43092e2c9a37cca31036629d20a9c34102a5137e29a811b0fd643e21efc53502361d8c87c40ab804e032405542c9937a137c16443bf86220f7c1df8828834b094c12781b90349194600d86508157171405546f3819a13ea341c7370d050da60d0819b05e1033e1b480ce8b634ff449a42f58d963dd2179c2f51f6a0bca171d07f05c515f650688ce85ef07341368bfe85531cac17b40b1816216c47a74089855202220fec57d03f9072601690f0810707c4041416d82da0722056c1f701591ace2ec86b28ddb0b740ad44fb97f213ea370c1e9130d1b7e2b98bba8d5b23ec73a46ab83ce448a34fc77517211a7629f8bb289ff1244548412789fe2dbc0938c3c8d3715d4595446f8aea11ba31fc63f0cca009a237c46f25611a6626a8579111519f61bf89a2877f0b4457040898d760dac43e879f0d761b7c1b580890ede15741df43cd8b060f32334c3810d8e034c40046658d8e4d8a301c60301f519661db8b7b1909191e8fe8181028e145c8be463f86fa1dba318c7350af2452c47492b088eb15e423a4621822a03ea30ac05f0101183625994168c17043495b405f80b6017c82e450d8a7614944ba88f10a1a4832301c53d0b5d17b631a86308bd715e433684e9020a0ed46a545e791da1e022e8c1b302ed0e4e1c9846a8b9709ac46045b980da21ca2daca89153916c6139909e819f4a7406745af9766212c48945ad8e6a05da2d2c5a514b916ae9e180fa8b4b4fec517451395be00245d4450f818a172a26cc7270b4912c63748478894b16049e544758af605da235c579225d104e0368aa887b300c40f783ff26f223e21eac3ef0cb10e6e122907e845308a41cd43bf8a2a1c0a0ffc6c7004e067c0ff439b9fba36541fe8fd0869b161c798434782b6058c0a38190866710648cf40cb81963ba46b881ef1ead0cc60fc84190086506a06ec0dd1d6d0c4e02d88e4861b014c5ae43098aba429a160c55f23c50aae2fc90c2815717541d98ae10155095e7908d7f03c23be2114c2291fa60ffc6c9422d81224c82114c3f707f2365a104c6150412078c0f48d5484133bf46cb81e11e5507fe138876e83fb14f44dd41f385b61ca20e9c5f9218107068d7841283770ff424c40ad80864e12054c08d03e5000e05480030159065e28d85630f2505960068a58827b422c28940d583a60352065c0cb1aaa07c477e40cb83da07ac6cb40ab87620d1a053c3ef07a9020e1fe813c80c7020c03181650dda19ac053824721b1029e031808302ca029c21c8f01015607740658d9d04c23cbc0f18feb11660fbc20b8fdb032e00fc2f883bf1e7a21743ea81c081973c040f086e081573c040b280630106029c21c80ab1b3a065c79e8e05006e05d43e8907b205a064c2f28fdb1fd6085420b88b281573c04031808302ca1bb4053843901563cbc02981971e7a38140ba80cb0fa23fac3e385f30c2e2d741f791371f4d059604180a708723fc40b28feb0bbe38140dd81ff1b3a3e9c0fe8fe308b61b5c3028eab05ce0cc479e41fd80c6020c0ff8d9d03fa07740538ff11c0a10e4073826704b6392479e808d26b620743e9908900720b0404341fd8106018c7f8816503fa3faa0ffc1651fd602ac79780a71c0a00b421c81ff1c92023405287d10f6222da0ffc08304ce018a0fec2611e5e183c12d8f3d0cca42ec18941659fe2018c04180a70de6185c70281bb11560594041806304b63cf404880a7087200b44e241bb814e38147f884391e02065c6368f3c832f020c12d806282cb36740b2841708b502ae03182610105018e04180a708723fcc03180ab07b236740cb8feb03763cbc0f48e0504ae00b49bf934683e700b411641bb832e3fac041806301560f6412380a7087207cc83f8e051fb6318c12b81fc832f020c03180ab0bfe091c7f980a7087208240dd907f008e3f6c73683a904523cf40cb866705563cbc3088fa705d20b6c7fa8f8b0bda07fa155c0631162020a114c0ab00c6020c37f8620840705d4937931a8197029c21c88f904062012055cf011fe6020c05384390156032a101c7d3038305d470240ab8106018c7808ff3014e10e412c8e4904aa3cbc02b8e0504ae00dc05587d10f9a1f5c0e08fdb08a63f8c23380b6838341ec76640cb9c0a3cf412b8667158205d2031cff31fe2020c053843900c63fac2d588b91176422c42c80cb03823674103804304063cf433f839b1c91080e75586030c0a3fd47ed908d1f4e0b9c73641c19fe6029c21c85ab117a1f4c45c90b7038222dc79741c18106029c21c82551e7a3814048802d0155032e7f980a7087216ac45c908b216e020c78080cb1e7a19fc724825f1e5e078c2894175806e4222065c0a7087216ac45d907b1e02) (ReplayFast.packedGroup 6 0x30c562412d81aa04b20dac153035615d487c889b017a0d9c18882390ea6030c4a38ac7151e1dac0a2829b036a2aec24781db03b21fec55984cd28621a1468e89a083b7054c1b380bd0622251c2ba90f903562a3c14d81b5157605143b5889d0b1a03ec34c8971084e2acc8f5874f017a0d9c18893c1002206dc06a88d3063106d65db86c7133615742b5849f0de504e669d843d065a11aa089c105022a18bc07d40c3836a054c1b280c302a608e40da813906ca0e0c2998575001a4fc444e8d3b27ca044c0ed87fb0e5628e43728a3283b70e0c0a98365036a08e409c800d0aea14cc9f8889d1a764f9419c8a39146603ec342876b0c5906d60a981b503b302f40ec41b582a608e40da8365017a228c0d582b5167e2c240ed8b390ed6059446b920907ce2b5a15ac153036a06ac451823906ce02f45618a8b01f6046c3b581450e6a05943fa88d702d248240578a55053650ac34a83be82cb1cd42bc85870c8634ec0b241b582a602f40da81d9822a0f348c488df178d06d60a981ab036a1dac0ec80fa847302f49e241d98a664fc444e8d3b0c8615d42c3873502cb059433641b5827200340a9836514650596274877b020a0ed433d83da827304e40a9c16502a5042608481070f5d054e1ca815282bb0e6487f415382ba2b140ae836314fe14d49f8889b20de054c1c681b51619054e08a80bd0676161426e814d21061dc41b08b872202127c16a82d303b208e487e867702a61cf4976941882bb0e540ae8a7b02ba28fc1b1815d017a04540d98aaf22022a2c1ab91cb09f21fda0aec2b502ba28c215ac53306c602f40ae83cf0f3e0e7c1a782b527e10f3e299858527e2227c44c911d1766457c467853f0c4e019c9b2865c82bb00340ae436386c62b141ca8363079e29ea1f3c1b1285619ec9999146879f0d8c3a380fb147e1cd492981b307420414557910115150e6634982c086c70d8c1cac17f02b90d8e1b18a4306c629fc1b1838d8c524f94547436382ba00343818a30856b24c444f4165817a1e844f3415d817a0dac7cb4139817a47ca099c5730ae205da089c15d165d030e5a38a3e817b030c0bf80bd056a4b02061c113018602f415a8e17064628b4191831d27ca04e40a2813316b22e2c1ab853b09fa04142bf839502b504ce1918165026504e65b4896f01120d8a061c0c30227508c05e82e727621a4415a83c30a5a509a061c139017a044c52180bd0272044c1ca838d073206345598943128e2b142bd890909be17042e186910186104a089c395071a0e640c68113147223f44808a3f0af6242420285c10b861a440618a36822700340894395871a0e6415a85030d260f0c12989090bf218e209cc0bd02670ad465040cf989a04cc58440bd817a05fc9f08139276e250c4a380ce827302f40c380bd276e02f419191ff20e204e41b283830e0a291c52a8a4f1ab21f7a1b1cb5516ca48945b14139817a061c05e93b7017a41c41c18139067305745584139817a47fc07d87352412235c321866d020a27c205ec31d017904ce0d98c3a817b02f41f3813314fe02f4739813314864f940998a8f0c522b12099c0bd07ce02f47398323026602f453d8115039e16141729455113e22645238a7311924822099c0bd1ce604cc51f8323026602f408a93e502b60e545454133817a04cc1918a41022a04e40b8c89f28a904e629d8585113201a489e925911922b42099c00d1f8d02f69f28323017a0d8c27682b30312508c2de82e7276204e492e8133183504e6082811f026605c45a04133821a04141e1858122a60f3c3dc93df02c2202409f8569121a4adc07580f100ce120c09c8b8916f204cc5c04139880e04e46558c910b72327a09cc4f30a5e04e43f6905f067215dc3b584ea89e7322c27a8ca289d7135429781390fce1fa43f6864320be13ac32c8339992a0ce463e44078e5e31220b8c2490786228c6548b8b189a32b426a857902e2323c03686370b7204e464e87ed09e6446482f8483080e32920b8c76b14522e2c04c8c9d185205c43f3813900ce172c0754171828a16348378b7b111e05c46528427176102662c384b7013113b61b18a7f06c62b1c191836314b20d8c05e8ac509da03ec0c6832324c2253c209865b27fe2acc55485b123f513b61b18323017a2b140c6811f02b6445c082894f082603ec32d852f0af204e43f4864309da29e43d08db686c70d8ca1182e727620acc33d810d020a0f0c2de8189017a4f942be868322a60f3c3dc86ff256e06cc8d88abe8dff05dc5ea8be28d072dd439b457d86c6508c08285bd017a0c8c2be927515aa14ec93a8b391676454c1e7863524b22c840bb806d09261ef22bec0bd06c616f4a11810505ce4ec415982490ce20bac0c486ed078649d40d98177079e4ecc34a8a1f0ad64314754836b15c21e6a1b1c363017a15f40828663999603ea2bec15b031a29ea1b1c0bd0afa0d8c0c68a3e8afb198c191814506ae14ec7d983958a760d5c0c68399072a472c39487f7113244742be8a548cc71d1c9f280fb24a604140ad818d151502f69f280bd0cc60acc0c494230b7a041434186b515f91a0e0828683021a198c1e185750b1e228c08f91db12d21bfc44f911d143a04e237fcb4312d2164c96b84830dfe2cc42c380988d071ad458646638aea163c451919b113641bc5478a7f036b472c52140bd8646)) (q (ReplayFast.packedGroup 6 0x2ea204bc34f00f6025c86d808900f6004429a809d02da2bb433a8575069611bc202872b0e6a0e34571409d81120e0c008858f0f4a0d2c0314097811228bc008853514da0d2c237873506720262044cadf00f646ac52e407b811200442c7807b012e064404e853527e2227c88e93cf24cd025e0848f4f17e60e041a081470d3e1dc404b802700f6027408f8089002214d42c793f1113e447409d80670f4a20b435d8ea90f3209ac092918b020e29b2092c64d054a08f2084c07b000a02740448011224e2972083c0110a6a4fc444f92250729027652d808980f6022404e8b8f020e224456e4107800a26c4008409d811201ec008859515ba2bec5ce408980f6001400885350b12047c04490390fe2226c44f88a720de20d488e885124ce4894893809d06aa40ec8688389028602cc4ca80b0816706540cc82fc81630144083802f09aa047c08487b70fb620440288835016e02c4443830507c2070a058c83310221d243a582cb03860bf204ec891002202249128aec811302642c2807b000a004429a808924ce04140b1813f029a051c04e83550b65027603d80050022449c56f40898022447444f93f080f702c404e807b002214d40598125171e022404c85712072226c44e906f0c864e041a783910cea3d1c39a8405172a2e4c52d8587096e17aa044c07b024a2e3c05980b1013a25fc00885350aea4fc44d9889f069e226408a80890722073c33a8405241223245c94125816202740928fc7013104969128010816702c404e807b002214d40598125244a0262092c0b1002214d403d809d016604943a3811f0b0a04a429f8ae3232e0b9433a8a2f15d60ae43cf8323243904a62c280b1002214d403d809d01662ecc0b84125802214d4311851727e2489444f80990b0a2eca059c01115ba2e3c311836d0a4604944db89e927e21dac059889d05b247fc69d872501321cd42358e8d06563af2058cb9d016204a42c292e315d904a604c80b10252041457688af14d904a60089039113e447408f8535026d02c603d8b9d002218a45d4409d80f606249018a5b031200443148a5c80f70274901807b013a0d840588aec813b0e0c04e941f043d02769e786b5002101ee008815b020a18bc9e68098802300440d5817f030e001404e818b031a1692008c17f0252060c04e8187000a062c0aa879d031a29ac008807b15ba307456f407ba7f62972008c17f030e001404e818b031a28bc0bf8771029a4e1c4c481290306061c002809d199604140aa85a1031606342c682b312a2296c2a7884d00220ddc466869f068a25dc53082d500f50ace0bf8187025202740c5800505660d5452d42b386c6296a094c17f013a062c536409d82fe061c00281550f3a06345518129013a2bb40d585131ec6489a04ec09d030600249eb8ae501fa28ba094c1290306002456e874724ea25d408285c915bd04a604e85390b022bb492e93fb0a2605340af8105026e1fa432184a514da026407e8129179906362c082b3028e0604895809d02be04140c68ba9173a3d8c1a88bb4831b060c336927510fe2e3c476852482ab05fc3238187000a05fc0aa8aed0306063456e874724ea25d40828adf178617220c6c1830e6a457456f834b0ed614941c98fa71fea23cc18f82e910a219d4a298f0082ab061c00293fb031a061c2c6817f06d62e3c5d4818300ea1cd40aa8ba3119a41145d0436b82fe06342c6886d02fe296c536854f03061cd40aa9045119a29820c6c187000a05fc8ae818d14ba062c289418d830e00141a583530c81061e0bf818d0f421dfc7398099013a061c1b58b9b17990dae9408a6c830f05fc3d0818d0d4e061c1b58add03662e549408a5a86d705fc73980990f42266428a818d0b0249d4082815f0ad648420bfca6917b60dac574837902fe00121b5c399020a04541b54399915e29a21cac0990b0a1a720bfc17f15d206cc5e48189281a2e9c0ad81150132056c08282392766161c3b585790e6a4e7433d913f0582117c9078bd909060ed48bb8bbe82ff263c4c8817f120e29a21bcd10d06f22f6a1c6c84101310de60d98bc90b0e4b3ca0f810506d7332c04c43638a76060c39a8b248673051c09041838132060c196c1811f8d060e04c8fc703160634517800527f6507c52e409981322f4c1968005030e2b9c0c180fa865b02645e9858106722e941a5832d15ce06040a3809d02be44ac29c8105175e2e5a196c099065a2f4a19cc09917a60acc573832d94ae00245eb42b383020a9e1bc80b0813302645568ae681332f5c4f6809901f5060e0c48bd301fa17445eb40fd8b02373204cc5bd01322ef40c4836b191a15d407e8675113e1eac5eb40998b7a06244c6898b01320a9c0ad860b01d502668a98bd3013206244c5898d00ce04cc2de818302b60acc57340998312262c153809881fb0fbc07e89b5179e44640bb42d385120b4c1714319971a3e0c81286dd20350bd617a8f711ef21b347bd42f585ea1b5c3688f7e85eb0bd47b942e3a0221b5436d901e85a71b4c36e9016857b2c440068c60856b0ad417188be856b41fc1af42b3820a0f7a14dc3e9276508e62ad8b6683b71d5c9ef40c381922eb205ec0c3056602f467e4099943202620ecc3af21ee009a0dac4ab2745054e15e8aa50c962b0a061c0bd0186054c0c691f2825b0c4409640c38186054c1b28a43036a) (q (ReplayFast.packedGroup 6 0x92c002418f831e0012190d0530009015602a8004843f087c002431d91ba001218dd1eb0009049e0938004860b47d400242fd96de001217bcc5900090b9627d800485b31df400242d5a0d20012166c68d0009091e1238004836f06dc0024245848a0012120c2410009090e1218004846b08d40024233846600120d8c1b100090b2e3458004856f0adc00242b18562001214fc29f00090ae6349800484a7094c00242b58d2a00120dcc1b90009092612480048567275c00241a5834a0012154c0bd055231c49fd8b3f11222b0a154c00527ca312a152c0bd16310a860948b0a853b187432a413da16e04f20b9c1b1063e0bba00bc01702e504b600b812c834b005c0d240cd802e033214cc01705ed094600b860c81ab005c06a424f802e4b720e0c0170381092e00b8b4c847b005c1bd4151802e0542118c0170edd087e00b8ef0824f005c09341fb802e234a05cc0170171076600b91148387005c75441b5802e44220c3c017211d060e00b905682ff005c3b9417b802e176a014c017005105b659c81b31951054e118800482730fbc32b412b84d603aa084c753033a06841bf812b0635041e3b891dc81a70f0c00240c784960012055d04f0009026e05890d08103005c0cf9238804f14d408d83550a9604ea00fc8992125005e00b86b3015602f449080bd013602ac35280c7032200244804017802e007c06980bd018e026c01393bf0b0a1a9428b888302da2bec4ad82e512cd007e04d81b5004d005e04d86a501a602f404d87a5277e026c1d780170b9a171400f853f0102054c32984d1202a40240848db081a702f404d8027075e1a9487b81070322034c04d8583075e009c87b80bd0d4a041c0c88a87028e4efc28b83b10f2205ea083cfc70135031e04d83af277e16143528527145215d408a89590e5602f44fc93f1113a34ec84c92cf13bd026e06380270136041c300817e818f009c04d81070c02005c00f8581173202042e285cd018e194c2ea873f075e409c6de900f02130ff449241078136009c0838109095a12c2084c1070b8a174c0848696820f026c28480c7020e04e47a54107820e031c04d85090baa171439f80270912061c0c18a0514121a141d28a171fde0d2c4e04183813614240638187142e041c1d781c30696060c34291391faa0edc51241838baa171439f83af1446060c7ec41c393b6277c9eb89d2830f171404d80270912041c2ea873f03b2285450989fb0c663fa41a58a17139105fe2308946820f041c08480bd13c90426084809a820f10e40638139017a041a09cc5c50ba61a5c04d80270766129c824847904ce04da083c9f913d627849eb89f4818f05fc04dc027076602f40638107013627e44f589e50e6a00944f084a9017a026c4fc89eb0e6a041c4f285d50b8a1cfc2e986970f4a446c4fa409b818e026c3598187038646a409c41c3804e0ec476b8946830f031c083809b0d66070c01386bd076612a40c341c3942a46a44ae4187830e28940128a088137031c05e80270f4a026c51591a90cd2259a04dc0bd0f4a171408385d30d2e175439f80270766070c04d8f8520561b64342902712524f247a5409b8386001405e87a50b8a041c2e9869703b21a1404d41d98b5a285204dcf811fe20a2c1a581d91e2a026c48c41d9920a1d744b741c3800a041c2e285d30d2e175439f8299053a3d444828947125203ec31a86850e6a40820c6c2990009061e06385750a6611e42418593113e226444e8d3b059a4be40c3802513a60dcc4d6418793820dcc4d341398e6a2582083c107275619ec21c8027075e005c1d990f70b0e04e44ec8483030e251c2ea85c50e7e173432980bd0f4a409c06385750a66164c44e86431a7606344fa8a23140a149490988f513b506363198924830f120c2e285cd0ca602f43d280c70aea0ebc0c189470a66061c1d28feb2016384401c85930b22228446584690d4607ec5fc8f4504de3ffc1c28a1a818f287c49c8a29004e0ecc0ec816d141e031c882842514064f5c51341878c660e920c1c4db145505fe01384ad221d05c60a38181237505b62018a2882ab0a7400240ab8bb202aa09cc027075e0ecc2c39268826f09cc09240bd817a0012094d3e50009049612780048213009c1d783b30941041e01384a3221d02762b4855f0966116204cc2510009022606180ea80f714cc240945480230dbc85a4005800a06ac03d400580f60224002836700221abc52e401180f602240028011285229b2008c01100f60224002809d1366041c10f8367072219d404c876b22c614d49f8889f1132227469d85750b121cd472f81390ef648241da8bcb0cf6117a083c089000a01ec8b180110a6a4fc444f889906ce161404e8107001a0424a08839d14d60a8408a8675056a0aa490441098112001418e807a820f027408d807b01120014008853527e2227c88e836714da264c4cb8189276a218c1908b490276471433a409d802214d403d8089000a4fc444f889906ce0d945178189013a02645768735063a3234a1f867524122baa04ec089000a01ec1b28a2f031225344a580110a6a4fc444f911d11321d4c1b3809d15c62bb4431917b286a19d204ec3cb06ca252c4a68a2f03122fc42838862812f36949f84089812e02246d2850b002102261c180110112027452e4097812e0d4c52e809706a60e0c008809d95f6) (ReplayFast.packedGroup 6 0x3cb21b7c51b06dd12d614f8f58896330946358bf50c522c52201c37b080512b614f9288894f36246c184491a511036029840c894b02449b744a3811a0e22250c4a1204a408c3678f7c871300dc1c444a198823e0436586d91f0511b67aa8a011eb50c4618f837d0622049a05cd3e10171115e7ac8fe50da63fb2211ce75222e1f92210ce3b1c6a139c70c439d873a1c4a1faca5307ea1b643678ffc87eb0fd47fd441b84d603ba1b7c51909c20dba201cd872646354a095c25502550fd6369900087970f2c36b86d11e250f2e78586cb1e1902d604680b4877b070c3cd429d83f20a721d7c70924a100960c28b11161e2c540128b16875707fc3c9439b800e303a044c15501110dc60cd819f018d044e54c8a9d02260dc49128a7086e303ec1b6c585068d0d5e83590f08227044c54c43498af61a14540876b06ae0d240c0814715320db444e8d3b0ef61cd409080fa86af15ec3428a810ed614ec1ab8a9925ae227469d877b06cb1cd47e380fa86af1a1421c8a810b1e16d4201876b205e4e7211ecbb704790d2651a90e7153903360668910847b051c11e4317857a317a18ac1c30f250b7e12c8098858f0b1c4968b1b06ae2fea163c92d18550a0612d8098845b047c08d8a3082a305446b281710b02290c1a587470c62180a0a8c15127f605c45184151a2664fec521876b0696220452081510e56300c1d783f51459054693280fb0e6a0e4c7d28635063e28b2098c11521fd02862b28313030501961a58a32808f019448780470a6a162426b83ab27e2226c1dd894480cb011c050853509ae0eb42ba93f111360d7403240a1817a247c023850b113e447444e8d3b0c86226c8b485350aea028449588ff11ee0ea41d583ad026202bc733846d2616249c2418923045a1cac282909901f6245c3d985bb079604640878150845b011c1d490fb128a397c07d4131817a247c023850b113623fc0988917224e19f44874131808e162426b83ab06e225141dd890e8143184c47f4047928a24dc023893d07b605c449381b311fd011e0238747121e02f448f893702e223fc9fd80658356245a023c9370752115c07d8047065a23fa023c047017a247c1d4845701f614ec49b88f709ae0eac2c68009023606cc2d1888d23e2249c3e086330f66248a023c9370752115c07d853d0a76135c1d588db23fa23fc2c6811b036647c449386330966248a01dc22d008e012c26e8e75033606c40328281073600ec050841702620bb417083490aca138c2ac805d0052129421940a18362011c140839b0076137473a819b09c2092c22980650a32144405084228503011c05e84dd1cea18142b0855908ba0d9425987a505be0b1c0314131808e13740984065808e012c26e8e750c0a066c2b284e30a32144435682810482181c208806504c2097c33c8433190501962b2831504ce10cc03243158a32146c25042df89c2137439f8d20858f1ddc68f428189ba39d42b085190ab21444356845c845b011c26e8e750aca0b9c87f41319cea159487f40a18c761874251404787de238c173804719f20ef465d404791c60b84173851b0a3a08b418a8317008e09a401d40478a36147447182e705c208b418b82f903620bb4023819b044a33dc6818cff19e61c7c19780a1058e18ec3da8d01103604c2116c281045a00ea140c8e305ce091467f422d845a06c447182e105da0b9c023819b0a32146c28e8511044a04941408cbb19f2024401c80a10c7625ec68082df197d028628c85110842106c050805d271d0a0614083498ac61594112834909ba33dc6778d0319f633cc66a832f03ce2d8c39a8b6885030894092863b094608942b285590502129605f8160894732ec6778cd51966340404881e50f0908b64718247048200ec17383ef094633e41168cba8947238c1738cfe8943189433c422d8bd2112411640a18aca1584271807301b60284014447b80ba0f320ebc1d70c490fae0398543062503461f580d108f5123e023815a80cb147428c84e300c912260ad93b30082060a240c487206111e629a91b90a1511ae04f92c3018d0db62b98732806700cc1b64469890a257a00bc17d002d117e01f8ecc83430684392817a81ab067406a443d876e219c43d89ff0a5510960d58a8e8827087c14f81a4880f15744d44403865a03ea1fac31f27d90fa60d8825287cf1cd493280fa80cb019401443db89722d3c2a0853d07b61f941f0c2b908b503f60c580fc87b70ae414f825280230044192408180b202021e7d04b0ca224421e6c111021a00a21e1cbb706490efe086811101010ece10f817b0c9a1c4a1bcc5ff06f10ec6029859f20090ebe1d785490dae1b6c60343af91da23cc44c88510eb61b741c543a585860bca1cfcc2b184e003457f439d84e603c21ccc057109d0e561f7808486870fdc01c85e308860d0a1c8cf0707fa35721c6c1b50f350e269a6902c86f725241bd81ef1dcd0dfe0208f1f25f90dee0f8894885eb13fc54c42e39532125454d416d82da05da081c10300510b4e17a82d30db20b8a1bcc5f90e250dbe312817a86db178c1fe86e086d708cc050436790b614120b9c0bd15f500160b9800483b7076c002429b853600121b2c4b5000905760ae800486c750e400243618e1e0012179c2f300090d161f480048683143c002433998220012191c3f50009086e10d80048497))))) (q (q (q (ReplayFast.packedGroup 6 0x3760198059034502d602b8043006a3d6401e86a3006607dca0d833107de10447f284571faa178c080403580ae090402b8f3b006a08147d040358cce3804048822b103220743d887d3016a366401a90b31d6e00cc7f880b51b32199c70080910456207c42285a30e1a04742668fe508c618243584035807a00cc000803500724cbc7358fd51e5a104455e404f809e015a05ac6671c020244115881d0fa60294796825f0392391a052c03d0f0a0244700403d807a3ada027c0a3000600e421c93191fa900f601e8e47009e015c70082411e7602d40528fde816b19fc40e87d3011a119c05180011f7102960ee8033009e029401e8e4700ae090479d867f10322164700808706660fbc2088fe51faa3e8401c85e302f20f02052c04f00ae02d401e8e471b32380433f881d0fa60722027c04f1f4101fe0568f2c809f015c0528d99008600f47238e0103ba00cc17382db1cd63e2407c8199006a011c04690f10fa21ebc027807e814b3d64092805703e207947d08fe51e5a17e430e826900ae066c351823502f60b6c3b690c4807b03746cc803d1eb2135c092403d81ba3e8402b8d9904be3cb402980a51c0209641318f3b1f9a199c048822b10321ec40e382fb0079037602b81dd0066010c3f940a58c22029202bc05705be094a052c25f1e59015e7238eff1c02094c04c8057014a03746cc870b00a200dc046803304aa3cb40f08399266a118c40887c900de0fbc26584390151037612980a50066106410a8086814b02641298eff1fca02940f180dc814b026412982551dfe3f942f28e01006e40dc7964057833e391c70086a31fbe119c07b8d9900ae3f942a283431faa02947d040b7879e2942052c045006608441e7829f1571015e07b8d991c8e38047ef8467006e023412a8f2d00ae02dc7d087d921c206247ea84430149062620b83af1fe103de7238e01011a3f7c07b81e101b903de723885701bb095479640b584823cea019c155006500f616d8f888067094c06e8e471eb200cc07b8f2d032a015c05a81dd03ca079c6cc8fa11fca3804046803d086a3f5205ac0dd1c8e015c7ac80b51fda4cd4405881121c21f243ee81890daa3f7c1008d991fbe037472380331c0203ac046802d170a4fcc05b83ef08c642cc263418981ba391c05a8fed0c224c447ac40f781ba391c7ac80331c0202340c4829d03a603dc5bb851f1fca06fc01683fd1faa426c21c931483a7062414e80f701ba02d47df83ef1c02391c7f680331706119c7ef820103a50a7670080dd1c8e3d6405a8fed00661b5422b8fdf03f2147c1f7841903a70e3c6cc4189816a00cc0c4829d08ad06260ee8f590066062428f8fe503e206fe29b8d98831304941348fcd016a3d6406e80331f7e06241008d9903e20a747f24189824a02d47f680dd1c8e00cc7ef80f108ce0624633815308e2310c1a98b3681ef07d47d040b581ee02d479640f79d6e03747238f5900ae074c0728253024a36640f280f70f8642dc0df82711f9a0bec7c482db1f4103de07b81d304a638040728d99005a3d640f280dd1c8e00cc24c83ef055608347d041d381ee037401980ef04a6083c0e941a18bea068214ac2ed05c22f1209bcf5908fa3f9207bceb71fca03dc6cc8f5901ba391c2e790b71042079c07288611fbd03de7ac80dd1c8e173c40887c9101643840f38e0104a600b40468b85118a0fbc7ea90b32135037615b8eb701ae3664700802d01ba04947ef8f5901ee3f541fc82c881ef3adc06b8d991c0200b406e81251eb203dc1f781371fda0a54268413781ba04da07bc0dd024a03dc06e8eb7024a094c84d84391c02035c6cc8fdf1eb2134436a802d03ca07a2164c26b04e63cb47f6829583ca0ec207bc2731fd9020e278815a806712d4144808301ee0b240194083852a3f5407b8d9909b63fc47f2870d0dea3d647f680831c8e0ade06f8eb6852b03dc01982b7052a3f9427082c98836049215bc2b709863fc484d84ec852b189c01982951c8e09e446c429581ee02bc21740f7853e03dc100c0e51d6d03de1008033033a0adc7ef87130c3a4bfc9ae8fd505f238041298125088600e4021837904d209ac11a817b05ca0b3c723871b01ee0b247c44201806602d6136812480670adc79680331b3202d47ea92ff053e3f947ac81e70c1e1b2498884b8816b3cb40198d9904020c747f280331b323d6405a8e4701ae036c1ce8124816b079c2f1860f0066366436480570b9e0a54355881110260e0c3ee88970c7a0fdc7ef80e51c020a8c05a420189d2136c15b82011c0100f61d482db05ce05e47c48e6b01f200f492042019fbe0ed42218fa105d205e44ac817683d34c541488007289e20920bcc2e905ce05e47f74033806607940f48f5909c23f92019c2b7068a08041f780331faa426c2758fe507fe3f7c7f884ed8e1a094a275c2b7213613a67f8870904a500ce364803307f23f9426d8fde868b00b4700420180a61b2403787cb112e0d147f282010dc23bfc2f08fef05d23e821a2c34509c31c247f843459eb20ec41a244db8e0e3fc225cce4701ae3ada1a2cfed0dde3fc218ec0e31d6d0ade18e834509b60adc7f2813126050ade15b8f59024a12f436486270e2609cc72391850971136e15b8f59024a12f47f88d99247e45b426b86c90dde09ac7f68f2d2152401226bc1e509a309ac79644b984da) (ReplayFast.packedGroup 6 0x28da07cc0f9190232140818b1f200e0604082912b17fa49d408a8c7e820702f462993fb025230ba080c49f047903e60808c2f01f22c7c2ca8aa0820302f462980f9163e163c1a58c850a660404237873518fe04541b64101817a27f4629801702fa31fc292873511da226489592f917f903e60948c2f017a26c462940f7824614d49c140578df61bf402b40dd9b26112469540c58086094a05cc07f1e3607b476e40ad87da075a044c2330491015e7ed8d9d07f23f8a00ec1830205005605e8325015a031400a8089003a2be457b8afd0a16227c88e88990a6a15d439a84051cbe1404904875b15e60ed409d875f039d007605e801d002a031406e800d01722fec4d880568173007406e800d011202b405c8759026614d408d850b0792137c44d810500ce01b483792cf180a03dc9c1864f05120a2c057927b039d03de1a783048173037400e80bd0171037605e801517ee4fec9114089817a007400a80c501122bc45fb80b9801a2fea044c089003a005406281150b0a4fec967805780ae2fa2044c01d002a03140568af90a1615d444e8d3b022a507c57e8057080a0d2c95888c915e500767e38015018a00740448af702b604146658afc811302e42bc80670236056c08288310e560da49f0810d011102e66098575279e0f2200ec015018a007405c8c130aea137a05cc0c5002a007400a80c5023614bc09d911d113e142c06e401d95f215d49e789aa802b03142c0915301fa062c00a801d27fe02e476181cf01ee2bd457b8af327ae2bf207bc99d180a305c7528c0c817302f40c580b915e10076350853d03fa131407382b2802b007400d800f22a6062c00a80858316022200ed1530316005400e93e1030500760c591ba802b02b400e8015134a02145e840c5818a171c2eb833b0b320da2062c17d115e03dc02080c5009d03de0be834081bb02f457c8bf70012306a05cc2a317f502b605e80ad16b22d6c5238bb902e22b2a056c129017a2d5c0568acb16aa299c4d940b782fa02e2056c891148d02967b08d7307fa3d7a02bcbed001a2bba01ac14b086500ce14b90fe802302f43ce80330b02214c1ed8011006a419483080ad01f61604429817107b6163c02b8735014902b6a2687230e4242fa052cff5201e0d2c0528b72806b004434090610a7a05c42c080ad006a290c05aca330b5e28c201ad3fb14de1364547401182e20042019c17107b6163c2da8033006a02b60b883db0b1e0d2c11d8a33014b0294542403582e20f6c0568a3927f600d2056c0fb09aa00cc19f858110a605c41ed858f0aee02b45218a3b146e162c21483dd090a10f41a583bb14661afc37c40ad8b1e00cc052c34b036604a4547407fa5e63d5c0ef8efc807b1984308848b0d0d00ce0b88033007a015e3ce8a4320c24fec547403d80661e7468a8d110b024ebc0b8833f007a28ec51b83dd095a1a043138401146100f63ce83db0b1e06cc3938035a0c22a12019c171017a00461ed858f0b69000601a803d002200047f6878f1fe100460198035017a00440008fed0d8e015c54d8a4b153a2a5403f872b0a9223b444c913d14e244cc51a8875006600d408d80bd000201fc395854911de232c3e78a9111da226489e8a7111ce41bc7f68ff10f1624746868d0f15020d243b58a9304a2445c07d93f3028a05a42bc846480ff00d401983e71fdd015e7f88035006605440008fed0f0e00d47e68eb70302004401980ab149228cc9e9831f1f41013e0ed81c0802300cc01a80bd00fe3e8402781dd00023fb41928057158e0a2c7ac826504b600448998fcd151e0d4c5214057817a077401a803300fe3e84192804f00023fb402b81ab151a1c9c7f88a410f1e465203fc033006a02f402781dd00023fb454d8a9d0c6a3f9430b82870cb63fbc2a08a7d08c1015e14580010bd9013e01a803d8f3a3fc201ac0bd1d6e00047f6804f006600d401e8e6b068e16147d080fb1cea3f5427382e91fdd00f61738fa0806b00047f68439007a0fbc02b8e0100061f4483d87b10f8e01fc01a8eff014a36640e5830d1c8e09e479640a5806602b4796860f236a00cc0d18fa080ff10e470080030f9a1f5c02b8033032238040198167014a3d6412981f103ce01fc6cc40a580023fb412d826704c23cec7238f2d01220b1202bc0011fda3fc47f286ef0f4900f67f880011fda00f43d2404f8502094a01ec6f70dea094c1f082c102621f9201ac037215900b601b923b0005000605a8001009e3cb2000c057005a366402180b50066000410387f28003380401a8fdf007a3d6436a8291104a208c3d890e1265e000400380a2805b380401a8fdf007a015c01680b71e5a02947ac86d5076207a41f783f90872426c7ea40a580ae09040528f3a816f02d4027c04f04be3d62027c0b50512013a05ace01006a3f7c01e80570d4600cc723808d08ce0e6479680b51b3201447dc8f3b04823d6436a829112f21b8a05ac19b008607dc05b4035806a3e82027c26b024900d60278d99006a3d6402b86a3016a08340fa84571e5a401485b8821026d02d675b848327e600f401980bd14963adc0278d99006a3d6424186a314aa06440b381470a6a165c4538851070e0d3c19282f9237e02d47969005101e210c2aa8358816b0c1c13584bf1e6a2922027c03d00ae380405a8f2d0c223e8406e8e472662023440590e1009d)) (q (ReplayFast.packedGroup 6 0x5c4023810904aa09d4089800d02de4eca0c0d3e1025905c6084825502e20a4412c81b30b1e121c17182f50422044c8ef84a90d720a042b3899b069e26ca0b8c2590212095402381b3008e14cc96d889d0b1e044c0848255001a06ac1408f4701f6469c0b7c56b03a1042608482f902de05c4089416f865a04240b7818f03022a2c310834b06a204145a94181a00e2a2c1a5835105f2047c023874712261efc423872b106a0c74180416f821211e4082858f008e48940b7410982120a1c0238181065a29eca2a889d113e229c69d889910a20bec1c3838b069e0cc40b7c16f01f50cc614387350a4a452c2a4875b14de1d0436c837523d90cb60b3815083030424143834b031e29ba084d12b0302042217dc105022a198a168c3e3002d0a9e1688009225628fa0bec14d234e06ac15380fb156a48940be82d1801205420bec009147d05be2c282fa80cb0024032415182e202d40be825502a228ca002c04727f62454002833101f500162c78581065a332c08293fb0e6a24540d98a85001214ec87f918920aa246c2d186c502de0b04321824b11ae0b44904800514910cc69fd858f03662a142c0853d06660cc218bc31720750cce29e93fb0b1e06cc54281170b021d4c12880170c2a469417e8a4882fb1dc405540b5826e011c1c0837d0b02163c1bb817d01f614f405a81b327f62a14198ca6f02622ecc09f87f7207502d62c0817d01f614f405a417d82fa0cb639a93fb199629bc082913d02c6235409f8892861f150400b4137802208ec023838106fa0ddc12a8287050204060808017061e424a080c5810a820e845a58460808f04a41488a8f008e4fec521404782e204045218ac50b120a444a080470a6a06441998a7f06aa0cc4547814d279a0cb407d850b0b661ad426f813701ed0cce21283318202290c56289b105210cb656285710ae603ec0988ab282030cb453f894302010cb60948a8f158a449c14842e385c60962192c27304ce0922191c5f107110c7616182f2862f2ecc3fb43118aa6151c4c1903a817b02f42584025817a0092163c0bd058d0c3605e8316822702f40894307817a0e7a182c0bd07850bd605e82f485c702f417142fb817a0d1a15ec0bd05790bce05e82f285bf02f45dc42cf817a3222164c0bd10f1061605e8184858b02f45b841d1817a074215dc0bd16d90ade05e891c856702f44ab42b1817a27da0c8c0bd03210aae05e8b10854702f4630429d817a317a14bc0bd13c50a4605e8a9c850f02f45384281817a2a0213ac0bd1531096605e8a9284ab02f451a423d817a292a11dc0bd1535087e05e8c68842b02f45894211817a2a52106c0bd18c9081e05e8c24840b02f46354201817a31ba0fec0bd0f4907d605e8ace83d302f461541e1817a2f7a0efc0bd1841076e05e8c2683b302f458d41d7817a2c5a0e9c0bd15e1072e05e8b14838f02f457f41c1817a0c920dfc0bd17f506be05e8c74834702f4639419983b2061a0cac2bb203900ee26e803b0fc903ce2348beb0d9603ca0c4c41f002d05f65188c1d146505ee7698ecf07ee3b12081c6bb1112054c081888906ee0dcc1914179817a0a8a0b4c3e504a5051e0d8822282672124380822882070ac40d8821f018d020e092824900eb17fc34b40178206005c4488aa8802f01d40418016820705ec041c103010601d409493fb1869040e0818169017a03e4099812902062bec61b410380ea0d4c07c89b3026503e67618010810704a404180f91602224454180838106051c0b881328107020c07c8a36810722440a38133031603e4593808300ea3f1c0818b20828f020c89380748107020c07c8af31122020c53940f9810601d40a38a7301f204cc4f78c0481f3020c0a38075136203e20b4c1291505051e03a81470e5a0cdc0948168828f04a403a81471aca30da0a3c0bd00ea04cc5dc93fb150503e60948be0810701d407c93fb00ea020c07c8009235204cc0c58146824f1a1400040f980ea005c041c12700ea05e407c808282f7020c03a4179a2662c9a093c075140e06ac61b88eb05162aa40938b78828f06ac54140f9817a46ac3648cb701f2133c0a387a51fc5051e33e8147118646ac541834b00e905a603a834b186d03e609989cd196e03e203ac07502f22e7c0b44075817a05a40bc912b17de161462a80750266489462d4179817a05a40be8a9082d302f454880bd161e02f403a813315f6316a03ac0bd02d231440b88b0f00ea316a0b7c57909ed05a605e80fd152104de44d814320de02c40b74133826602f462b813727f62c8a09bc891154902de7f18e0508863f6a041cb27002f020c00b80b7164202f439a8b2328aa01ec44e8af31a76149413a8b00816f02f40418017022a02dc2c292cf16020d448aa8af2816f16145918533012e507458040178106005c08480b6823b02f43d2806282130424080c147023a1574080411d817a06bc8b29170816f300405b818f17c102de29989a5012e0d3c05b8a72802f005c08e8133825230ca08ec0bd023e14ec3a382f906960d4448987bf15b6211c3958105106a0e941804017a8aa01ec453873510a2244c0948c31137e005c5414083810605c4590811d0f3a2204579874712ea4184580411d810605c4590810315e606ac580834b0ed60e4c32e8311146d040e3a3897502522c02041c32d022a1e0c82680830316) (q (ReplayFast.packedGroup 6 0x142c44d906f030211e401789cf160e0d542d9864f0282050c028835681db0ed41d4806304b2449c07680fd066e06be9128b0681fb2c340138c4881db142c44f889908f204142c2924501de04ec035d0931619018e12c806b035e03f4031400581da00120dcc1b9000906960d2800480f301e40024047808e001203ec07d000901ce0398004850f12f400242818976001213ac4af0009037e06f800481d303a400240e181c20012071c0e30009036e06d800481cb039400240e781ce001203bc07700090326064800480e301c400240bb8176001206bc0d70009036606c800484b3224400240f786aa03da081c29f020507960f2840c84af189c1bd42558ae61202128c29f27cd08f614f824884770fbc2a1422d87de0f42114c3ef07ad086e1f783d284230fbc32d4017883a005a104c40f002d079e208801683c70f1400b41cf878e005a0dcc4b7002d0696255801680f301e400b407d80fa005a0c8c649002d062e322801682e3105400b407380e6005a09dc53f002d045e1b881a48167067408b406b80c6001407e806b039e02cc0c5886d189e0df41a9834b1d6102ce03581cf00c603f415481fd22ba26c4627406b800a018c07e806b27f621b4627406b8552018c6b2806b01661614077c35508f23b442d940b38252311a035c06b002e00146b2857502460d5429490391b560c449c1889b113a227c144906f10d24474868813b004e02bc03383a9249603bc1b38a11090627fa035c0051aca15d409183550a620c449c193f1249a0a2444d889d113e41bc41a8869223a40cc86880b30c3204ec09f8141028602bc028810500ce01ac87f816301de16142418171004e0ea450889ff06cd05c60858a210fc103f6002817105be0aa2031c063039e06441548b430e8e00148a9818b01fa005c5978c2d1f8e2cea0c8c2a500c6073c89382a08303142c29a811f0fd5018e002818122a6018a0c0c0170302018e0fe8062830300142c0818b01fa2cbc1dc856d020a4e5c48d8b371f8e1a8c5f58b3a80c7018c152834b03562c2a065cd971a56060412182451ae2355406586d3088106066cb8063030235ac6958191048e358c6b881e708e506466b58d2b0122018c0c882471ae206e42188d96837306c49ba4191824a05560aa8004830335ac3338d2b0122092404c8d55006e060417f883d1162365a0c0cd2b1aaa09246b58091267a206483d932504120e5c12b417d8d9207f20bcc017098200120b9c4b3002d05c60b9800482df09ac0b4c0ef000902d620f801702d205bc05a8d7682df0fdc1ff8d7482d3107c00b8f711af20fe47b54165846a09220a8cde11b7e173c6ec41378afe2b4c0068b8082670a7c942412b83ae121c24882152262005a08bc269053104361fe8da281e334fc72883fd1cb1030e1e68186816b3da41fe8f70813b32d468383fd1a150206854932e809f062c002402585d21c6200ac2530bf603ea007c15b013a0104069810d001e030c3f9400f800a003c00a81fd01023aba00ac0811d5e003c0ad81170aca027402080d3030604541f5829b00e60174078804f0102019c08281690e021c1c17087530f1a0054747812b016a0afc3bc8024822f03c4027815b022a020404e8067001e04140b093b30ab215bc08b837f09860fac0128e8f0f1a3aba012c02502f20f7c0d141178102003c0fe8eae809f056c04e804101a6013a089c0f1000902060ad82e704920274020810d0102044c1758115022e001404e815b0082043417382490102003c0b481fc825707d435a82ba822f38946eb800500e63a049b585dd0bde17c41eb900e8227056c173824901a608cc1e640c181820012075c10d022203aa084c40722a10406137824881eb03d4002409d813a034c002808702b602ec1e640eb8186001204ed2bd0009021e0758004801f46ec0808253001e1604069815b0082060c02c8113010e045c07d93e90bf646ec0a6814b021210dc1be87530dda0602043c453013a03f40434117a3661314043411381e2169c2a08086801f46ec0a580d302b6003c1e6408582560012007d1bb0292034c0078084821307046fb4101820246ec0dc80d3091e060c2b58059021214542a0808701fa03c4262859d075604949839360821346ec0dc80d3091e060c2b285810b520c4c084878b26c1042611a92ec8203123c8dd80d30292021604280048173183c0f192a4816b3e7c7a481e71e4101fe03f80b91e55015e02b813280cb366c7eb83fd1fcd015620f8229002d011e261801680231a8421140058252004408480051462019402a400580aa042408080b5008e00140c88008816b0154080835500aa0424008822d008e05f43a38191016a49241618301106a235489e914b0b5504060948055021228cc8938005147d03ee129843b0491026e1a58554804f0d54297858d22ea40e407b86c308f2009c0a1889b107241bc059809a80cb4fec537401180aa011c00882a700aa011c004810902fa28cc3b5806506ca2052008c109032206ac002c01100aa04240028a8d27f62902002c00502a101560b8804700aa0a0417d910080ab011c089810904aa004411d805502020a1a02ac7530ed6011c089853b002208ec15b813702e2045c07d873502ca235c904823d10d6086c18f82f704660f3402a41178ea6011c2c382b70a7a045c1288615002e469417e823c8227) (ReplayFast.packedGroup 6 0x81c031420f865609dc6c042078dde363a101cd391ad219fc6c541fb9b220ff47e441e988da3f743698fe083c31b4c0314191832208ec30d41df892e3eec31b86dd0c662e2c0c68f5283a309cc0b441c78c2e3b6a0d5c377003d05ee2df85c3056a045a0bac129003d05ce2df85c30825058e0a9801e82bb138c2b0856506d600a2089cdb90dae36ca084c6eb0bfe114c98340f789421c4403140cd8d7a033202cc155001e056c2b6823901a603d4089804100b201f42448183105e058c0bd820f077e092204cc07d01e9001676781ab02123a2c0b980f7000a02643fe908b1d4e05748e882611d96056c33f886f1c4105760b981dd02ba08440af81fc8133042473e809908be3b020b9c1ab1d163acc0e781731d263aec0ba82651d9505d60848e7d01323b040d581930ffa3a2c09e825d1d0505ce08481ab051209220aec1091cfa026476081ab1d161b2414f80f7018e064c3fe889502ba3b1c76786e91d96199c30486a882bb04240d5829f018e1bec7674099821206ac124815d103a1f4c04c8439021239f40d58e8b02ea374a0aec1ab1d163acc6e980910456089c333832b02ba3b2a04cc09925fe00166a481ab021239f474581731ba60014710825f1d06231c1338eca82e706ac0848248813306ac0848249021239f476385e503563a2c759829f0132374c2fe8091006e05cc18587fd2116071c1958ebb1f8e084c00282631c41071e117865f0d2d05ce08481ab01323b1c14f8063038e11540b981fd1d9d073e1a7832b170e007a0e3c1091cfa179431b81ab021239f474580991ba617f498d88050fa6071c21c8202838f06ac7458091014e01248668e5c82bb099475d410983563acc0ad82e102ba042400f41bd8362003a0d5c1010356018c14f811301ea003c13981ae8203055473e8dd31d6603dc749811301ea040400783251d764c9476583850ffe208c1478ea70da65092002c0af000906ae12082451d2603d4764800f041e06aa0d7c245041e02c20d5c6db1415057e2c0830f0b4d0576745832f1d3500f62f4803c81f306ac00f40f783ba003a067c34b003d02c6169871300c501ae143815c805f07740a040278b02013c07b401f804e00bc067801f009e002200fc02f004e033c8d4801e804f00bc058802700d603e2058c06b016203e612c8aee816302c401740cf805e01ac5f680b1005e01ac5f6802781f2009a035c0cf020a09640d78b0d00d630fc0af801f0ae60f22067c68f019e018a0d7c02f02be007c8d482590379057e067888100c501ae0af801f00d60606027815a80d7057c00f8587009e08e4035415f8b1e033c031828703a20ae4184402f805e09640e3402f83d200bc0678063039e007c006815f28a900be0f481e10e8e060403181af233a00ba0c0c1e903be060400f41df83d2163c2ba885f04b20414183815a805f48940178585040d00be29d93f1244a227c017820683b70ae438a41cf8b1e060623b83db038e06cc0ef415f913a190c0c0815a819f073c0af80cf02aa0df4007831f1d1d073e12c8b0d037b06f40ad9189009e07420b9c30f02e6169a0dec1051996045458340cf809e06f408280ce837b1ad400f415f82be06be00f804f04b2071c0ad8fc7020a07a4103866d110a1f04082868882bf07a429d8259038e1b242c78575001a07f48cd889d0c8606040d7815f0aba41520d7c56b20a90606082866d022a081a0b1c045043503de18780f68167070c0594147805207ec11b40eb810e03ac0ad411f831a051a07ec047031103be023806280f70b4423f86bd00c5009e12c801f004e46a44ee80ef0b0a03f2013c01f04b2058c03d8b0d0a6a047c0134163835e2c3208fd45503021cac44d889f00ce20d444c911d2302189c5868747023e0be408a8b5105e604ec1618303231e06f419c8acc80f701ec5864143853e018a067d18903a1007e00f818d03b6096406789d5028602c40fe8be903a218fc2b3831a8287007c12c818d019e0ae41f4401f84b23134067801f00c60a1c15c815d058204140b1401f83b62d9412c8b09189a033c0a086c90516007c0fe8be90ea6046c0ed8143020a055c0b1cccb026231120a1d18921fe1e5409f834f229d04b65db812d05ca052c11986c10866020a0a0c155001d03b60208071005102c607683550162013c9e7804f0b02050427e813f23750506293853901ef05e42d340b180c6009c076801f803e31144ea858d04b231340679275085a21342c381050512019c46680b102c5007e2c28115189a058c09f903b062e1fdc00f813a81db009c12c8b090b02013c031815b047204140358b030d0a03b413a8179160a11a47e38b0681db1a845839275161901ae14086a10b4e117422c830f056a0124114402780c6449c12c850b08f20604013889f020a019c2c390ff113203bc4a9815500d602c60dc8169069a03040e78182805f04ec5d9402784b2449c29a85890a1611e40c0889b20de009c4e389c316060d5407b85b301de193c0a18585016205da013c06302aa1a1424a850b113e22640c0806704b2449c0768027019205a40d29093005e16140778b0c805f142c44e88690aea00bc1db844b075a03f2017c50b113a21a42ba853513a22c1c01783110899009e285889d10d215d412c8535160a272c18880ef004e11342c2802e81db018c342850b113a21a40768254805f)))) (q (q (ReplayFast.packedGroup 6 0xa040fe80b10cf609240a980cf023a18740cb881726c60864023918905d625640c88119020a093c1a78765003e0964241834b014e02f40c2939d028a05ac0d140cf82aa034c02280e5018f01c424440b182aa094c2f98045050e071c0dc406b83862b840638fbb1e6e1e3c1958fa8808b055407a80cf069a013c02280b100d60ad406981fd03fe0a54124413980e60f32093c1fd046103d6067804f008a02c403582b5002209240fe81fe80d7042422d404581ea01140ed812700d62eaa093c0f500be049c060816900e601c4108412781a60f34022c045069903d6067804f012a0f840fe40cf81a6003c07a803b091101ae04a8109002217f40698587064a02240b48049022a01aa058c287053e0f8415c8108814f0d2c05382051366072a053c76b0a5e4662050c129019d02560aa80448103062c031405f8e2e0202022c141008a09fc43e8285046603041e6801102ca011c093804510fa016e0e191890f3501160a0805b002205940b780110492067c0238127008a4c0c11490c706de05c40588045024e02540e180a10f1241ca02dc16f008a16140088089008e049c0b280d3009600a402d80a700e5016e0698047024e016c0e1805e80b7004412982b900b6011c038813903fa025209cc1e309ba011c093840b027105be0238011049209bc0b441418022011c0a0804502de09220a0c19d008e049c00883a3049209ac0a0818700ba05a20a0c011049209ac0238089033a11ec0b4413783860e32093c5fd0bee02c2042c08501c1043e1a581268167067c0594047808e043c0f38011026e05040c680850491053e23c8ad6826f004408781e70412011c0aa80e1843a003a023c011021e011c0dc80e0821f0554087413188a2161410d410f80220d8412985fd014e012407d918901a6004412982490ce217f4375870106290426008825281c303a412985fd01f502fe0f4846d0dba1b547f340958ff2020618c80628097006c0878186807701c407a402b8df630a2008c0111cea181402580a7027606c40cd83b50746096453e81150e56056c0c3804f00e6055401581370afe00ec2b98483008e4514031889d10d234ec2a8402b802239d408a815b009e181402583a30336061c1d386050096029c04086050096029c03980c100563d4c0b481f1035a3eea040c07303fa011c01dc0c102d1004601d8281009e004201dc03b0336012c0d880e10c0a0e8c1228095017e114c1238080817f02fc0398035018502060cd81690176020204ac03b0572114c227824504b202540258605033608a40988183036207f4031801f01a2042416d8f91092e123459a93fb0419042610881fd00c6077c7db403b8c0a06c40cd8155024a00ec14381b900c607f410884a104e208c201dc1250c0a012c1d1803b03360c2416090670262030c11480c100e605a2070c1b1009618140078fc72766091c11481b90581031e17481f2812b1dc4880814d05c244ea040c0c1018501ae1148073018500ae0158d691a5201ac03180951ade02046c482451aa6031c6c3822308061b742f2800f0712361406f808d1a71031e0158d690102362412280951ade01ac031814f1b161b546c28d8f0be603ec14081fc810302546b7806b0102018a04ac0951b0a03a46a34095805635a41218d8900d6018c36686d71b16073c6c340818d9e1b646c5814f1b0d01ae0158d691afe0a7c04082451b1202543bb8d8d018e0384156822105da0964007804f00d604da070c6c9012a00ac6b48081048a362469480030faa1eec98787cd112a0a7c0a78d8b0cc21aa2063c02b1ad2363c14f80c70e0e05ba063cd29012a000c3ea87bb005635a404082451b12363c14f8d6f1b0e177c80c8d8b0dea05ba04ac02b1ad202041228d891a5210e422284a71b0a181402580a7008d020614f8d29005635a40cf8d5304a600dc15c8081018e0bbc1788095105620146c187d326ce028c69c808b00c20f32040c29f04a6354c6b786c91a52358490c8d8f0df61ba46c38d8b0bca02040038388818f00ac6b4829f04a619c46948d53006e35bc06388050fa643c41358d38818f34a401b80190936361c6c6861d034102566a982f108be20ac6c1402b844a05540158249033604942ff80950c3e031c00f817f04ee2552063c20f1afd02561128155024a34a4015814f0492361c6b782ad044235840078d8f0dd2018c36e8d850212037c6c18d39093a4d9a015cd8b0056361404a829f00c61b343688d891b0e091c0634095805636146c582251ade1b540318d29024a024415c933d103a1f4c05190cd007235046c1811509dd00ae6c580951ade08946948249024a02442ff933d103a1f4c0518003005600e421c8d83035a029c6c3804703c102566c58225053e03840318d39040634a404a881d0fa6028c0018037007210e46a98d83048e06b46c486cb1b0d031e0aa82251ade031c36a80630df6363a0e7c25b029f35bc69481cf1b120494129814f040e36120a7c5f91afe185c37882731a7202341388d81070a053c10981ad0fa6360c413824d051a077409c414f887206e400181390fa607740a741cf844e073c37385f31ade35fc694861700061f4c413822b037204e40ee8d8f051a1e3c1c28d80845717cc3739306844f1b9c2f98439260d084e9b390f11b0600ac4c241cf82d209ec6c08d7f04e6073c6b442078db6) (ReplayFast.packedGroup 6 0xb42bf40c1805a11d205dc02d059e000205bc02d02e20002059c93f000102c6000802d02d502b69eb8000815300b40a68000814f00b4339409f805a027a052c001005a050204ec02d23d1026e000802d0219026601680f70001025e01690fc811320340004081805a4bfa03fc001005a4cb2034c069000101ee369800080db18d4000406b85160002032c6850001018e0169081000101860168c9c80b700b457a4057805a05da02ac02d055501360168b30809700b45964043805a0a8a01ec02d053900ee01682968067124c000402b8dba0002012c6d7000100863688000803f1254000401d8c66000200dc4970001004e0be80018002050c069815b0026006c04483cc8037050c1298001001e00ec038806501c201840434017805a1e8a009c001028606f2008c099001d003600681d680030004083801a801b00b400f829c800300b412c804f001a000414e801f03ad00061a58727001a0964027834b0026050c0528095002e03f4000805704a500363b5814301a604cc009804f04b200341a5853501361a6c33d872b04a604941b18011046a08cc00e801712b20d3c07e8849013a015411d80a90386037c09b83bd050a0a4c056918901aa04ba006c14301a604cc12c853527e2226c8378021028a4e04006922b069e062c05780a5133603d40ea81b4804300b4027853527e2227c88e8899113a21a444d8259061a15d4009814303b200840778169015e032410a86df0d46025400b80fc80431624248840503ea0bf40d881d304a6267c467892f0cf60ff42a6844a803f06cc0d14001805a015c0008b2d036203740368ad6803b14d404b40178026050c00f80ef0102034c0b4817b017603041e6803300520b5c00e85170a42005a00fc0130286034c099801f01860134053806502d202ec06083cd23120c5200fc14301a604cc009812504a608d40d883d500d6187400f80b1024e07049ed8fc11e4e3ebc01e8fc4803f01ac0a1812501a605a406083bf04de016a00dc0a5003e1d340a9401381ae050c05280130356058c141401381ae039412c8119004a006c4d880128037009408c80a50286034c06b80e500fa14c400d8021023a06bc129867b0135008613481f7030d006e052814305060a1411a81cd0166170c0bf4013814a02540a180d30026010c00d8021060a0e5403d802b12360df43a981472311010e05280950286034c0318121005700b40e0834b1bea3e747208f9b1f46110c2338b288027004c02180412312045c0e08164804b00b408c80a5012a013c12c80e500ce050c1a5876b27f62cb45a0857b0a1a05b4095857f004a01e406287ab0cf6179a012c02d0afe161459680b70286034c0258063166a00ac1af8025027612147ce402b805a034c1298089005600a402e807e825716140a180d3036201c403b808903310466016804f04b20c3408c81d721ce068a08cc02d04b2013c186857b014a035c03381430232137c0fa81d902561014522807903a62edc090c37d05c9046603e853102424fc456c81188243050c069807700e2060c03e802d04b20aac4da889d0c86076439881210395046606b800d239604640df412d8d924d42066c6c90259018e0668062826705cc03140fd81fa018a00ac6c9002904ae0958062823b04cc03140fb8d9203ea041c6c90105015e02b806282071b2408e401f803e040c031418f831e007a03ac6c900e902f619380bc83170c9c1634187847a018a0bfc3b300c505ee2098062820f041c00f41718d920b220b7d151003d05ae36490ae82cb0c9c9ea41538ed2007a0a6c6c921b905063648c288253507c00f41278d02018a08ccb6b00c5045e9c68062821b1b241ad40f78d9246f207ac25100c502ae055801e819f0b6400f40cb8eea007a063c771003d030e165806281631c1c03140a98dea018a053c6e700c5029635d806280d71adc03140658dfa018a026c6fb00c501160a6801e806b34dc71a83fd1c7100ce0db804c805b00b40aa800f01a6031c0aa80d301d600b60678045008e096407480df01ca029c143806303720a0421c8033049200d40a9801f00ca00b47fb8269015100b631b806b0da6382c0168f0680d737ac0168eec80cb094c03180c30c6e0ff40358269043a02c41a580cb00c901ae03580a4818702a413480c3014902a610e88c101620d2c0328d971bfe3cac0548e44818736847038e4b1e0602340f5832280d71b4c0864035808a03a40198249019e011c12c80e5014e06e4140826d043a23040a98271003e03dc1a580b08067033c022804701d2029c1438281006a00cc092806300d609c407a406b87ea1b1408b82ed05c2431201ac129003e17fc02280e901a60b3406f8287048a00d4067804704b2161c07280a700c60a040dc83210362030c08c9189024e05041a580b10c6e01aa0a0c8490f1e03da093d18901a6070c0fe8792823317fc16681c305c20bb45e290c5015a092a07bc1fb1f95033e02280e9050e0a040678253056a03a41a780d3024d033e1a78045008e03a406980df019e0a1413e824500660bb41708bc5008a03a40bd40cf808a03a407b81250bfe033a07bc04501d2029c1438281048a09b407ac1fd01ed033e02280e9069e034c1438281024d029e05381b1008a0a1c10881b8816307d44d982ba814f011414381b90422055406980450372094c2f982871db6)) (q (ReplayFast.packedGroup 6 0x1c27287350346007c910889d04b206140a2862912e206fc332821e800f002c0098019000e00a40128259030a02f4873831f005e0b12014c57b14fa161408a813b006600344b68069113d001e0d18201003e25640238155000d00963b5857b00ca1dec47890eb001a007c94f922112da149c53e8200801b09640064021816605d200cc175002f0d2c06e401582ae056405840118bfa01fc04a400b85d2055400a4007800e05a47078f77002e002c12480030ce202a480a400b9b6209147a18091094a1f443e687b12116079499e8f3304f2406a003c0070016004400bcfb704a60ba40ca401181c60012005c0071c1e002c121824701b23d0c7878e55012200dc05187d10f9a41ec845849b0cfe407480d85fb00fd002e00580071c1e3edc00780d71caa004480a8081201200e49b387d10f9a41ec8458017048a3b3478740179c1e09247a188ad05b63e42008c6270006017c124866b00e9002e003818d1f6e082c10b824900064052003c06704b2039c06d80e501a6003c0ad81dd00fa01dc0388105030646ec0b0856f02621614003800b1d8a00441db83df00a900461ef81ca8017019c102803d08120edc01183f300063dbc728842b21423d02003c0bb07be02da001c0250bca00840f68003094601ec00880071c0637f40238dfb03261ff485b85cf04da379a003c003004200940f685e500224dac0d487fd0ffe42dc41185cf000e4cfc138826d1bd1001e0f685e5035220143e4936b00f638340238e0b007e001c07281bb1a61001e03d8dd48007008403d80030016036c0728e2302c6008401281ed0bca005c001800b01b6008401281ed0bca371401b8389000e09b405c8e30802f06a43ff882306960a32005c0030032090c0058087008e008431380f10b4600b403d802503da1b1c00b4019804201ec01281ed0006011c00580170bca09b400c8d231a6a00dc1c48007017100662f288f9006220143e480fd00de014c6e040178c4e34f47278e571b920e6c19a400b848a090c313802a8007008401281ed0bca01ec00880030052006401b88050f92002c07e80731b59002e010807b0486004400581d11829002e010802500f600a400c88030fc617940f68389001600dc00885fd002e03dc02484e500e6042c7374029802201cc7064003804200941228671048600440cf8063006a01c403e807700a200740f685e50cf6371c72680190712005440188050116002c0498e5311a21f4c014862b0006386c01180ff0e721c7c71f40358ce2018c010802503da179412282430cf6004400780d704b2013c6618dc71982393400c8389002a1ff440188050116001c0058093011e394c85b88d10fa618ac0018e1b088e010401a801d072a0fc41fd802300ba1ce471987670e3a07142ab8123029d00d60cf8138804b19c4031802100f6091400880351e1a377c782826d1dc2009403c8e2c804b00441228035004a014606b8100806b0094010807b048a039473f802501ca19c403182451cf609b401280e50042091401a8e7700f2373a01ac245004a039406d8e1c804b008403d82450486189c0128035008e0e44028826d010e013c0168463010a0ff46998d250992353a042cedf1bba1324715405181be09e40704035804201ec122801100690096010807b048a0044012803580e63c32012c021048a090c313804700a200941368d5f006a34cc6ab8d251a9e01e601c84d321e100d631385b7006a36fc71388c51c5500d624c87c30f8a42dc87090f102a1009603d8f071aba38bc6f1803903e20cf2010c2450486004431380211dde011c77680251aa20ff40d2809f006a014606f8245048609ac0704035808e3bb46a883fd002a3bd46ed8cd11c52021c0e487d110b21f1c76a8b851cc6095c01a815925d500d677b8ee9018e1e2416e8eeb06523b92012c243004209140088eef01ca39e2010c021048600446f680251a4e03946e84025848600840088ded008e37ac1fe81ef181e01446e180df1ba1008612186270042009405a80730129009601282430042011c0468079006a38d406f8e9080f30914121862703de23041358d36806b0234003862704860084023807907fa00d406f8d4480f309141218c0f1a6e00ae06f80848043090c01b8011004a001c04680b90056036c010402b9c6e09ac78e40258bca4da2010c0e51c3d00460158011004a090c33882450042018c6f58eed0bca4dac71a80d71d2100860128245048600ac010848300e637c47798d7b066a001c1ec407384860742012c02b0022009403981091ed901ce120825b0042009424186271c2603542f2936b26d2396c00380d907b203d2008c0110c4e0ed424183f70312178c012823f00e63854071815f002501ce00880250056178c1fb823f1bdd00461fb85e300560084121823f1be20914121819f04e608cc13686c70206005431383b509060fdc0c4802b01920044039807902ba060c3c380a7105e05644dc81071bca376c0d38dc2820f0ed40158443055e108402b4103805637cc1578e3c80c717f403140fda66e0e2207dc581009e05ba000c10f000100b6000802d025903360668000817f02fc00040f7805a08b207ac11300010056000802d002903ce000802d01f5020e0168083000103be079800081bb040c0004075800200b403a40d587960002064c02d08d5031601682bc8187) (q (ReplayFast.packedGroup 5 0x19c40fc800e8007003403f866b0be63f740aa8003010500360058179000a001c005815501a605d41a580890ed6239c009800d01d5004e0028047001615ec2d180e50b36344468a8fdb1c0a344c424843f0be6223c09f80b0801f3f8479c8fd11bfa3ca40488039027a41da004c0a1000f001c2c7800a800f001400481b3000d0026005800702ce0ac4007804f004e09d43508009030200140198065001e041401184270222013c13a91bb01a2060a003c005000e096400281d9002600240568026802704540c0400f8016163c12c800f0026005c00d8019056602ec00a81cb277a474c932873b15c2025200ac0050af610a42c5858109aa1cd400a876b273a1dec08288e7240e223a00cc0050032004e005821f0302004c08a8200802b031c055400f84b2002c007853d0036076400a820080370014005830f0a7a096400d80ad0395006e0028019a45a002a00bc00503660852007c00b002e003c13d80952775005e0058259001200540098214802b0014005858f0366087c009c0050302009c08280ee801f001400585810b1e013c2d3801303660ac400740138016013c12c82b3001f00340aa80868017001c0024009800a080491681ca800b05d4004804f002e0012004d3cf00160964004800f00260134730862f022a015a007c00f000a00244d880f8801f002423c82590d6a016a004c00b000a0964025800900c1002e12c80050016015c07d834b0ed6009c00793fb0099003e00e8392801714f43508047277900160078005009e002a007c00503020414027825900aa046c01d8067001a1a84021805701821cd441d400d809e039c8dd815b001e052c0a480ec800b005429c825900aa046c01e857521f2227c88e8005001a019c07293cf0269001601e8259002a006c0628004802b096402a811b004e00f42ba853521f2227c88e90ef004e003601e8259018a002e01d815501d5001e0328013000e002c0068d051f4e3f04757834b003237e40948ca901320b5404e8faf1cd2110c00a8fb701d2033a00cc0070016003400980651f823e9c1a580191d5e34140d8801f015217cc065866f008a00544179146803f001c005800d002601947e08fa7069600647dd801d00fa047a00cc013014a3eec036818f01850036006800b82ea02cc0ba876b0016001c2bd80650032501c44d889d20de34ec3bd872b05aa472c0df8753028a48ac0aa837d015e033200cc1750016007c009857b12da226c873857b00b23334023835d1d8a10fc6eb400b84b215ec00f800b12da227469d800700ca05d43b580890ef61cac0c28585022a025a005c25900420762003c17500321dac0058013004a) (ReplayFast.packedGroup 1 0x1400580010066009a000c003000a001c000817480070024006800b0006009c0088155000e026c7aa80bf00d617cc05483d501e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33722 : (runProg 6 (evenMask 217) (s33722,get4 s33722 0) p33722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h62 h64 h70 h78 h87 h90 h94 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7812,(R u1 Z3 1)⟩,⟨Z1024,Z4600,Z1024,Z1024⟩,⟨Z1858,Z5675,Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R Z7005 u70 70) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3712,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1197 87),(R Z4849 u8 8),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2048 u111 111),Z5797,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u62 Z2742 62),(R (R Z7306 u16 16) u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3984 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1383 u28 28),Z5259,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2214 43),(R Z6558 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,(R (R Z7460 u64 64) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z807 78),(R Z4329 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z5394 u124 124),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6840 u28 28),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7684 u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7844,(R u65 Z28 65)⟩,⟨Z1040,Z4679,Z1040,Z1040⟩,⟨Z1887,Z5709,Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z7062 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3761,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1232 87),(R Z4869 u8 8),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2077,Z5839,Z2077,Z2077⟩,⟨(R Z2786 u126 126),(R (R (R Z7353 u16 16) u28 28) u94 94),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4012 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1444,Z5279,Z1444,Z1444⟩,⟨(R u107 Z2239 107),(R Z6710 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),(R (R Z7522 u28 28) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4474,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1674 u94 94),(R Z5455 u22 22),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2480,Z6858,Z2480,Z2480⟩,⟨(R u127 Z3300 127),(R (R Z7737 u28 28) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3601,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1122,(R Z4780 u8 8),Z1122,Z1122⟩,⟨Z1955,Z5732,Z1955,Z1955⟩,⟨Z2653,(R (R Z7128 u28 28) u94 94),Z2653,Z2653⟩⟩,⟨⟨(R u87 Z332 87),Z3818,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1253,(R (R Z4891 u8 8) u124 124),Z1253,Z1253⟩,⟨Z2093,Z6145,Z2093,Z2093⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7377 u16 16),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4037 u8 8) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1513 u94 94),(R Z5304 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2273 107),(R Z6754 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R Z7617 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z958 u23 23),Z4520,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1755,(R Z5477 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6887 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R (R Z7765 u28 28) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1181 87),(R (R Z4804 u8 8) u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1995 u70 70),(R Z5765 u124 124),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2682 49),(R (R Z7187 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z389,Z3864,Z389,Z389⟩,⟨(R u90 Z1341 90),(R Z5212 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6422,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2862 u64 64),Z7405,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4232,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R u127 Z1602 127),Z5365,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2322 109),(R Z6796 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7662,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z992,Z4556,Z992,Z992⟩,⟨(R u43 Z1801 43),Z5654,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),(R Z6941 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7784 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7822 u64 64),(R u1 Z11 1)⟩,⟨Z1028,(R Z4612 u124 124),Z1028,Z1028⟩,⟨Z1863,Z5682,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z7016 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3719,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1201,(R Z4853 u8 8),Z1201,Z1201⟩,⟨Z2052,Z5803,Z2052,Z2052⟩,⟨Z2763,(R Z7324 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z3991 u8 8) u22 22),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1389,Z5263,Z1389,Z1389⟩,⟨(R u43 Z2222 43),(R Z6581 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2884,Z7474,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z817 78),(R Z4344 u22 22),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5405 u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6844 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 Z3241 127),(R Z7701 u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,(R Z7850 u64 64),(R u65 Z34 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4700 u124 124),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u45 Z1892 45),Z5713,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2633,Z7070,Z2633,Z2633⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3765,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1236 87),(R (R Z4873 u8 8) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2081,(R Z5854 u124 124),Z2081,Z2081⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R Z7357 u16 16) u28 28),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4020 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,Z5285,Z1467,Z1467⟩,⟨(R u43 Z2243 43),(R (R Z6721 u28 28) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,(R Z7533 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4484,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5461 u22 22) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u111 111),Z6869,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3318,(R Z7743 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4788 u8 8),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1962,(R Z5740 u124 124),Z1962,Z1962⟩,⟨Z2664,(R (R Z7144 u64 64) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z336 87),Z3828,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1278 u26 26),(R Z5193 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2097,(R Z6265 u16 16),Z2097,Z2097⟩,⟨Z2840,(R Z7384 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4192,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),(R Z5317 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6773 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3015 43),(R (R Z7643 u28 28) u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u87 Z967 87),Z4524,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1771,(R Z5483 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z6898 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7769 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3672,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u87 Z1185 87),(R (R Z4808 u8 8) u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2012,(R Z5771 u124 124),Z2012,Z2012⟩,⟨(R u49 Z2699 49),(R (R Z7256 u28 28) u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z399,Z3874,Z399,Z399⟩,⟨(R u90 Z1348 90),(R Z5217 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,Z6438,Z2176,Z2176⟩,⟨Z2868,(R Z7425 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R Z746 u16 16),(R Z4244 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1606 87),(R Z5370 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2326 109),(R Z6808 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7667,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z999,Z4566,Z999,Z999⟩,⟨(R u107 Z1827 107),Z5658,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R Z6951 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R Z7789 u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7833,(R u65 Z20 65)⟩,⟨Z1032,Z4635,Z1032,Z1032⟩,⟨Z1876,Z5689,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z4859 u8 8),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2060,(R Z5811 u124 124),Z2060,Z2060⟩,⟨Z2773,(R Z7336 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4004 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1407,Z5269,Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2888,(R Z7482 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R Z828 u76 76),(R Z4352 u22 22),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1659,(R Z5444 u22 22),Z1659,Z1659⟩,⟨(R Z2456 u64 64),(R Z6848 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 Z3252 127),(R Z7722 u64 64),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1070 87),(R Z4772 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1918 109),Z5719,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2642,(R Z7086 u94 94),Z2642,Z2642⟩⟩,⟨⟨Z315,Z3794,Z315,Z315⟩,⟨Z1240,(R Z4879 u8 8),Z1240,Z1240⟩,⟨Z2085,Z5978,Z2085,Z2085⟩,⟨(R (R Z2813 u23 23) u63 63),(R (R Z7362 u16 16) u94 94),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4026 u8 8),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1472,(R Z5289 u124 124),Z1472,Z1472⟩,⟨(R u43 Z2247 43),(R Z6728 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 Z2952 62),Z7552,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u90 Z920 90),Z4498,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5467 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6873 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3322,(R Z7754 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4792 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1980,Z5753,Z1980,Z1980⟩,⟨Z2673,(R Z7157 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z345 87),Z3847,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1284 90),Z5199,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2101,Z6302,Z2101,Z2101⟩,⟨Z2846,(R Z7388 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z660 109),Z4208,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,(R Z5323 u22 22),Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z6781,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7650 u28 28),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z971,Z4531,Z971,Z971⟩,⟨Z1778,(R Z5489 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R (R Z6920 u16 16) u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R Z7776 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z173,Z3683,Z173,Z173⟩,⟨(R u87 Z1189 87),(R Z4839 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2021,Z5779,Z2021,Z2021⟩,⟨(R u113 Z2714 113),(R Z7286 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3878,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5248,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2201,Z6469,Z2201,Z2201⟩,⟨Z2872,Z7429,Z2872,Z2872⟩⟩,⟨⟨Z750,Z4276,Z750,Z750⟩,⟨Z1610,(R Z5379 u124 124),Z1610,Z1610⟩,⟨(R u45 Z2330 45),(R Z6820 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7673,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z1008,Z4573,Z1008,Z1008⟩,⟨Z1840,Z5664,Z1840,Z1840⟩,⟨(R u49 Z2532 49),(R Z6979 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R (R Z7793 u64 64) u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R Z7839 u64 64),(R u65 Z24 65)⟩,⟨Z1036,Z4656,Z1036,Z1036⟩,⟨Z1882,Z5698,Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z7041,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3756,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1228 87),(R Z4863 u8 8),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2072 u8 8),Z5824,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2782 u126 126),(R Z7345 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z512,(R Z4008 u8 8),Z512,Z512⟩,⟨Z1411,Z5273,Z1411,Z1411⟩,⟨(R u107 Z2232 107),Z6614,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2892,(R Z7502 u28 28),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4469,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1670,(R Z5449 u22 22),Z1670,Z1670⟩,⟨Z2475,(R Z6852 u94 94),Z2475,Z2475⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7733 u28 28) u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z4776 u8 8),Z1077,Z1077⟩,⟨Z1943,Z5726,Z1943,Z1943⟩,⟨Z2648,Z7113,Z2648,Z2648⟩⟩,⟨⟨Z328,Z3810,Z328,Z328⟩,⟨Z1244,(R Z4885 u8 8),Z1244,Z1244⟩,⟨Z2089,(R Z6050 u70 70),Z2089,Z2089⟩,⟨(R u127 Z2821 127),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4032 u8 8),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1490,Z5298,Z1490,Z1490⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6738 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z2970 u26 26),(R Z7599 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z927 90),Z4514,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1744,(R Z5473 u22 22),Z1744,Z1744⟩,⟨(R u49 Z2497 49),Z6878,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3326,(R Z7759 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1177 87),(R (R Z4796 u8 8) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1991 u70 70),Z5757,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2678 u124 124),(R Z7166 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z385,Z3860,Z385,Z385⟩,⟨Z1306,Z5204,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6406,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,(R (R Z7397 u16 16) u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z710 78),Z4216,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1598 u23 23) u63 63),Z5358,(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u109 Z2314 109),Z6787,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),(R Z7656 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z982,Z4537,Z982,Z982⟩,⟨Z1782,(R Z5499 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R Z6932 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3384,(R Z7780 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z180,Z3694,Z180,Z180⟩,⟨(R u87 Z1193 87),(R Z4843 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2043 u111 111),Z5790,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2731,(R Z7295 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3926,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨Z2205,(R Z6542 u28 28),Z2205,Z2205⟩,⟨Z2876,(R (R Z7444 u28 28) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R Z775 u111 111),Z4296,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u127 Z1614 127),(R Z5387 u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6824,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 Z3178 62),Z7678,(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨Z1019,(R Z4580 u124 124),Z1019,Z1019⟩,⟨Z1850,Z5668,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,Z7803,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7814 u64 64),(R u1 Z4 1)⟩,⟨Z1025,Z4604,Z1025,Z1025⟩,⟨Z1859,Z5676,Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R (R Z7006 u70 70) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z190,Z3713,Z190,Z190⟩,⟨(R u87 Z1198 87),(R Z4850 u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2049,Z5798,Z2049,Z2049⟩,⟨(R u62 Z2745 62),(R Z7314 u16 16),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z455,(R Z3986 u8 8),Z455,Z455⟩,⟨(R Z1384 u28 28),Z5260,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2216 43),(R Z6562 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2881,Z7463,Z2881,Z2881⟩⟩,⟨⟨Z811,(R Z4330 u22 22),Z811,Z811⟩,⟨Z1625,Z5399,Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z6841 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7686 u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7845 u64 64),(R u65 Z29 65)⟩,⟨Z1041,Z4680,Z1041,Z1041⟩,⟨Z1888,Z5710,Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z7065 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3762,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1233 87),(R Z4870 u8 8),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2078,(R Z5840 u124 124),Z2078,Z2078⟩,⟨Z2787,(R (R Z7354 u16 16) u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),(R Z4015 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1450 90),Z5280,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2240 107),(R Z6713 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R Z7526 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R Z1675 u94 94),(R Z5456 u22 22),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2481,Z6860,Z2481,Z2481⟩,⟨Z3310,(R (R Z7738 u28 28) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R (R Z4781 u8 8) u124 124),Z1125,Z1125⟩,⟨Z1956,Z5734,Z1956,Z1956⟩,⟨Z2654,(R (R Z7136 u28 28) u64 64),Z2654,Z2654⟩⟩,⟨⟨Z333,Z3823,Z333,Z333⟩,⟨Z1254,(R Z4894 u8 8),Z1254,Z1254⟩,⟨Z2094,Z6147,Z2094,Z2094⟩,⟨(R u127 Z2830 127),(R Z7379 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4038 u8 8) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1514 u94 94),(R Z5307 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6758,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u43 Z3002 43),(R Z7622 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z959 u23 23),Z4521,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1756,(R (R Z5478 u22 22) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6889 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R Z7766 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1182 87),(R (R Z4805 u8 8) u22 22),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1996,Z5768,Z1996,Z1996⟩,⟨(R u49 Z2687 49),Z7190,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z396,Z3866,Z396,Z396⟩,⟨(R u90 Z1342 90),(R Z5213 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6426,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2864 u64 64),Z7406,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4234,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u87 Z1603 87),Z5367,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2323 109),(R Z6797 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7663,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z993,Z4558,Z993,Z993⟩,⟨(R u107 Z1815 107),Z5655,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R Z6943 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R (R Z7786 u64 64) u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7826 u64 64),(R u1 Z12 1)⟩,⟨Z1029,Z4626,Z1029,Z1029⟩,⟨Z1866,Z5683,Z1866,Z1866⟩,⟨(R u49 Z2577 49),(R Z7019 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3721,Z194,Z194⟩,⟨Z1219,(R Z4854 u8 8),Z1219,Z1219⟩,⟨Z2054,(R Z5804 u124 124),Z2054,Z2054⟩,⟨Z2764,(R Z7326 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z3992 u8 8) u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1390,Z5264,Z1390,Z1390⟩,⟨(R u43 Z2223 43),(R Z6582 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,Z7475,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z818 78),(R Z4346 u22 22),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5409 u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6845 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 Z3242 127),(R (R Z7704 u64 64) u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R Z7851 u64 64),Z35⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4712 u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u45 Z1898 45),(R Z5714 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2634,Z7075,Z2634,Z2634⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3769,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1237 87),(R Z4876 u8 8),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2082,(R Z5857 u124 124),Z2082,Z2082⟩,⟨(R Z2810 u23 23),(R (R Z7358 u16 16) u28 28),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4023 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,Z5286,Z1468,Z1468⟩,⟨(R u43 Z2244 43),(R (R Z6722 u70 70) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,(R Z7534 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z906 u22 22),Z4488,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5464 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2485 u111 111),Z6870,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3319,(R Z7744 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u94 94),(R Z4789 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1964,Z5743,Z1964,Z1964⟩,⟨Z2666,Z7147,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z340 87),Z3829,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1279 u26 26),Z5196,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2098,(R Z6271 u16 16),Z2098,Z2098⟩,⟨Z2841,(R Z7385 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4194 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 Z1523 62),(R Z5318 u22 22),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2301 45),(R Z6774 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3019 43),(R Z7646 u28 28),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u87 Z968 87),Z4527,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1772,(R Z5484 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z6902 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R Z7771 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3674,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u87 Z1186 87),(R (R Z4809 u8 8) u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2017,Z5774,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z7261 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3875,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u90 Z1349 90),(R Z5218 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,Z6442,Z2177,Z2177⟩,⟨Z2869,Z7426,Z2869,Z2869⟩⟩,⟨⟨(R Z747 u16 16),Z4265,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5376,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 Z2327 109),(R Z6809 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7668,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z1001,Z4568,Z1001,Z1001⟩,⟨(R u107 Z1828 107),Z5659,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z6975 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,(R (R Z7790 u64 64) u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7834,(R u65 Z21 65)⟩,⟨Z1033,Z4636,Z1033,Z1033⟩,⟨Z1877,Z5693,Z1877,Z1877⟩,⟨(R u49 Z2590 49),(R Z7031 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z4860 u8 8),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2061,Z5819,Z2061,Z2061⟩,⟨Z2776,(R Z7337 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z503 78),(R Z4005 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1408,Z5270,Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,Z7483,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4358 u22 22) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1661,(R Z5445 u22 22),Z1661,Z1661⟩,⟨(R Z2457 u16 16),(R Z6849 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7726 u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1071 87),(R Z4773 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1925 109),Z5720,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,Z7089,Z2645,Z2645⟩⟩,⟨⟨Z318,Z3795,Z318,Z318⟩,⟨Z1241,(R (R Z4880 u8 8) u124 124),Z1241,Z1241⟩,⟨Z2086,(R Z5990 u28 28),Z2086,Z2086⟩,⟨(R u127 Z2815 127),(R (R Z7364 u16 16) u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4027 u8 8),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1477,Z5292,Z1477,Z1477⟩,⟨(R u43 Z2248 43),Z6733,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u62 Z2957 62),(R Z7556 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u90 Z923 90),Z4500,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5468 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),Z6875,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3323,(R Z7755 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4793 u8 8),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1981,Z5754,Z1981,Z1981⟩,⟨(R Z2675 u124 124),Z7161,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3854,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1286 90),Z5200,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2102,Z6350,Z2102,Z2102⟩,⟨Z2847,(R (R Z7391 u16 16) u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u109 Z663 109),Z4210,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,(R (R Z5324 u22 22) u124 124),Z1575,Z1575⟩,⟨(R u45 Z2310 45),(R Z6783 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7651 u28 28) u64 64),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u87 Z979 87),Z4532,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1779,(R Z5494 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R (R Z6926 u16 16) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,(R Z7777 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z174,Z3684,Z174,Z174⟩,⟨(R u87 Z1190 87),(R Z4840 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,(R Z5780 u124 124),Z2022,Z2022⟩,⟨(R u113 Z2718 113),(R Z7289 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z404,Z3879,Z404,Z404⟩,⟨(R (R u90 Z1356 90) u94 94),Z5249,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2202,(R Z6494 u28 28),Z2202,Z2202⟩,⟨Z2873,Z7431,Z2873,Z2873⟩⟩,⟨⟨(R Z772 u111 111),Z4280,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u127 Z1611 127),Z5382,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2331 45),Z6821,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),Z7674,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1016,Z4574,Z1016,Z1016⟩,⟨Z1841,Z5665,Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R (R Z7795 u64 64) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R Z7841 u64 64),(R u65 Z25 65)⟩,⟨Z1037,(R Z4664 u124 124),Z1037,Z1037⟩,⟨Z1884,(R Z5699 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2604 113),Z7047,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1229 87),(R Z4864 u8 8),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2074 u8 8),(R Z5825 u124 124),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2783,(R Z7347 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4009 u8 8),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1412,(R Z5274 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2233 107),Z6637,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R Z7503 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1671,(R Z5450 u22 22),Z1671,Z1671⟩,⟨Z2476,(R Z6853 u94 94),Z2476,Z2476⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7734 u28 28) u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1082 87),(R Z4777 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1946,Z5727,Z1946,Z1946⟩,⟨Z2650,Z7116,Z2650,Z2650⟩⟩,⟨⟨(R u87 Z329 87),Z3813,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1245,(R (R Z4886 u8 8) u124 124),Z1245,Z1245⟩,⟨Z2090,(R (R Z6062 u28 28) u70 70),Z2090,Z2090⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7371 u16 16),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4034 u8 8),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1491,Z5299,Z1491,Z1491⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6742,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u90 Z2982 90),(R Z7601 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z932,Z4515,Z932,Z932⟩,⟨Z1745,(R Z5474 u22 22),Z1745,Z1745⟩,⟨(R u49 Z2499 49),(R Z6880 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R (R Z7762 u28 28) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1178 87),(R (R Z4801 u8 8) u22 22),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1992 u70 70),(R Z5758 u124 124),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2679 u124 124),Z7167,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R u90 Z1335 90),(R Z5205 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6410 u28 28),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2856,Z7399,Z2856,Z2856⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4220,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1599,(R Z5360 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2315 109),Z6788,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7657 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z986,Z4540,Z986,Z986⟩,⟨Z1784,(R (R Z5500 u22 22) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z6934 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3385,(R (R Z7781 u64 64) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z183,Z3707,Z183,Z183⟩,⟨(R u87 Z1194 87),(R Z4844 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2044 u111 111),Z5792,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2734,(R Z7300 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R Z3962 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5254,Z1371,Z1371⟩,⟨Z2206,(R Z6550 u28 28),Z2206,Z2206⟩,⟨Z2877,(R Z7448 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R Z776 u111 111),Z4300,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u87 Z1615 87),Z5391,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6826,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7679,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z1020,Z4592,Z1020,Z1020⟩,⟨Z1851,(R Z5669 u124 124),Z1851,Z1851⟩,⟨(R u113 Z2553 113),(R (R Z7002 u70 70) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,Z7808,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7817 u64 64),(R u1 Z5 1)⟩,⟨Z1026,Z4608,Z1026,Z1026⟩,⟨Z1861,(R Z5677 u124 124),Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3715,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1199 87),(R Z4851 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2050,(R Z5799 u124 124),Z2050,Z2050⟩,⟨(R u62 Z2748 62),(R Z7321 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z459,(R Z3988 u8 8),Z459,Z459⟩,⟨(R Z1385 u28 28),Z5261,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2217 43),(R (R Z6566 u28 28) u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2882,Z7468,Z2882,Z2882⟩⟩,⟨⟨Z812,(R Z4331 u22 22),Z812,Z812⟩,⟨Z1627,Z5403,Z1627,Z1627⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6842 u28 28),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 Z3238 127),(R Z7687 u64 64),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7847 u64 64),(R u65 Z30 65)⟩,⟨Z1042,(R Z4684 u124 124),Z1042,Z1042⟩,⟨Z1889,Z5711,Z1889,Z1889⟩,⟨Z2626,(R (R Z7067 u16 16) u64 64),Z2626,Z2626⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3763,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1234 87),(R Z4871 u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2079,(R Z5844 u124 124),Z2079,Z2079⟩,⟨Z2790,(R (R Z7355 u16 16) u28 28),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z551 107),(R Z4016 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5281,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6716 u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u113 Z2928 113),(R Z7527 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z899,Z4478,Z899,Z899⟩,⟨(R Z1677 u94 94),(R Z5458 u22 22),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2482 u111 111),Z6863,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7739 u28 28) u94 94),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z4784 u8 8) u22 22),Z1128,Z1128⟩,⟨Z1959,Z5738,Z1959,Z1959⟩,⟨Z2660,(R Z7140 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z334 87),Z3825,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1275 u26 26),(R (R Z4895 u8 8) u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2095,Z6182,Z2095,Z2095⟩,⟨(R u127 (R u87 Z2831 87) 127),(R (R Z7382 u16 16) u64 64),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4039 u8 8) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1515 u94 94),(R Z5315 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2297 45),(R Z6767 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u43 Z3007 43),(R Z7626 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z960,Z4522,Z960,Z960⟩,⟨Z1768,(R Z5481 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R (R Z7767 u28 28) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨(R u87 Z1183 87),(R (R Z4806 u8 8) u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2000,Z5769,Z2000,Z2000⟩,⟨(R u49 Z2688 49),Z7195,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z397,Z3868,Z397,Z397⟩,⟨(R u90 Z1343 90),(R Z5214 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2155,Z6430,Z2155,Z2155⟩,⟨(R Z2866 u64 64),Z7423,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4236,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1604,Z5368,Z1604,Z1604⟩,⟨(R u109 Z2324 109),Z6800,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z7664,Z3105,Z3105⟩⟩,⟨⟨Z995,Z4560,Z995,Z995⟩,⟨(R u107 Z1818 107),Z5656,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R Z6947 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,(R Z7787 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7829 u64 64),(R u1 Z18 1)⟩,⟨Z1030,Z4628,Z1030,Z1030⟩,⟨Z1873,(R Z5684 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2578 49),(R Z7024 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z4855 u8 8),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2055,Z5807,Z2055,Z2055⟩,⟨Z2770,(R Z7330 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4002 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1391,(R Z5265 u124 124),Z1391,Z1391⟩,⟨(R u43 Z2224 43),(R Z6585 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2886,Z7476,Z2886,Z2886⟩⟩,⟨⟨(R u78 Z819 78),(R Z4348 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1657,(R Z5412 u124 124),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6846 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 Z3244 127),Z7708,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1067 u22 22),(R Z4768 u8 8),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 Z1899 45),Z5717,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2636,Z7076,Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3773,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1238,(R Z4877 u8 8),Z1238,Z1238⟩,⟨Z2083,(R Z5863 u124 124),Z2083,Z2083⟩,⟨(R (R Z2811 u23 23) u63 63),(R (R Z7360 u16 16) u28 28),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4024 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1469,Z5287,Z1469,Z1469⟩,⟨(R u43 Z2245 43),(R Z6724 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 Z2947 62),(R Z7535 u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z907 u26 26),Z4492,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5465 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2486 u111 111),Z6871,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3320,(R Z7750 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3617,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1144 u70 70),(R Z4790 u8 8),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1967,(R Z5744 u124 124),Z1967,Z1967⟩,⟨Z2667,Z7152,Z2667,Z2667⟩⟩,⟨⟨(R u87 Z342 87),Z3830,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1281 90),Z5197,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2099,(R (R Z6289 u16 16) u64 64),Z2099,Z2099⟩,⟨Z2843,(R Z7386 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4196 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5321 u22 22),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2306 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7647 u28 28),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u87 Z969 87),Z4528,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1774,(R (R Z5485 u22 22) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z6910 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,(R Z7772 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3675,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1187 87),(R (R (R Z4810 u8 8) u22 22) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,Z5775,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3876,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u90 Z1353 90),(R (R Z5219 u22 22) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R Z6446 u64 64),Z2178,Z2178⟩,⟨Z2870,Z7427,Z2870,Z2870⟩⟩,⟨⟨(R Z748 u16 16),Z4268,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1608 127),Z5377,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6812,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7669,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z1002,Z4570,Z1002,Z1002⟩,⟨(R u107 Z1830 107),(R Z5660 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z6976 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,(R Z7791 u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z7836 u64 64),(R u65 Z22 65)⟩,⟨Z1034,(R Z4640 u124 124),Z1034,Z1034⟩,⟨Z1878,Z5694,Z1878,Z1878⟩,⟨(R u49 Z2591 49),(R (R Z7033 u64 64) u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3737,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4861 u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2063,(R Z5820 u124 124),Z2063,Z2063⟩,⟨Z2779,(R (R Z7342 u16 16) u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4006 u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1409,Z5271,Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R (R Z6599 u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,(R Z7485 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4359 u22 22) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1668,(R Z5446 u22 22),Z1668,Z1668⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6850 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7729 u64 64),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1072 87),(R Z4774 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1931 109),Z5721,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,Z7111,Z2646,Z2646⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3799,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1242,(R Z4883 u8 8),Z1242,Z1242⟩,⟨Z2087,(R Z5994 u94 94),Z2087,Z2087⟩,⟨(R u127 Z2818 127),(R (R Z7365 u16 16) u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4028 u8 8),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1480,Z5293,Z1480,Z1480⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6734,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u62 Z2958 62),Z7584,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4504 u124 124),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1731,(R Z5469 u22 22),Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6876,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3324,(R Z7757 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1175 87),(R Z4794 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1986,Z5755,Z1986,Z1986⟩,⟨(R Z2676 u124 124),(R Z7162 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z348,Z3858,Z348,Z348⟩,⟨(R u90 Z1287 90),Z5202,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6362 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,(R Z7393 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z664 109),Z4212,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,Z5352,Z1578,Z1578⟩,⟨(R u45 Z2311 45),(R Z6784 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),(R Z7654 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z980 87),Z4534,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1780,(R Z5495 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R (R Z6929 u16 16) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3380,(R Z7778 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z177,Z3686,Z177,Z177⟩,⟨(R u87 Z1191 87),(R Z4841 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2032,(R Z5783 u124 124),Z2032,Z2032⟩,⟨(R u113 Z2719 113),(R Z7292 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z405 u70 70),Z3881,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5250,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2203,Z6513,Z2203,Z2203⟩,⟨Z2874,Z7432,Z2874,Z2874⟩⟩,⟨⟨(R Z773 u111 111),Z4288,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u87 Z1612 87),Z5385,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6822,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u109 Z3151 109),Z7675,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1017,Z4576,Z1017,Z1017⟩,⟨Z1847,Z5666,Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R (R Z7796 u64 64) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R Z7842 u64 64),(R u65 Z26 65)⟩,⟨Z1038,Z4674,Z1038,Z1038⟩,⟨Z1885,(R Z5702 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z7053 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1230 87),(R (R Z4865 u8 8) u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2075 u8 8),(R Z5829 u124 124),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R Z2784 u126 126),(R Z7348 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4010 u8 8),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u90 Z1440 90),Z5277,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2234 107),Z6657,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2895 49),Z7506,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4471,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1672 u94 94),(R (R Z5451 u22 22) u124 124),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2478,(R (R Z6855 u64 64) u94 94),Z2478,Z2478⟩,⟨(R u127 Z3298 127),(R (R Z7735 u28 28) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1083 87),(R Z4778 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1949,Z5728,Z1949,Z1949⟩,⟨Z2651,(R Z7117 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z330,Z3816,Z330,Z330⟩,⟨Z1246,(R Z4889 u8 8),Z1246,Z1246⟩,⟨Z2091,Z6118,Z2091,Z2091⟩,⟨(R u87 Z2823 87),(R Z7375 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4035 u8 8),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1503,(R Z5300 u124 124),Z1503,Z1503⟩,⟨(R u107 Z2269 107),Z6745,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2992 90),(R (R Z7604 u64 64) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z936,Z4516,Z936,Z936⟩,⟨Z1753,(R Z5475 u22 22),Z1753,Z1753⟩,⟨(R u49 Z2505 49),(R Z6883 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z7763 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1179 87),(R (R Z4802 u8 8) u22 22),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1993 u70 70),Z5762,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2680 u124 124),(R Z7182 u16 16),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨(R u90 Z1336 90),(R Z5210 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,(R Z7402 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4224,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u87 Z1600 87),Z5363,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2316 109),Z6790,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7659 u64 64) u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z989,(R Z4543 u124 124),Z989,Z989⟩,⟨(R u43 Z1789 43),(R (R Z5503 u22 22) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z6939 u70 70),Z2522,Z2522⟩,⟨Z3388,(R Z7782 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z186,Z3708,Z186,Z186⟩,⟨(R u87 Z1195 87),(R Z4845 u8 8),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2046 u111 111),(R Z5793 u124 124),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u62 Z2736 62),(R Z7301 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3982 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1381 u28 28),(R Z5255 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2211 43),(R Z6553 u28 28),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2878,(R Z7456 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z805 78),(R Z4304 u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5392,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u109 Z2356 109),Z6833,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7681 u64 64),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z1022,Z4594,Z1022,Z1022⟩,⟨Z1853,Z5673,Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R (R Z7003 u70 70) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,Z7809,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7820,(R u1 Z8 1)⟩,⟨Z1027,(R Z4610 u124 124),Z1027,Z1027⟩,⟨Z1862,Z5681,Z1862,Z1862⟩,⟨Z2575,(R Z7011 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z192 u76 76),Z3716,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1200 87),(R Z4852 u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2051,Z5802,Z2051,Z2051⟩,⟨(R Z2757 u22 22),(R (R Z7323 u16 16) u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z3990 u8 8) u22 22),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1388,Z5262,Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R Z6574 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2883,Z7471,Z2883,Z2883⟩⟩,⟨⟨Z813,(R Z4332 u22 22),Z813,Z813⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5404,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6843 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 Z3239 127),(R Z7693 u28 28),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R Z7848 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4696,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1890,Z5712,Z1890,Z1890⟩,⟨Z2628,Z7068,Z2628,Z2628⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3764,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u87 Z1235 87),(R Z4872 u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2080,Z5853,Z2080,Z2080⟩,⟨Z2793,(R (R Z7356 u16 16) u28 28),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z554 107),(R Z4019 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R Z5282 u124 124),Z1466,Z1466⟩,⟨Z2242,(R Z6719 u70 70),Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4480,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1678,(R Z5459 u22 22),Z1678,Z1678⟩,⟨(R Z2483 u111 111),Z6864,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3317,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,(R Z4787 u8 8),Z1134,Z1134⟩,⟨Z1961,Z5739,Z1961,Z1961⟩,⟨Z2661,(R Z7141 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z335,Z3826,Z335,Z335⟩,⟨(R Z1276 u26 26),(R (R Z4898 u8 8) u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2096,(R Z6242 u16 16),Z2096,Z2096⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7383 u16 16),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4040 u8 8) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),(R Z5316 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z6769 u16 16) u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z7632 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z962 u23 23),Z4523,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1770,(R Z5482 u22 22),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R Z6895 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3353,(R (R Z7768 u28 28) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨(R u87 Z1184 87),(R (R Z4807 u8 8) u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2006,Z5770,Z2006,Z2006⟩,⟨(R u49 Z2694 49),(R Z7251 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z398,Z3873,Z398,Z398⟩,⟨(R u90 Z1347 90),(R Z5216 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,Z6434,Z2175,Z2175⟩,⟨Z2867,(R Z7424 u28 28),Z2867,Z2867⟩⟩,⟨⟨Z724,Z4240,Z724,Z724⟩,⟨(R u127 Z1605 127),Z5369,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2325 109),Z6801,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7666 u64 64),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z996,Z4564,Z996,Z996⟩,⟨(R u107 Z1819 107),Z5657,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R (R Z6950 u70 70) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R Z7788 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7832 u64 64),(R u65 Z19 65)⟩,⟨Z1031,Z4632,Z1031,Z1031⟩,⟨Z1875,Z5687,Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3724,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4856 u8 8) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2057,(R Z5808 u124 124),Z2057,Z2057⟩,⟨Z2772,(R (R Z7333 u16 16) u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z492 78),(R Z4003 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1401,Z5268,Z1401,Z1401⟩,⟨(R u43 Z2225 43),(R Z6587 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2887,(R Z7478 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z823,(R Z4350 u22 22),Z823,Z823⟩,⟨Z1658,(R Z5443 u22 22),Z1658,Z1658⟩,⟨Z2435,(R (R Z6847 u28 28) u64 64),Z2435,Z2435⟩,⟨(R u127 Z3246 127),Z7718,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1068 u23 23),(R (R Z4769 u8 8) u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1904 45),Z5718,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2639,Z7079,Z2639,Z2639⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨Z1239,(R Z4878 u8 8),Z1239,Z1239⟩,⟨Z2084,Z5903,Z2084,Z2084⟩,⟨(R (R Z2812 u23 23) u63 63),(R (R (R Z7361 u16 16) u28 28) u64 64),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4025 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1471,Z5288,Z1471,Z1471⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6725 u70 70),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2949,(R (R Z7538 u64 64) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4496,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5466 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),Z6872,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R (R Z7753 u28 28) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4791 u8 8),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1975,(R Z5747 u124 124),Z1975,Z1975⟩,⟨Z2670,Z7155,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z343 87),Z3831,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1283 90),Z5198,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2100,Z6298,Z2100,Z2100⟩,⟨Z2844,(R (R Z7387 u16 16) u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z659 109),Z4206,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5322 u22 22),Z1572,Z1572⟩,⟨(R u45 Z2308 45),Z6779,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3041 107),(R Z7648 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z970,Z4529,Z970,Z970⟩,⟨Z1775,(R Z5488 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R (R Z7775 u64 64) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3680,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1188 87),(R Z4838 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2020,(R Z5776 u124 124),Z2020,Z2020⟩,⟨(R u113 Z2713 113),Z7280,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3877,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5247,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2179,(R Z6454 u28 28),Z2179,Z2179⟩,⟨Z2871,Z7428,Z2871,Z2871⟩⟩,⟨⟨(R Z749 u16 16),Z4272,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1609 87),Z5378,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2329,(R Z6819 u28 28),Z2329,Z2329⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7672 u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z1005,Z4572,Z1005,Z1005⟩,⟨Z1837,Z5663,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z6978 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R Z7792 u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,Z7837,(R u65 Z23 65)⟩,⟨Z1035,Z4652,Z1035,Z1035⟩,⟨Z1879,(R Z5695 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3739,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z4862 u8 8),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2066,Z5823,Z2066,Z2066⟩,⟨(R Z2781 u126 126),(R (R Z7344 u16 16) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4007 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1410,Z5272,Z1410,Z1410⟩,⟨(R u107 Z2230 107),Z6609,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2891,(R Z7488 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4360 u22 22) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1669,(R Z5448 u22 22),Z1669,Z1669⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6851 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7732 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z4775 u8 8),Z1076,Z1076⟩,⟨Z1939,(R Z5722 u124 124),Z1939,Z1939⟩,⟨Z2647,Z7112,Z2647,Z2647⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3800,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1243,(R Z4884 u8 8),Z1243,Z1243⟩,⟨Z2088,Z6006,Z2088,Z2088⟩,⟨(R u87 Z2820 87),(R (R Z7366 u16 16) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4031 u8 8),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1489,Z5294,Z1489,Z1489⟩,⟨(R u43 Z2250 43),Z6736,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u62 Z2963 62),(R Z7592 u28 28),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u90 Z926 90),Z4513,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1742,(R (R Z5470 u22 22) u124 124),Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R Z6877 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,(R (R Z7758 u28 28) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1176 87),(R Z4795 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1990,Z5756,Z1990,Z1990⟩,⟨Z2677,Z7164,Z2677,Z2677⟩⟩,⟨⟨Z384,Z3859,Z384,Z384⟩,⟨(R u90 Z1290 90),Z5203,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6402,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2852,(R (R Z7394 u16 16) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z698 78),Z4214,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1584,Z5353,Z1584,Z1584⟩,⟨(R u45 Z2312 45),Z6786,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3054,(R Z7655 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R u87 Z981 87),Z4536,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1781,(R (R Z5496 u22 22) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3382,(R Z7779 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z179,Z3690,Z179,Z179⟩,⟨(R u87 Z1192 87),(R Z4842 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2038,Z5789,Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R Z7293 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,(R Z3895 u8 8),Z406,Z406⟩,⟨(R (R u90 Z1359 90) u94 94),Z5252,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2204,(R (R Z6534 u28 28) u94 94),Z2204,Z2204⟩,⟨Z2875,(R Z7433 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z774 u111 111),Z4292,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5386,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u45 Z2334 45),Z6823,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 Z3176 62),(R Z7677 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z1018,(R Z4578 u124 124),Z1018,Z1018⟩,⟨Z1849,Z5667,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R (R Z6997 u28 28) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,Z7798,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,Z7843,(R u65 Z27 65)⟩,⟨Z1039,Z4676,Z1039,Z1039⟩,⟨Z1886,Z5708,Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z7056 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1231 87),(R Z4868 u8 8),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2076,(R Z5832 u124 124),Z2076,Z2076⟩,⟨(R Z2785 u126 126),(R (R Z7352 u16 16) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4011 u8 8),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u90 Z1441 90),Z5278,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2238 107),(R Z6698 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),Z7507,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4472,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1673 u94 94),(R Z5454 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2479,Z6857,Z2479,Z2479⟩,⟨(R u127 Z3299 127),(R (R Z7736 u28 28) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3599,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,(R Z4779 u8 8),Z1093,Z1093⟩,⟨Z1950,(R Z5729 u124 124),Z1950,Z1950⟩,⟨Z2652,Z7122,Z2652,Z2652⟩⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,⟨Z1247,(R Z4890 u8 8),Z1247,Z1247⟩,⟨Z2092,(R Z6130 u28 28),Z2092,Z2092⟩,⟨(R u127 Z2827 127),(R (R Z7376 u16 16) u64 64),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z618,(R Z4036 u8 8),Z618,Z618⟩,⟨Z1510,Z5303,Z1510,Z1510⟩,⟨(R u107 Z2270 107),(R Z6747 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7608,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),Z4518,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1754,(R Z5476 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z6886 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z7764 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1180 87),(R (R Z4803 u8 8) u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1994 u70 70),Z5763,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2681,(R Z7184 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z388,Z3863,Z388,Z388⟩,⟨(R u90 Z1337 90),(R Z5211 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6418,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),Z7404,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4228,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1601,Z5364,Z1601,Z1601⟩,⟨(R u109 Z2317 109),Z6794,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3076 u28 28),Z7660,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z990,(R Z4544 u124 124),Z990,Z990⟩,⟨(R u43 Z1793 43),Z5653,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2523 49),(R Z6940 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3390,(R Z7783 u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3710,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1196 87),(R (R Z4846 u8 8) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2047 u111 111),Z5796,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2737,(R Z7304 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z440 65),(R Z3983 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1382 u28 28),Z5258,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2213 43),(R Z6554 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R Z7457 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z806 78),(R Z4324 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u127 Z1617 127),Z5393,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2357 109),(R (R Z6839 u28 28) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7682,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z1023,Z4596,Z1023,Z1023⟩,⟨Z1856,Z5674,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R Z7811 u64 64),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33722 ok33722)
