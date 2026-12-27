import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 88521357615255) (lf 864770297587531792) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503794375) (lf 9371783757939645825076) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432583) (lf 3539291) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 8855148807692109463576) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465414) (lf 8265042167208377647162) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 9002839860469435924516) (lf 16175194347) (lf 16175194347))) (node (node (lf 113810124955783) (lf 1080971123154092056) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716973740197) (lf 1144006672784883740) (lf 101716973740197) (lf 101716973740197)) (node (lf 729111) (lf 122609506451536) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 1071960077756121144) (lf 8523800691) (lf 8523800691))) (node (node (lf 954862087250813060) (lf 12886237248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227823600260169882) (lf 105563719991326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 936852085713534984) (lf 1040479) (lf 1040479)) (lf 17114816703))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 9371702673355143708688) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485861384) (lf 9298167918430513791028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960214593576) (lf 1098968479770247204) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380117200906) (lf 113259898847256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 9298059838636526469184) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 12617859114) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059469) (lf 138551552344092) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 15033171996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023623) (lf 14161576004) (lf 2023623) (lf 2023623)) (lf 1908953)) (node (node (lf 10330428896601853558792) (lf 16107724912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1432213955031851066) (lf 8855301933377975222302) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 843877) (lf 846770197829599244) (lf 843877) (lf 843877)) (lf 16980517057))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 8264979093723850162192) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 16375873652) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3277175) (lf 11476885643) (lf 11476885643)) (node (lf 16040419471) (lf 8265006119719660945432) (lf 16040419471) (lf 16040419471)) (node (lf 15101206729) (lf 9372081002112122585152) (lf 15101206729) (lf 15101206729)) (node (lf 7852679219) (lf 107764488110136) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 1080953531370700830) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973658265) (lf 1144019866924613660) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843417) (lf 116011631607876) (lf 1843417) (lf 1843417)) (lf 17114816755)) (node (node (lf 101715631349897) (lf 1144021520219095098) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028280) (lf 109962437656616) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 1098966279539032078) (lf 1990819) (lf 1990819)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (node (lf 10847144904496058220550) (lf 810731499300290584) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027366541) (lf 138552693194836) (lf 14027366541) (lf 14027366541)) (node (lf 8389533805) (lf 91270471270436) (lf 8389533805) (lf 8389533805))) (node (node (lf 43432789794827) (lf 3539327) (lf 43432789794827) (lf 43432789794827)) (node (lf 837768498751226002) (lf 10603446300) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 116009215262728) (lf 1744981) (lf 1744981)) (node (lf 13724936101521842143284) (lf 129756331606096) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46731190509573) (lf 12080144436) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648939) (lf 1144037459110920220) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 1071944681372106760) (lf 1826971) (lf 1826971)) (lf 16980549853)) (node (node (lf 10671579283) (lf 1135030264486920288) (lf 10671579283) (lf 10671579283)) (node (lf 46734143692805) (lf 9372080988917983051816) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 6789140490831622602772) (lf 16443613413) (lf 16443613413)) (lf 3277077)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 87421577519247) (lf 1143993478645252112) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503777927) (lf 8265006135112823734324) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 8707691946493453205524) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160359) (lf 7084306412609045069848) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644899552838074382) (lf 8855364999165921312826) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 9003074047650059616292) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 92369915805724) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 900818886352863260) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 1004400584444756004) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 1044939579771912254) (lf 2089207) (lf 2089207))) (node (node (lf 1677910023) (lf 13826023502) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472885) (lf 123155906297886) (lf 139101174472885) (lf 139101174472885)) (node (lf 2089183) (lf 81373255860236) (lf 2089183) (lf 2089183)) (lf 17114833137))) (node (node (node (lf 2483101701) (lf 3178809) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 9371756716550672252944) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035271) (lf 105565599039546) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 1062940782262845478) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 2885984269) (lf 138548666662936) (lf 2885984269) (lf 2885984269)) (node (lf 53331750363153) (lf 8855365002464456196160) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662138960) (lf 134151828045866) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88520417976457) (lf 810737553727979550) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 864793387331960860) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 15570985064) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 10330573028832560971784) (lf 17046683683) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575583) (lf 8855337962174994251806) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 107761535320076) (lf 1925349) (lf 1925349)) (lf 1843393))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 7379562399781945344016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695947) (lf 116561655005256) (lf 1695947) (lf 1695947)) (node (lf 16846266603) (lf 1098976176351641650) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559947) (lf 3375485) (lf 15944059559947) (lf 15944059559947)) (node (lf 104465014505614) (lf 8855337958876459368472) (lf 104465014505614) (lf 104465014505614)) (node (lf 15101206673) (lf 9372026963314640552008) (lf 15101206673) (lf 15101206673)) (node (lf 16846315699) (lf 130854232637496) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403111059) (lf 11275624488) (lf 10403111059) (lf 10403111059)) (node (lf 12953526441) (lf 1080973869248479260) (lf 12953526441) (lf 12953526441)) (node (lf 1777817) (lf 127558315638888) (lf 1777817) (lf 1777817)) (lf 16846250171)) (node (node (lf 6789122479188201341064) (lf 1008913531800387648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575585) (lf 131952670539816) (lf 12953575585) (lf 12953575585)) (node (lf 7852597349) (lf 134149948997646) (lf 7852597349) (lf 7852597349)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3408207) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 927825091356753944) (lf 15503515783) (lf 15503515783)) (node (lf 15906611397) (lf 139653010145376) (lf 15906611397) (lf 15906611397)) (node (lf 16980517101) (lf 97867541135396) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 1008893184392282140) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308436063486623764) (lf 14966439950) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664576181) (lf 134155988795496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840616371656237060) (lf 1008913530995081268) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015911276715) (lf 7084306415907579953182) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 97865662087176) (lf 2056395) (lf 2056395)) (lf 16980353213)) (node (node (lf 12550627467) (lf 1135039060579942512) (lf 12550627467) (lf 12550627467)) (node (lf 14295834821) (lf 113261777895476) (lf 14295834821) (lf 14295834821)) (node (lf 16443547813) (lf 93468420816916) (lf 16443547813) (lf 16443547813)) (lf 3424537)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104910) (lf 8855148803294062952464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 7600959377255090946100) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227529) (lf 747687708834709540) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110510650499205) (lf 3539297) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 6862999526919656341528) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 9371954898024021098554) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 12617826342) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361882121) (lf 1597468) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447573) (lf 1080962874132037660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777863) (lf 14966636582) (lf 1777863) (lf 1777863)) (node (lf 2023669) (lf 1044949475376562256) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 14228676692) (lf 10671562903) (lf 10671562903)) (node (lf 138551150198964) (lf 7379535385880762466334) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401457315920) (lf 936836692819181580) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089185))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079184) (lf 113259361976336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 123157785346106) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 11946688562) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (node (lf 164933992267812) (lf 7600896311467144855576) (lf 164933992267812) (lf 164933992267812)) (node (lf 15101206735) (lf 8855392024062220468288) (lf 15101206735) (lf 15101206735)) (node (lf 16175194345) (lf 12617924658) (lf 16175194345) (lf 16175194345))) (node (node (lf 720655664502898824) (lf 10603749406) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953443865) (lf 1135009369000722460) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 16376291444) (lf 6510288969) (lf 6510288969)) (lf 8389615675)) (node (node (lf 88520954929289) (lf 864793393975787578) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866527) (lf 9298167906335885885470) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 134149814779916) (lf 1925351) (lf 1925351)) (lf 3187075))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 810740302977712260) (lf 9298023783451228373008) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027415749) (lf 139651399532616) (lf 14027415749) (lf 14027415749)) (node (lf 16040943819) (lf 1098979474886524984) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3473789) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130854635749518) (lf 9298086838244058185752) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353681) (lf 9372081009808703979598) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727329415221) (lf 13960183888) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220629) (lf 1008898686447255592) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1135020364117164060) (lf 1531963) (lf 1531963)) (node (lf 12765696389844098957338) (lf 720652915320127496) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 208915598884980)) (node (node (lf 7969822190145161576584) (lf 1144019869408149568) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869299194305118368) (lf 7379562412976084877352) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 828750302298963988) (lf 7315693637) (lf 7315693637)) (lf 3408145))) (node (node (node (lf 22541129293829) (lf 3391829) (lf 22541129293829) (lf 22541129293829)) (node (lf 22542605918217) (lf 1134990677302804504) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298791108) (lf 7379562422871689527354) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826572574827) (lf 127554355527716) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113809185431687) (lf 10200834072) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864371) (lf 11274616860) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 116011094409236) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 846777896961245234) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516071190661) (lf 1144013272338382900) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001528610987) (lf 6862999530218191224862) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305045) (lf 114358336749576) (lf 15101305045) (lf 15101305045)) (lf 2089087)) (node (node (lf 156132597514252) (lf 1144052856904466556) (lf 156132597514252) (lf 156132597514252)) (node (lf 15369674949) (lf 138550545711156) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 101165002326036) (lf 7047274535) (lf 7047274535)) (lf 3375389)))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 1204363) (lf 1204363)) (node (lf 106113677910169) (lf 92368640737296) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874249) (lf 8265069185507607035956) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040680) (lf 103365100175396) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 92919001391241) (lf 3309923) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 9371756720948718764056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 7600959383852160712768) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 129753513033766) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851336) (lf 116559171977244) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702859460757) (lf 12885426204) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023635) (lf 14966784056) (lf 2023635) (lf 2023635)) (node (lf 2007257) (lf 1062977068025610344) (lf 2007257) (lf 2007257))) (node (node (lf 711652314142883974) (lf 15033983072) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823350956091) (lf 7379562407478526738462) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304993) (lf 846766899294666764) (lf 15101304993) (lf 15101304993)) (lf 2072817))) (node (node (node (lf 10000343173) (lf 3244351) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 109964048269376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 13959954512) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 11476983951) (lf 9371783742546483036184) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595529) (lf 9298167925027583557696) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177937) (lf 130853829984306) (lf 16175177937) (lf 16175177937))) (node (node (lf 936836693155233928) (lf 900827138461597726) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11511056563710483300376) (lf 954868679756480540) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14564368585) (lf 1099000916571226162) (lf 14564368585) (lf 14564368585)) (lf 17114833147)) (node (node (lf 101715631349909) (lf 1080971125435793466) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028280) (lf 98967321215016) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 1062952875548573708) (lf 1990891) (lf 1990891)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682161262724) (lf 9298167898639304491024) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13624713357) (lf 138552290541646) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234301610) (lf 134153036365940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 9298167903037351002136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1745107) (lf 9298240000213807661152) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 16376103028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 1144006675268616232) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104749883086422042) (lf 1135023662652096540) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056413) (lf 81372987424776) (lf 2056413) (lf 2056413)) (lf 16980599021)) (node (node (lf 1946378259) (lf 1144024269602144328) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 8265042157312772997160) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1071944682177413140) (lf 15906709733) (lf 15906709733)) (lf 3522833))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 6862900447727854010392) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970471896088716) (lf 8855301948771138011194) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 69826438324303) (lf 846774597486788644) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671480971) (lf 864780748853870616) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 954855485616750620) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 122606553661476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 1098981675117740082) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 810731505810817156) (lf 12483584058) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 8264952079822667284510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353237) (lf 8707664918298619166728) (lf 16980353237) (lf 16980353237)) (lf 14093884494345342271550)) (node (node (lf 10551960965571011592206) (lf 8855121781696298680336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302198343) (lf 7822257255745224917044) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3490077))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 927820693310242832) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512007) (lf 7379562419573154644020) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 846774596413046804) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 9297870665461944008728) (lf 101716168335525) (lf 101716168335525)) (node (lf 100948774286038799349235726) (lf 8855337977568157040698) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058063) (lf 1062952877159186468) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892706439) (lf 1135014318682636312) (lf 13892706439) (lf 13892706439)) (node (lf 103915996995749) (lf 12080021532) (lf 103915996995749) (lf 103915996995749)) (node (lf 778263) (lf 129757338665068) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 1098981675520393272) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 109961766567966) (lf 106115557187765) (lf 106115557187765)) (node (lf 778271) (lf 1044938476770623496) (lf 778271) (lf 778271)) (lf 17114783983))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 98965710602256) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 11141382182) (lf 16175145191) (lf 16175145191))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550758539) (lf 116558433779736) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 9371846814931498893376) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 107763548586026) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520417992841) (lf 139651063988252) (lf 88520417992841) (lf 88520417992841)) (node (lf 9002839869819446395028) (lf 16107044892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1630359) (lf 14966882372) (lf 1630359) (lf 1630359)) (lf 1908921)) (node (node (lf 10330573011789929414664) (lf 16912449571) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1432213954964701214) (lf 9298023791147809767454) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 942183) (lf 97865930522636) (lf 942183) (lf 942183)) (lf 16980385985))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 8855274904083629555728) (lf 1466531) (lf 1466531)) (node (lf 7181295691) (lf 138551351017536) (lf 7181295691) (lf 7181295691)) (node (lf 8255299691) (lf 828760198708920370) (lf 8255299691) (lf 8255299691))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 12819161231) (lf 8855301930079440338968) (lf 12819161231) (lf 12819161231)) (node (lf 16174948553) (lf 8855365006862502707272) (lf 16174948553) (lf 16174948553)) (node (lf 16846332147) (lf 114361557975096) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 927851479636181020) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 122608701374532) (lf 15101272217) (lf 15101272217)) (lf 17114816747)) (node (node (lf 119307817394313) (lf 900827140743299136) (lf 119307817394313) (lf 119307817394313)) (node (lf 21475369016) (lf 113260972589096) (lf 21475369016) (lf 21475369016)) (node (lf 1597603) (lf 12617629710) (lf 1597603) (lf 1597603)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3539273) (lf 11208417415) (lf 11208417415)) (node (lf 11342766215) (lf 10200776728) (lf 11342766215) (lf 11342766215)) (node (lf 15906611409) (lf 139652204838996) (lf 15906611409) (lf 15906611409)) (node (lf 16175177963) (lf 93469494558756) (lf 16175177963) (lf 16175177963))) (node (node (lf 9961376916589078724614) (lf 1597475) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1089973376486105250) (lf 837756396002066460) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 64327135043605) (lf 1004384090159480844) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 130855843250256) (lf 16980549875) (lf 16980549875))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 1135039055815114780) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (lf 16980549821)) (node (node (lf 10671579275) (lf 1144037461594194016) (lf 10671579275) (lf 10671579275)) (node (lf 11953940559313576148996) (lf 102266661453876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 846766899831537684) (lf 15906676933) (lf 15906676933)) (lf 3293461)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 105014032031887) (lf 86871082516496) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 8855301945472603127860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 9002839851673342902292) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 7379454317788934766616) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 9298086856935755857978) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 93469628776486) (lf 17114718443) (lf 17114718443))) (node (node (lf 9346855575561) (lf 286748) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 927840484519739420) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 122608164306980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 1071961177536184382) (lf 2023655) (lf 2023655))) (node (node (lf 2080563219) (lf 14227767331) (lf 2080563219) (lf 2080563219)) (node (lf 105565801365684) (lf 131951999451166) (lf 105565801365684) (lf 105565801365684)) (node (lf 1826975) (lf 846758103201513484) (lf 1826975) (lf 1826975)) (lf 17114833121))) (node (node (node (lf 4630585349) (lf 3211577) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 102264245534736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128106595147913) (lf 109963645616186) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 11409817642) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 7315218469) (lf 139648178307096) (lf 7315218469) (lf 7315218469)) (node (lf 62127843385361) (lf 9298086860234290741312) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792527921232) (lf 8707691958588081111082) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114908697043081) (lf 878300893987373086) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953542185) (lf 954865381221548060) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 15571083368) (lf 6510288981) (lf 6510288981)) (lf 8523849851)) (node (node (lf 88520954929301) (lf 17046986878) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117023) (lf 9298059819944828796958) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885)) (lf 16175079617))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 7600923328666862616592) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925323) (lf 123158724870216) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 103366442352696) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946263563) (lf 3391869) (lf 1946263563) (lf 1946263563)) (node (lf 130854635782310) (lf 9371846792941266337816) (lf 130854635782310) (lf 130854635782310)) (node (lf 16174948497) (lf 9372081006510169096264) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 1135017065582231580) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 134154580099188) (lf 1007691) (lf 1007691)) (lf 9372081034555501134010)) (node (node (lf 7969714099905612644488) (lf 1080969474624847936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559225) (lf 138549740404776) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 738678309751390228) (lf 7047258181) (lf 7047258181)) (lf 3244301))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035920284480454790) (lf 954846689523630104) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832672909) (lf 138554572243056) (lf 14832672909) (lf 14832672909)) (node (lf 16980484325) (lf 101166076067876) (lf 16980484325) (lf 16980484325))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 1134993975837704220) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 116009215361044) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 130857722298476) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190675) (lf 1080962877555081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276699) (lf 7379454321087469649950) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 101164197019656) (lf 1663131) (lf 1663131)) (lf 139104664527037)) (node (node (lf 837756402512576650) (lf 1144046257687216240) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369576645) (lf 116560312827956) (lf 15369576645) (lf 15369576645)) (node (lf 15369543845) (lf 846770198366470164) (lf 15369543845) (lf 15369543845)) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 9297870661063897497616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 7822320306140008218676) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227497) (lf 11007164452) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 92919001325701) (lf 3162467) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 8264952076524132401176) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297806) (lf 9298239979323086733370) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 107763280150566) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224988445433233416) (lf 105564055535644) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025317) (lf 1135006070465789980) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023641) (lf 14966669354) (lf 2023641) (lf 2023641)) (node (lf 2023657) (lf 1062963873886077008) (lf 2023657) (lf 2023657))) (node (node (lf 10268893319) (lf 15033172003) (lf 10268893319) (lf 10268893319)) (node (lf 138551351550132) (lf 8855274911780210950174) (lf 138551351550132) (lf 138551351550132)) (node (lf 193520556818520) (lf 1062937482385784844) (lf 193520556818520) (lf 193520556818520)) (lf 2089153))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453030032) (lf 116557896908816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107668971721) (lf 131953878499386) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 12349341752) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 164933992267788) (lf 8264979098121896673304) (lf 164933992267788) (lf 164933992267788)) (node (lf 16174948559) (lf 9298113881832055013440) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 107764085456946) (lf 16175194321) (lf 16175194321))) (node (node (lf 7674566190327676371080) (lf 13087522846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1405158271937314856) (lf 1144016568389681180) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510288921) (lf 122608164421682) (lf 6510288921) (lf 6510288921)) (lf 8523833459)) (node (node (lf 101715631349911) (lf 878307492936286266) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325151) (lf 9298239963929923944478) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 846774595876175884) (lf 1990887) (lf 1990887)) (lf 3227907))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682362613922) (lf 9371810759746200797200) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15906513099) (lf 116562057658446) (lf 15906513099) (lf 15906513099)) (node (lf 16040943787) (lf 104466222415934) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 3506557) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 9371873814539030609944) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 9371954912317672259668) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 64329148440629) (lf 15570796648) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004465171) (lf 1008913530189774888) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115755) (lf 1144027563506122780) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 76974940848136) (lf 1827037) (lf 1827037)) (lf 208915598884972)) (node (node (lf 7969822190145161560200) (lf 1144021520621748288) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1597507) (lf 8265006128515753967656) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 103364831641620) (lf 7315693605) (lf 7315693605)) (lf 3440913))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 1143997876691763224) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280788394124) (lf 7600923351756606799930) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826572574823) (lf 129753378816036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671497359) (lf 10939990040) (lf 10671497359) (lf 10671497359)) (node (lf 29140480991253) (lf 837761893560287260) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 1062965520469164052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547829) (lf 8707691962986127622194) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108257235077) (lf 1144013269854871604) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816351084699) (lf 7084360459103108497438) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843421) (lf 127552476479496) (lf 1843421) (lf 1843421)) (lf 14093884496544902529118)) (node (node (lf 1279038238836817932) (lf 83572547584016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295801989) (lf 139650057355316) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 12617678868) (lf 7986864231) (lf 7986864231)) (lf 3391773)))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 7084306408210998558736) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485877828) (lf 8855364995867386429492) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 936838893184614436) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468488) (lf 102264782405656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412361) (lf 7822320312737077985344) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 134151559610406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250834952) (lf 116561319460892) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322458773) (lf 13422362652) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1728700) (lf 1728663) (lf 1728663)) (node (lf 2007225) (lf 1071984267280367720) (lf 2007225) (lf 2007225))) (node (node (lf 1253401) (lf 16107044899) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 7600923336363444011038) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272225) (lf 91268860657676) (lf 15101272225) (lf 15101272225)) (lf 2072801))) (node (node (node (lf 11074084997) (lf 3309887) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 139647641436176) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 113262583201856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 15570567272) (lf 15638012073) (lf 15638012073))) (node (node (lf 13624254603) (lf 3277173) (lf 13624254603) (lf 13624254603)) (node (lf 16040419495) (lf 7379562404179991855128) (lf 16040419495) (lf 16040419495)) (node (lf 114912858284177) (lf 9371954901322555981888) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175145169) (lf 134152364916786) (lf 16175145169) (lf 16175145169))) (node (node (lf 936836693155217544) (lf 927831144039825438) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 106115288703145) (lf 1008911876090232860) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777877) (lf 122608164470840) (lf 1777877) (lf 1777877)) (lf 16980599027)) (node (node (lf 119307817394325) (lf 1135009371618508858) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223028280) (lf 7084360464600666636328) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 720657313769357326) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 1324080283297005574) (lf 9298239956233342550032) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15906463885) (lf 139651802185806) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 1062957274937262148) (lf 1941613) (lf 1941613))) (node (node (lf 43431850270731) (lf 3408255) (lf 43431850270731) (lf 43431850270731)) (node (lf 102816485367955) (lf 9371954879332323426328) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728707) (lf 9372026976508780085344) (lf 1728707) (lf 1728707)) (node (lf 64328208916533) (lf 129755526299716) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46731190542357) (lf 1144021519011135528) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124557991190806554) (lf 1144030862041055260) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 7674512142180183867400) (lf 1810587) (lf 1810587)) (lf 16980598973)) (node (node (lf 1946378251) (lf 1008922877850550356) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 8855337967672552390696) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1098966279941685268) (lf 16443580645) (lf 16443580645)) (lf 3391763))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 7379409281792660979736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472298741900) (lf 9298023806540972556346) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 69826438291535) (lf 9002812838871671652388) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124955787) (lf 878307490654584856) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864357) (lf 1008898681950502940) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1826976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 855787295641944120) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954846693886673028) (lf 12482797626) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 8855247890182446678046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072797) (lf 846777894142672904) (lf 2072797) (lf 2072797)) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399830) (lf 756683904920027152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 6912811079) (lf 8264979113515059462196) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3522845))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 1008885487810871312) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503843527) (lf 7600923348458071916596) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 9002812830075578630164) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 9371657641756916432920) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 9371846811632964010042) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 1071960076413943844) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892837519) (lf 1144021517937393688) (lf 13892837519) (lf 13892837519)) (node (lf 103915996995733) (lf 837768490630152220) (lf 103915996995733) (lf 103915996995733)) (node (lf 974919) (lf 14161313828) (lf 974919) (lf 974919)) (node (lf 1684415537856004198) (lf 9003074058645175894072) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 1677910035) (lf 13423370312) (lf 1677910035) (lf 1677910035)) (node (lf 139101174472891) (lf 113260301500446) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 720654015100207116) (lf 1843423) (lf 1843423)) (lf 9408965512754617893054))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 6862999522521609830416) (lf 123705863905425) (lf 123705863905425)) (node (lf 128106595147973) (lf 9372026952319524274228) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 828753601639153702) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454313395251101828) (lf 3162479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772115115) (lf 123155503644696) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 7822347334334842257472) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662171752) (lf 127554758180906) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 114908697059465) (lf 756694358199435294) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 16912449564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 14161674320) (lf 2023575) (lf 2023575)) (lf 1777849)) (node (node (lf 10330573028832560988180) (lf 16912769148) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575611) (lf 9371810767442782191646) (lf 12953575611) (lf 12953575611)) (node (lf 106994141370981130044981282) (lf 101164465455116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1974497))) (node (node (node (lf 11074183301) (lf 3473729) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 9297996761853464100880) (lf 1351717) (lf 1351717)) (node (lf 5302214667) (lf 139650862661696) (lf 5302214667) (lf 5302214667)) (node (lf 7181262891) (lf 103366039699506) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583335) (lf 9298023787849274884120) (lf 16040583335) (lf 16040583335)) (node (lf 14027399313) (lf 9371873840927309676616) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 1144003926154002462) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 954873077803057180) (lf 12416622745) (lf 12416622745)) (node (lf 1777865) (lf 116012436914256) (lf 1777865) (lf 1777865)) (lf 17114816699)) (node (node (lf 119309428072601) (lf 954868685058244672) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575613) (lf 116559507521576) (lf 12953575613) (lf 12953575613)) (node (lf 8929278100447367282850) (lf 114358739402766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 864774695634042904) (lf 15503532199) (lf 15503532199)) (node (lf 14832771213) (lf 131956428636256) (lf 14832771213) (lf 14832771213)) (node (lf 16980484331) (lf 6789167521225479897124) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961593089371192508422) (lf 878285499884830736) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089970077883973778) (lf 927828389891653660) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544308436063486623812) (lf 1004392886252634124) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443662549) (lf 129757942218856) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801122309) (lf 878307492533633076) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916399583387) (lf 1144052852273938460) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (lf 16980484317)) (node (node (lf 12550660251) (lf 1144037463741677664) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115941660810297348) (lf 105565196386356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 8191075032088930599054) (lf 6862900443329807499280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 1098981673104474132) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168319113) (lf 9371702677753190219800) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532684431) (lf 8855446063959214129210) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 97867675353126) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 1335324) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 954862082686615580) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 1062972118612672548) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 936856487249707076) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080563207) (lf 14228414548) (lf 2080563207) (lf 2080563207)) (node (lf 1135012671898730676) (lf 138549069316126) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1843297) (lf 10738565132) (lf 1843297) (lf 1843297)) (lf 17114833089))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 105562780467216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912455598217) (lf 113262180548666) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 103365502828586) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 7315218445) (lf 7084387477402337886232) (lf 7315218445) (lf 7315218445)) (node (lf 62128917192721) (lf 9371873836529263165504) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 1062952877561839658) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114909770817677) (lf 10603487262) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953542169) (lf 1008908577555300380) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 15839518828) (lf 5973385289) (lf 5973385289)) (lf 8389615731)) (node (node (lf 84122774184073) (lf 17046683715) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 9371846796239801221150) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 127552744914956) (lf 1876163) (lf 1876163)) (lf 1144052859925168320))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 8265006115321614434320) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663115) (lf 131954818023496) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 1044936279357980728) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (node (lf 130853293572238) (lf 8265069170114444247064) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085524113) (lf 9298167932724164952142) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 12752224318) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 12013756563) (lf 12013756563)) (node (lf 12416524441) (lf 954876376337989660) (lf 12416524441) (lf 12416524441)) (node (lf 614427) (lf 134155385405556) (lf 614427) (lf 614427)) (lf 2072701)) (node (node (lf 7969822190145161576596) (lf 1135012670153392192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953559201) (lf 139649252048936) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 10738630676) (lf 7047258149) (lf 7047258149)) (lf 3244303))) (node (node (node (lf 40133852209159) (lf 3490127) (lf 40133852209159) (lf 40133852209159)) (node (lf 1384489) (lf 1008889885857382424) (lf 1384489) (lf 1384489)) (node (lf 15906414733) (lf 139654083887216) (lf 15906414733) (lf 15906414733)) (node (lf 1135039063399416036) (lf 12617809956) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 87420906365063) (lf 107212584484888) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 1144001175226662940) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 122606285127700) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549845) (lf 134156257230956) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108257235091) (lf 1135014320561684532) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528610995) (lf 8264898036627138740254) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 12617580552) (lf 2056347) (lf 2056347)) (lf 139104664395965)) (node (node (lf 1279038238836817932) (lf 1144046259834699888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13490495621) (lf 123157382692916) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 8707628896098669903892) (lf 1892455) (lf 1892455)) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 9371657637358869921808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166948361) (lf 8265042163909842763828) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 801730904363253796) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (node (lf 828755251310133384) (lf 8855247886883911794712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092566125265038) (lf 9372026955618059157562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 114360350015526) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389073414974177288) (lf 107215269134364) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996881045) (lf 1144013269854748700) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777815) (lf 1099000916034355242) (lf 1777815) (lf 1777815)) (node (lf 2023609) (lf 1071971073140834384) (lf 2023609) (lf 2023609))) (node (node (lf 10671546515) (lf 15033720928) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 90169349013516) (lf 193520556818512) (lf 193520556818512)) (lf 17114734817))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 123154966773776) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 138550948364346) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 1540256) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (node (lf 164933992218636) (lf 8855274908481676066840) (lf 164933992218636) (lf 164933992218636)) (node (lf 14027448465) (lf 9371900858127027437632) (lf 14027448465) (lf 14027448465)) (node (lf 16175177961) (lf 127555295051826) (lf 16175177961) (lf 16175177961))) (node (node (lf 936828446616682632) (lf 837759151492251678) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1405158271937314840) (lf 900825483422728220) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5973286937) (lf 1062965522482430002) (lf 5973286937) (lf 5973286937)) (lf 8523833451)) (node (node (lf 101715094462601) (lf 1008913531397734458) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019871287689374) (lf 9372026940224896368670) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892547) (lf 846777894411108364) (lf 1892547) (lf 1892547)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 1026913085091496068) (lf 9371846788543219826704) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027415693) (lf 123159127523406) (lf 14027415693) (lf 14027415693)) (node (lf 16846250155) (lf 129754989854828) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940485) (lf 3539325) (lf 9731940485) (lf 9731940485)) (node (lf 11289920815357093109794) (lf 8265096191712208519192) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 696403) (lf 9372026969911710318676) (lf 696403) (lf 696403)) (node (lf 68727329300565) (lf 15839232108) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190509587) (lf 1134999476013858856) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909018) (lf 1008922871206674460) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810643) (lf 78074452492296) (lf 1810643) (lf 1810643)) (lf 208915598835820)) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 8855301938875533361192) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 936836693356052500) (lf 7852564549) (lf 7852564549)) (lf 3457297))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 6641539518842936737816) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062963874826322060) (lf 7822284280641524072506) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 62129856897103) (lf 134151425392676) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 113810124972175) (lf 10201096216) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412517) (lf 900812289282998300) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 1062972117538930708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443416757) (lf 9002839868166017318962) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 1144021519816441908) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001260109995) (lf 7379508364282998194206) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 129751499767816) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902398014)) (node (node (lf 156132597465100) (lf 7084234350616960499728) (lf 156132597465100) (lf 156132597465100)) (node (lf 8412670170696942895236) (lf 7379535397975390371892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 107762072190996) (lf 7449927719) (lf 7449927719)) (lf 3440925)))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 8264898028930557345808) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135164195684672269221896) (lf 8265096207105371308084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 1044925284241702948) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 105563317338136) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843434569) (lf 8265042170506912530496) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 97867943788586) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 123158389325852) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 13825064988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023647) (lf 1827004) (lf 2023647) (lf 2023647)) (node (lf 16443580601) (lf 1071986466303623276) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301641) (lf 16107462768) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823216705567) (lf 7822284265248361283614) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101206689) (lf 93467883945996) (lf 15101206689) (lf 15101206689)) (lf 2072769))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 7379535378184181071888) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 116561118134336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 15839002732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403045515) (lf 3342709) (lf 10403045515) (lf 10403045515)) (node (lf 12819193999) (lf 7600923333064909127704) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573265) (lf 9298239982621621616704) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 12617973816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 954870333990141982) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 1080969471201902620) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 1062965522885083192) (lf 14564368537) (lf 14564368537)) (lf 16980599019)) (node (node (lf 101715094446217) (lf 1135014320964337722) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028280) (lf 102265856147496) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 10738581518) (lf 1925283) (lf 1925283)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 1324114368224616482) (lf 9372080975723843518480) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 14832771269) (lf 123159530176596) (lf 14832771269) (lf 14832771269)) (node (lf 68727060930667) (lf 1062977066146562152) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43431850270727) (lf 3473791) (lf 43431850270727) (lf 43431850270727)) (node (lf 133603213615283) (lf 9372026936926361485336) (lf 133603213615283) (lf 133603213615283)) (node (lf 1990867) (lf 9372081019704308629600) (lf 1990867) (lf 1990867)) (node (lf 13724936101522781798452) (lf 134153572876356) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46732801155093) (lf 12080021539) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559987) (lf 1080987063388209180) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 10738532360) (lf 1827019) (lf 1827019)) (lf 139105067245757)) (node (node (lf 3959660571) (lf 1080980471888609364) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 9298167911833444024360) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 90169885884436) (lf 15638241477) (lf 15638241477)) (lf 3178773))) (node (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 7600770210677578252312) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 9371810782835944980538) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584177088541573222) (lf 846777896021721124) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892706443) (lf 900827138058944536) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 1080956277062172700) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 14966816928) (lf 729159) (lf 729159)) (node (lf 9298262528114529304756) (lf 882808893406216248) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087250813074) (lf 13087752250) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150619963546) (lf 9297969747952281223198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 855787292420718600) (lf 794719) (lf 794719)) (lf 17114816759)) (node (node (lf 10551960982613777399822) (lf 810727101253779472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912860231) (lf 8855274923874838855732) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 130851816718356) (lf 15638257831) (lf 15638257831)) (lf 3359007))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 1080943082922541072) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 7822284277342989189172) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 846777894947979284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 92369177608216) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 8265069188806141919290) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114734831) (lf 1098981674178215972) (lf 17114734831) (lf 17114734831))) (node (node (lf 7600770206283894702214) (lf 107212987154460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859460787) (lf 864790088797028380) (lf 134702859460787) (lf 134702859460787)) (node (lf 581655) (lf 14966620196) (lf 581655) (lf 581655)) (node (lf 2023667) (lf 936853188714823742) (lf 2023667) (lf 2023667))) (node (node (lf 2080579607) (lf 13825761358) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021045) (lf 116558836432926) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827023) (lf 78074720927756) (lf 1827023) (lf 1827023)) (lf 2089213))) (node (node (node (lf 1409359877) (lf 3326259) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 7084360451406527102992) (lf 123708011454617) (lf 123708011454617)) (node (lf 110514274869385) (lf 9372080995515052818484) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1044926383753330726) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053944578863022218) (lf 131951596797976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192777) (lf 8265069192104676802624) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 129753781469226) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 114909770817679) (lf 878294296917508126) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002857885867424645268) (lf 17046683676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002143725928598) (lf 14966980688) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1108019664322756792)) (node (node (lf 10330573028832560988168) (lf 16913031292) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405471) (lf 7600959365160463040542) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 12617613324) (lf 1892581) (lf 1892581)) (lf 1974465))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 3557105701) (lf 9371783738148436525072) (lf 3557105701) (lf 3557105701)) (node (lf 12175328513094792527882) (lf 113263120072776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 1062947379332612146) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 9371810764144247308312) (lf 16040386703) (lf 16040386703)) (node (lf 16175079633) (lf 9371954905720602493000) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 129754720993336) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 106115288604825) (lf 1008916274136809500) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 122609506680912) (lf 14564270233) (lf 14564270233)) (lf 16846315707)) (node (node (lf 119309428007049) (lf 954870336271843392) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575609) (lf 123156577386536) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 129751902421006) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 900803493189877784) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906513037) (lf 138553498501216) (lf 15906513037) (lf 15906513037)) (node (lf 16175177957) (lf 846770199440212004) (lf 16175177957) (lf 16175177957))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061900174174208146) (lf 954849988058529820) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12544182333624451366932) (lf 14966423564) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443662517) (lf 130857453863016) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840614172431630340) (lf 1008905283517022260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393259) (lf 92369580261406) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728667) (lf 93467615510536) (lf 1728667) (lf 1728667)) (lf 16980484285)) (node (node (lf 12550627475) (lf 1135039058432458864) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 109963242962996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845)) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 7084261372214724771856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 8781587009179482718228) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 9298167921729048674362) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 101166210285606) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 548892) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 1008905279020367900) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827033) (lf 1099000915631702052) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 1044942878306795588) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 14227767363) (lf 10268893331) (lf 10268893331)) (node (lf 138551351550138) (lf 139648580960286) (lf 138551351550138) (lf 138551351550138)) (node (lf 1585320401457315920) (lf 103364831576076) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089201))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079192) (lf 109960827043856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107668906181) (lf 116560715481146) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 1062942981286101034) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 7315169293) (lf 7379535382582227583000) (lf 7315169293) (lf 7315169293)) (node (lf 14027448521) (lf 8265096213702441074752) (lf 14027448521) (lf 14027448521)) (node (lf 16175194349) (lf 101167015591986) (lf 16175194349) (lf 16175194349))) (node (node (lf 114909770817673) (lf 10940039198) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339638497305) (lf 1080966172666970140) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 15973736558) (lf 5973385241) (lf 5973385241)) (lf 8389615723)) (node (node (lf 101715094462613) (lf 17047249022) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325179) (lf 9371900839435329765406) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 129751768203276) (lf 1876131) (lf 1876131)) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 8855301925681393827856) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893197963) (lf 138551887888456) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 1062950677867495480) (lf 16846282987) (lf 16846282987))) (node (node (lf 1946296333) (lf 3441021) (lf 1946296333) (lf 1946296333)) (node (lf 130854635782286) (lf 8855364980474223640600) (lf 130854635782286) (lf 130854635782286)) (node (lf 132505178546321) (lf 9371954909019137376334) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329415253) (lf 13154877508) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864792845361676440) (lf 1008919572671741980) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007643) (lf 1099008066416705644) (lf 1007643) (lf 1007643)) (lf 1711436586065756268)) (node (node (lf 7969822186296669536392) (lf 1135014321366990912) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526433) (lf 9371783751342576058408) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 801728704534691860) (lf 7852630117) (lf 7852630117)) (lf 3375377))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833174565) (lf 1080947480969052184) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906611341) (lf 139654889193596) (lf 15906611341) (lf 15906611341)) (node (lf 1957999) (lf 107763145932836) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 734173610880778264) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 810740295393411100) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 14161182740) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549813) (lf 134156391448686) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136283283) (lf 1144013269854748707) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 98966650126366) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 107761266884616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700)) (node (node (lf 156132597514260) (lf 1144052854756982908) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111478853765) (lf 131953475846196) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 97866467393556) (lf 7449944167) (lf 7449944167)) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 88521357598865) (lf 6641584550441164013584) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729259970569) (lf 9371846808334429126708) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 828752502127525924) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110512261111941) (lf 3260771) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468516) (lf 9297969744653746339864) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092016033906830) (lf 9372080998813587701818) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 127554489745446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023080250851340) (lf 109964249595932) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460773) (lf 12482723868) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728711) (lf 14161428530) (lf 1728711) (lf 1728711)) (node (lf 2007273) (lf 1098992670905106512) (lf 2007273) (lf 2007273))) (node (node (lf 10671546503) (lf 15033172035) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 9371783745845017919518) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305041) (lf 6789140486433576091660) (lf 15101305041) (lf 15101305041)) (lf 17114734785))) (node (node (node (lf 9463472261) (lf 3162431) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 131951059927056) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 139650460008506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145129) (lf 13154648132) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 12819194023) (lf 9297996766251510611992) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573321) (lf 8855446067257749012544) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 129754318340146) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936836693155233932) (lf 864780749256523806) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1405154423310975000) (lf 927847081589604380) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272277) (lf 1062972119552196658) (lf 15101272277) (lf 15101272277)) (lf 8523833403)) (node (node (lf 88520954912905) (lf 1080966176089964602) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 9372080983420424912926) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8707691942095406694412) (lf 1892515) (lf 1892515)) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 9298086833846011674640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906463941) (lf 131955220676686) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 130854501482606) (lf 15772246187) (lf 15772246187))) (node (node (lf 79174300680324) (lf 3359103) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920812058490978322) (lf 8855446045267516456984) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 679955) (lf 9372081013107238862932) (lf 679955) (lf 679955)) (node (lf 68727329300533) (lf 15973449838) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15944596496389) (lf 1135014319756378152) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532957843482) (lf 1080980466318344220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810635) (lf 720657313366704136) (lf 1810635) (lf 1810635)) (lf 16980599029)) (node (node (lf 2080612379) (lf 1144024267454660680) (lf 2080612379) (lf 2080612379)) (node (lf 614467) (lf 9298023796645367906344) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1062937482922655764) (lf 6778560549) (lf 6778560549)) (lf 3490065))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 86871619387416) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970472298791052) (lf 8265006138411358617658) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 69826572574799) (lf 6789203550022498926628) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892722831) (lf 13087473688) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 927833887449874460) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 116009483894820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 1071960077353467954) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 12482723875) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010609527555859234970) (lf 7600869293167915466782) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810645) (lf 134149546344456) (lf 1810645) (lf 1810645)) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 8264825971336519286800) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 7600896326860307644468) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463)) (lf 3473693)))) (node (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 9297915697060171284496) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877768) (lf 9298113875234985246772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960348811304) (lf 1062939682751217700) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110512261243017) (lf 3260777) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 8855337980866691924032) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 101166478721066) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520417992845) (lf 131954482479132) (lf 88520417992845) (lf 88520417992845)) (node (lf 9002857885867424759972) (lf 14227767324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826967) (lf 14966833214) (lf 1826967) (lf 1826967)) (node (lf 16443449529) (lf 9003074065242245660740) (lf 16443449529) (lf 16443449529))) (node (node (lf 31337759285257) (lf 16107044931) (lf 31337759285257) (lf 31337759285257)) (node (lf 1432179870104240158) (lf 8265006123018195828766) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 8302034753247350751392) (lf 6789167508031340363788) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 16980517089))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 7600896307069098344464) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 123158187999296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 15973220462) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 16040583339) (lf 7822284261949826400280) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595473) (lf 9372026958916594040896) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255348851) (lf 104465953177656) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 1008913529518686238) (lf 3422724115) (lf 3422724115)) (node (lf 12953526453) (lf 1135012667535654940) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 1062972119954849848) (lf 15101272265) (lf 15101272265)) (lf 16980598971)) (node (node (lf 119307280490633) (lf 1144016570873266234) (lf 119307280490633) (lf 119307280490633)) (node (lf 21475369022) (lf 105564391079976) (lf 21475369022) (lf 21475369022)) (node (lf 1990851) (lf 882793497424855054) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 711652306021744664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906513093) (lf 131955623329876) (lf 15906513093) (lf 15906513093)) (node (lf 68727060930661) (lf 1099008062188847212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602810945683) (lf 9372080980121890029592) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728659) (lf 9372081028500401651824) (lf 1728659) (lf 1728659)) (node (lf 13724904574675183108148) (lf 127557308317776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465157) (lf 12080930868) (lf 29139004465157) (lf 29139004465157)) (node (lf 105016045559979) (lf 1135030259721961500) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415)) (lf 16980549869)) (node (node (lf 3959676955) (lf 1144030866671910996) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 9371954888128416448552) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 6567779561946705330196) (lf 15638241445) (lf 15638241445)) (lf 3195157))) (node (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 8264852997332330070040) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 7600959380553625829434) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 8707691955289546227748) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671480967) (lf 1008913529116033048) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 1134999473395925020) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 116012436684880) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 1044938479991849016) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 12885426211) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 102265185058846) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778319) (lf 882808890184990728) (lf 778319) (lf 778319)) (lf 17114816751)) (node (node (lf 10551960982613777367054) (lf 9663905808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 9297996781644673400884) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 134150351650836) (lf 16040911047) (lf 16040911047)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p38064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2102853c15920da429681281a49e6716047994ff18b023fc2851c17702de0082850c1dd20d9427e2bc876ea13b11242b7509b8ad611e284cc171004141ee2be872b20f5425e3fc888f11a53cce79981faa12b14f40e650938ab2156c1bd509181de04e27dfcfbf077d423e0a881eea11b14f481c508b813621c2844c08d01020082418c8cd106121e646c88790a15421e386870f0b8913de29e84f69093212c424508591ba21ae458886aa10715340f8508180ea069a83fc15b034941f619e81c8a0f71dd47fe8592a0f3162c1d88f2aa0ef05d427b458f8a62129c2c7507581ea3d02839c4dd0add41c62fe863ca0df02ec010506d82b207ba835c82d0b4a229c44b50698a0e068a833c07503453f562ef82529f6f075c395839d03de3edc7ea506583de3edc46b505f8b16417a831c1e10041418629884a90b21417e1d38f2aa0bb15e427b505b81ee3d0280cc0f304651ff641f884711b2223c3fe888d203207ea7d0c4d91f4141667f98187112207ec402c84b1009415e7258e5905f6386282ac5730992167a829c5331fe641460d2904f91121fa646187e8a09b1c2c38385c4a09723647ea5049919a232c3a95047908e223c44685929f873f0c0fd4fbf9f7e235a822c58b075a3caa815c5812055410e2c59041875a3ed2805d00b0ff940fe3a187410b8940f626e87410d951f8e26c87e2a07716243a283b10f0940e626c857709ed40de26c84f689e70fa42795035896a112423950338bb219b2818c4d909e540be447888ca05b051c170502b8a6640042c9502983ba07ba813c1ef204b3f143f34fbb83ae061c7dd81faa047061c7f35021872a0efa80fc1970806149a80ec7fd11b2406e41f83bea03314042c950178dca1bc480ac68b0d221712809c6e70de61712808c15b1fa713547e9500f8e621d42806c549039940262c09008a01723644424fd58b023f52804c593110a23647eac7fd11ae3f527f6c5811fd9401e469888f0ff207ba802c1e301ce0832801cf2720030ef47ffc88d111e211a7fec8851ff7236446b4ff982ba3f6a7fbc8851e4d3fd615285c49faf0e6c7eb4ff38a66164a7f8c77511ae236441f83bc9fdf0e6c2c18fed9f7a3f6446584ff119a221c2c94feb87fe10f27f4c8cd11953f9e2c1839703be07ea7f2c8cf10e613a27f1c8871e4d3f8643a888f11a61d427efc7511fbb3d1c7934fd18a920d2c7e84873918621ca7edc4d50a5613a43108f269fb316043958fbd0eea232c46688da9faf16043958fbd119623343ff88db1fab07ec28487749fa713a443988c30fea07ba7e8c219032207327e7c7510b263d1e7a388ca9f9b1364378864f0b893f2e2a787509f931b343a846eb8dc61bac2e24803911e200a7e3cf4903dd3f1646687f29f870ef47e0c7fd1f7f236441f4fbd8e561d427ddc1ef1f731ff47dbc8d90fe13ed60c88f2a9eb716147ad4fb387f21072302c57707d213d2301c6050c06149a032c23f0c0a01927d8c5b90b7a053417347ed911e1fb27d7c0b901ad3eb61db838e9f5309047d44fab8c9a3ea605c82a69f4f03042b74fa58a921c2439348119022231441483369f47090c0a3830d1ebd3e862b884f69f3f151431d872690ab220c42a4f9d88b611bc2b74f9b880210f27ccc76b07253e5e0a38f95807e05e27c9c4590add3e4620180209f1f0f5427183e49f1b0e5c5b74f2184863c8245ec5390a4d0196032826a8f7f1efc45e4f8b8c8e19b27c4c1e903ce00823d8c3a506ed0cce40887b110520cca3d7c7af00093e1e0f3837a9f0b17943364f8387aa175427183e69f0308f4022831504b1207e23484570add1fbe462881e8f871f0c3f74f7f8ad211da7bec0610a4d3dee03285269ef317dc31e4f7790a622ee45388ba9eeb04fc360823b109a1ec440f82d69ee708f40208250912b08f444a4f71918a20427b7c23d009217ac12b4f699ed220427b6c3db00c212342ff840a9ed71924325856e9ed31ec444d86189ecf1c5c14d4f65847a1b142f4825900160b927b1c3d9009217ac1fa47e38a7613e212ec23704b91eee0b387bb0fc5205e46288169043231c410447b8a2a1c9a23ac47b0aae11d27b0c44d08ed21462a3843c8f971f2c45f88509ebf1b141734f5d847a01242f58254901722fc40540c38cae030c15348958bd21b14173800b04b11ed63da88950b493d6e2b885370b3d097e11c805304bd3d6646c87fc887f013c21f485f9162217a266c5850a7e13342cf442f8b0a12c42248490884b10bc21285269eaf3b143508ec69eab193c34b4f538e921d1c2e24f519e5e0854328c1e3004110fe2f88260887310fc28884388c9f1944327856e9e9f151c0e748718a8e0742310c8870c3f233443845a18c42168430f4f4d83c603127a5c1ed0b223d263f98f47919a221a7a2c44f092d21b62c485270efa15ba3e0c7c110d93d0e1a08175039d140e28485030ee93d062c383ff089212bc2484f3f87fe125279ec3ff0b0a12dc2484f3b8e7e1dba79cc3ad15593cde160837c9e6b35946b582771ae53cce3ba8f319006223c46f41d383ba0d520e4c1d30a2a07221bcc36501820a9a1bbc3790ada0dda797c19503c20852796c6650cd61712795c1e5041d3ca62908513013e10ea78cc69f0d3a3c62793c57d0a56164a792c5330b1d02ee05b80bb0add3c8e2de85a9008a0962790c14705c9) (ReplayFast.packedGroup 6 0x145410a51758bc21c9a8b9c5e10cd945c6225856ea2df03dc249516d81ee04e28b5c18703ae07e28b4c6890925459e2c981d7110a3d640fc4fb99f7207e28b1c09d22c545963b985090345458e2a2863b2255458630f915f910e164a8aec56d0f09456e273861f110e16423e0c4810d461f044595159832a00828abc72b0ee945562b58496a2a70ec43d65151a17e1d428a7c5450c76414e829843aa29b233c3a8514b8c121c9a8a4c449091d451e1fc8484a28b153424146218b2218842745143832a053a8a0c71b206d44fe1ca8214a27b1ee4432513b86a20e3a896c123011e223a891c7af0fb9446e32982a6a1c301242f58258a0c318ec21e90538a421c9a823c72707be182420d501f8fe207ba7e6c44909213eee229856e9eeb15340f74f5181e604d27a5c63b08711c1638285a49e870ffc21a48d9a09e3fca466c1512071231e01c803d09e9231602d852691870fc481848c18cb61d4a45fc74d224522e63728fcc916315fc89648a78a7a446a452c32d21c1228e2be9052913315f482348978b063eea3fec57d0ff9224e1788f74911f162c7a848838afa3d2a440c57d20c1212e2c5901e887f09e421f477b8a7a3d0a0fec58303f9096e11b825a85af08ec16b42d584760b5216cc23b05b10a8611c82a087c70f541f143e587aa0f921f3c3d507cd120e2bf848289d3135427444e589aa1392275c4d509d516562be85948eeb16043ba41f98b0607e20ffc58303fd1dde2c087768ee716043b944898b021dea243c57f091112162bf8486890315fc24042498afe121211ac235049120d642588348faf223c3eb47f9911e1fe2430c88f10c11ece45f87b290ff231c45c484f918e213a3efc8c70fbd20264638808903b22c440e47d591621f52285c8c30a151ef646687bc828323340a0481b919a206a3edc8d90fb520be46c882e907b20f44514857907a215a3e3c8830f8d1c164538704905b229c41647e1914e1f8243dc8c510f51ebe46287ae90fb23144524837918a20da382c8c10e09169644b85a490f7224c2d24865913216922a8c8810aa11f6e43e85508f7b21fc2a8450b90f6142a223c865088d05063ed8140800b1ef400247b78f6e00123d9c7b30009098611b82608b1f15f42c741fb8b0607ea89cc5330b2315f42c8513780320b9a89ac14b05c913ce29c857709e543ce0c8820e8ef316043bc50558b0a415281ec54721e53cfe25c8f3ea05b090c8164f8380663e0a7afc2431ebd225618588949ecb0c2c7b24f458b0e3d1212cc23d04b1095e11e825687eb0f641fa46cb89ba1b2a1bcc24106f1053e26f814e84a708f41294255847a0952128c23d04a109ae11f826a8b3f16142cf44fb89b213ea27ac4d909e913e626c84f88923161c248440b87b6102a153c241054d124e2c38492891f161c24744958b0e125224bc587092d1e162c4878485cf090c17342e984860ba2172c24305c90b8612182e085c7090c17142138b16084a106c58b04193cae2c58f2a841f162c10742118b1608427e9c53f1fa51c36386903c9f5709047d540c38482030a797c58b1e5d44ce0c781caa263151431a8726842b162c10a512f8802149a896c1f90a9a120a895c3ff097610f2792c5330afa069c8278f24a253112423b5127898a10da892c58707fe149a891c7710e561eb43a886350d9a1c9a890c6090841447e17e82ff1cf9447641887fea23707340e8816d211140162c59004a233138c6985117818e0f7c32d84749fcb1b647f24fd38b0a15cc260859e915b1b647e9485d8d5222b442e4fe589aa3f9288ac87511a5444e0eb81ee9f9f15f47e74fe58ea2058c7f24ff38afa3fca073c0e701da0082888c6872075443e0c890788b2715f42c9510d8a4610f27dac58504363ed2465c8cd11961d42885c311069d44262c1818703f5441e0ad90289fab08f47ea510582a240da881c1510399440639e873b0b8943fe25a8470a1fb156c2b6876ea1f7230c42e50f9a09e068287bc4ff1fe143d644890290ff7212c3fd50f38322085c04d81ca9e7f1a2479f48d791b2160446b8774904722fc41150f18e6e43be0ee839d2013402428084ff1e6543b610b90eb8322162c0798139041a020404681e10ca143a60968470a1cf162c87350778a7a41da873c3b3041d3cfe2c58f3ea1cb03540104f3f820a3cfa273c4d509cd438e2c5839501e6084a870c15921bf42ec1e150dd80ee046a86dcfc5108143661fc841e915b230c45650d782a2417629d905ca1ab08f418f50d382c607ba863c31f218e0c827e9c1631fa51ee600288830f7143460eb90598b06416283bc6f920ed433e0c381a489ef13642bc84f6a19b0e6c1de50cb83d211342b750c989aa054427447f3910e23343f981f0a18f011412a50c5818e07b2861cfc50fa121d644788748fb3212c3ec47d38fd21f4a433c8d910cd43062fb8696835300dc06b41a1835214040d050418b0a086c82050bf8a9e07ba85ec2f703dd42ee0d290b98fd2210a82ec4d920b913ce26c84f28c0b136430250b78086035a457c8b1115d42d60a890b383aa07ba82ec6ed20b941fe297907ea0ef13642bc9076a16306442c58217041a07440e680e721613cd674b82811e6942c60b59088911b22344478847078542be0ad81ee9f87160c7e150ad89b241da855c10b03e13f061cb8187077a3f047f350a99fd2)) (q (ReplayFast.packedGroup 6 0x4c162c2851f0b16143c11782310102073a981c72b20112a3609181ce94430e5c5de495b8b12147c2878a21151a256c84481cea1df1cc487752fd809e4bf2980c04f04c14bfe2f7861aa5fb17d413052fb83ae07b297cc1cf045d4bde29585908fe71fcc2ca483d8b0a162c1184815907a205297ac055020d4bc69788d18a5e70be474352f19a5609f4683485784fe35aa3e5c31f09e20c72068c02f07c61f2c06847c990ae1f22935c3a924d54bbe2a1822520a94bb61fc849b090549ae10e926aa5d7088c1e852e98d8a0b92973c5db0bee194c37285c4a5cb0be41778e68a5c7015c0d68e66a5c314ec2bc86ed20611a0e3418405091d4b7e2bb84490966199c1f88470a5bb03ec7a651958af64652218c4310bba00f41fa50538a8a414a96dc5310936164296cc145017a008296bc5310b21402e27e85070b22402c0fd48df894219dc46f877309fe14142c891b5a36a120246fc8dd11be21ac817848109fa164296ac53d011a05cc0e552bd9b4e39b41578ed49d5b18c43934e83915e222a6b2ce8304fe09cc6b24e83a57a358a733c039014d36e6193814705d136866dc8e671b420aac6cc4e67855a399a6dccdb91d060aa475652d3801200640bd52d1800e004c0bd52cf84e639b2966c03b2597179412a46218a561882964c7d911214b1e10c820ea58b17a41294e67855e399a961c0bb231d4b06061865306f215ba95fc08700414af613c8e60a577488485050a583e2430c08b4ef58a66429273dce9d1d6e0aac7344e05803205fa700c0bb2532035a6efce011c0a39ec17e8dde9c0b0bec17c8e049c033bd470082ff1ced4ae62f28252a56f00fc0bf4a41819e290295ac04700414ace1d580e6a563011427d52af808a012427a52ad8a961202210c3df08414aae29b8571254b40c49529036a553079411652a7a06e40c40a392a5808e05e2951c4cf0c7210f2950c60509a54a7e797929f042a223c2b5840709214a7e291819709224a762278020a537125424985230ad60852302c5390c094a6601f804309e94a5e04180ef0261039e94080e6a52b098c16440e781ce194694082130422065c328529381d203bc0105291811e020c010528f8a9a0922934c21d24d14a362b48470a5170e9c0f2837aa513079410852878a2a148c21d5285898a10e2078c40701e21242941c00b05c9496e04e925aa23b44741aa528183c20654107527f8db23f6a407c80f07c5450e0f09142a4fb0e9c108527b832a417a93cc187114548be066922ea4ef1f1c4505275910e3fca852c159214949ce0f0856ea14b429485052718e7e0dea937c1e705c949b636482e4a2b3065c8ac526b81e60842934c3a924cf03cc10952658752084a931c1d72211498639887529fc33f84274525f854e0b043a18784a4bb36c41548ea8a4b718e42678438a4b339b475082a91b4d495e1558ed4a4ab01147fec5e904b110ce3bc8ffd0b2110a621984290a4d494e2fd85f90a4d35366a68e58a4a3179412c5115a22a3ef2927d02f0b21353672282f51c3134ce6a68d0b05ea34ca926c4ad0b29492e44c83bca4930564451524783ba07c2922c7e920fd490e46b8884a4833f147f141818af619a4238417d8302002c0be523f82b6228a91ec1051e8148ee8da8484a473151431a8434a46f48747935235899604d2919c009014548c63ed87f0a45f0324002c3e310ae0012916c04101ad48ae05f8020888f1ed42235229820a125a913c72b1fc948963268f84a44740a4910cf491fe5487e0ad8ff3243b221c7e29112a4373f1c7f952198966124a90bc3dd0add48560348438a42701dc08c52118db2403a907c6090d5148362928214a417077c1ce8737201148262f292078082096204bc097004118ce12682968c5718ac31985c4a40b098c14a486590ca21541f152038c660fac21a52018e8a0dea8ffc6530b8946b606f91ad049147f6152837ca3f7037c0fc51f9800e09aa407c857101d47de33b872b1ff646ac3bb80d9072a084a8fac1d703f547ce2058526a36346c40fc51f1880e040c21751ef89c6108241ac355106a23528f6c44d08f147ae1ca8f2aa3d3444c8f3cf490b2547968178592a3c702d406b51e18e8a1e128efc3ff091d477644391519f8a3fa48a851dba05e16528ecc7070d95475e29281cca3ab15ac23b51d38086179c1fa51d181e200828b0d16109d1473e1fa85e308ed473610a91cb81f203fc0105169896611248b451c98e7e0e1c3b747df8fbe20aa320c6410fb5471e1318066a38b0d348e1c0990391470604c81d0a37f162c29085170f0a08142b751bd8a22148c0e751bb8c6217128dcc549069a073a8dbc52503a146d6435888aa36706440e851b18a0e120a8d7c677090a092428391ad8a9a07e28d5cffb10ce1cac33b87730a0a12128d4c66f0f0921f602c82968cfb226c43e867ca34f19bc3b9474fa22a1d3a8d2c689091d468e24090850ee54686463829ca33f43ec20e50698842107c2719068834f141c0d3519d8ad211e28cdc0d9042946660519197802605e28cad1010add432636690c8a3271cac3b95191807a00dc23a518f807e035a8c6c54b0ee5462e2a78774a3130a8c1be518786ea15ba8c2c3952307079410a51818072028a8bfc01902f145f629d905d0dda054481881a307be141c20e51058d9a44128bdc44d08e545e61fc8482a2ef) (q (ReplayFast.packedGroup 6 0x12de29f83ff096e10da7c8c3db1f214eee7f48754a773178c2ec8434a76f18e435e4fe182ba3f829dac72b0e6231f29d9c39b18d14ec6420854f20914a5e0778263252e3eac16653af8dee1ba480a53ad8812181a9d5c09d08794ea69d48c77073632429d4c397073a32ea9d3ce7d1de20bcc7034835906a403a9d2c60105354c9e2df85bb07ba4c9a9d1c09f05351f4e3e9811886b7011412b423b847208ec1ad53a1808a49426dccdb9063d4e7e8168d4ca73b16a42d5874aa737051c173539990fa022c14e53978c9a0a9a9cacc31073a31a29c9c2650b894e462f28256a71f1b0c3a5538d9c9e375c0cf8d5ea3a31cc43958c908a1f143c2b740eb81d647429c5cf6f08714e262f48256a70f101c24b516f897e1a248b748bd8b0e0ffc45e5385817e0b429c1c5eb240d21f643e829ca703313c03a8a38a6ff30ac03a8a2aa6fb3d1c807537b8802181a9bcc82f06ad21f643e80a2a6ef0cec1e85375933a2684010537383f2036424b5371847a0c729b7c08508714db61268326a6d717a43b75369918e072a985c397186d24669858919172d4d9e85483be9fd714fc25b8fea9ca7394c2ce8f06a6cb38d49b1c59d1da14d8615385a904b14d7e1ed84db0a4d44ce29e816d22654d7616d9358a6b739d477682ab1d513a8e76d82ad1d454d660c7814ea3af144c8eb53578326019a8e3c0ef0807100c8e35355897e45b2979cecf1db2138c6f9491b8806019a48cc39725e501fe48c891b004101f6488890d0041000603e800100fd4d4e193831d0d8a0ba29a8c92f126600829a7c39714554d361d69288a697084c10885150ab6167a9a4c399164d4ce62db823f048216f434b82caa5e70e645c74f579eae3b0a92fc0bf24bd3f7e36c8fde90af09f442b44d785fa4bca0a0c4d702813f5e0eb8fd6a5bb162499c51bb8bce46ea963c191258d113e22792dca2b714ac8ad505f8322417a902c5372409495618d9254a63f0b7438652ad8cee4ab43bb523782c648da419c72b07364022401c355106620c440188db263d4d1e80e81fca53b1254249840725394d162c784a7111622bc355505f8432417a45ec4d911794d0e24d83f90901109e29185150c721acc21e405b80b6109c2055341915a153c7f2533f83ca162c39f857b0add4cf60f2820ca677085c0c881d1200a422299cc4db07b615243848526a66f1cdc46f5335813218f27f0c6d91fc1493e92788d2a66714dc2b89030a6630f741ed84bd01ee1242997c3d907ba15cc2648470a64f1d2c2b74e0b835a149a6f2cddf1c160bb46f2531f83be4c6e1ce8775263314240fd4f2580e63c920c0c4cb03014c3e1b7856ea6133a7c1558ec6a60f12640c0c3d907ba0602982c3d907b6026c2a384369acb35946b98e7104e23a5a91cc3d907b648e297cc1dd1fdd428629d84f49e870d2c8064f01a2723d248504ef79b9e0bd46e54e859dee3c041768e848e9f1d3c27444b989723d0a902c57109e946ee27883f4a02318a48dd4fef8a5e4042696c6610d4d33a63d3866c92af020c90249538d0a1a042e2495186120dea493c24304820dfa41ecd1d124e20f41db895119d2254a4a8c3b712a20e1c2c285890f5a249c41e855d0a3a154c2878d2d0e4e1aec316863519f64c3c4ab803f02ea0fd42384d2d876e249c41e8ce98632255c674443f806a08d211bc237087d347e09580d699d34c3c67d4ce784820a9c2dd8020951b0104965495b8bbe2566020825492af161428f858b0a1e4c640e64955825208c24a8c3b726124c9c68f483d907a33a46738cfb124e20f41db85850a3e162c28789511a3a347c98289531a5a0abc683831512ae25524a9c51d0b12161428787670f5a1ad439349518ac2157c4a889592636254c97c49598b0a147c2c5850f062a08bc4abca8d0461254e184895292ab0edc98749538b12162c1da82bd06fd0b6636082d892a3339c68382a919d20af4689483d907a249e67d83b7263d20f628e850f1a3a20f449392f1062e1c9a493c0d919f64c1c68e883d076e16142c5822f033608c4084932f0ac2157428e851f0a1e4cc41ae835f070e031439386cd0632073c0a7895912a2254c7f78927124a42224a9c95712aa42224a8c95312a242224acc58912b2256a998c3b70a3a143c1c787630e4d4cbe28e850f0e4e0c5c14e85850b164c94118532d8b121614991c6370f5920f61db8cfb260e347406c883d26464cac993835d0e2e0c8a995c5df26554c9e2c58589076e0ed2991c5850b164c9a41ec5890b0a162c41e81350d764c8c3d652f98b0a147c2c5850f25f14cae148932980760952989c28b26254c9e0db822ea60f0edc68f8d1d260e0e1c98453079a3e4c1406c83b70a3a16242c2850f0f5a1c9c35d86370d6218b468e83b70b0a162c118822f071e04d40db808d04aa0c8c1b082cea60b34741db85610abe161428f858b0a1e0c1c18b8319029e1c5c98492f1070208c411793050482073c04c808d05464c1a992c099045d4c8e1c383b4a6431804135531f868a4c3a98ec1b9045d4c6e091883ca63308c409481cea62f17f4135405980b201541665309a61216242c593159702311468cc39d1851344668c8d0704de3442989c5fd26230164135530f8b0a162c117530d84ca0a5a64dc53119354c262c5930926170e6c1cc8b7ea61316242c58c37072e2e3a983c94b0041) (ReplayFast.packedGroup 6 0xefc28488d6aa27219c7fd8248a2133cc4884540d9f8a3fa4a0655118fe22324a06d029201e0544a06550f8c9a19241be550da1421bf26f0cde105ee3a02a85c60323e554260ac8896a89f219c7ac944eaa0f476c4595505828a05e2a28c4d909ba1bf27f5c63b013e3faa8c6c4a928a1092624282490a0a4632a81cff32a03224442494bb87320efa842c68928f91226251944b2975121e0ff81fd0a0e14242a6854f090e421424454ff8322086c10943e582ba0f92a7ec00b00120d84a7dc2a70b720b9aa7cc41707c553de1a290b1a162078499d54f5911a4932a79c4ff1fb153c60ad8896a9df077c1cb81fc8a070e6c28153738306148c9b94c9f8206327aa76c43108f1516e3178627207d140e7fd8f590a05512e4338f5928b513f6400944b10d613f424254eb910e53a67f4946c91871bc429d88c28807022c20151c7813a471a7e0c32d1f8124669858918a9cf14ac27444e58a5613929d5c4cf275545f62bc917ca0d314d48344e0189b23802973c24125cd539645c84f2998712b42548cc2a7e74fcc23954e38d2645229bed37d0b25538637684f2a8470c2c36286fca637077c7fd8f590e6e4c6a346c6930d1a1baca1154df8736318aa6ec695299946b606f84a329ae16541ca88850f0a3d64433866f235920964128890a9b718b439354d9886200f41fa85e70e4d412e1cd904aa28b128c8a2450383fa07fc2a78502a9af128c2ca91451109535635d86b508e9534e31394d1880210d2a67c32d188522c625180df0a6222041fc88852896219c45854cd875e4782a65c4a11a5953262508594a98f0ca48a548cb9196210246bc8d7107d53167ac8ffb0eee1de42a79318a98719bca3e54c18bd21bf2a5fc3290e4d52f630a9344a97722142ca54b98bbe52de0228258a96b099414d54b38c9a19b2a58c5e10df944767fe911d04b152be3a3874920223d4c3858726a95b0f741ec8478a9571cac3a954a989be137417254a7915e34b2a52c69528f941c62ef828720e1528e43d86dca9431de428292aca93f237c550549d8cee19e44cd913ca9371cac3bb5445889a4e1e15180c4993f11249c345d3a88a174c64f5445894e5112a4cd01105394db619d936c917f151445f54978a7640e2a4ac635087119fe94981348a731d2433f8538a28b219c7ac80df03fe07f428391448a73161c22484b30a724522a49c6cf0daa44f2a48c4ad291f3ffc2c854678682519a070c0e10cf644f2a46d31705a1522e22680c4a42f136c90b5489836e0a6aa43ca4909463262a40d481149212b464f54858a4e005420554838952126c52554818952129c527537184864dc2a3fc0891e9d51f607b84b528f7112424954798cc251de398859328eb3d1c3a954738fc2214aa38c4df09ba0ba2a37c4490a72125aa36c73128d719843a95469895a128c62b535784c64d5aa33c09f1e9d519603481cea5bf12cc34183db2291486622492188d0713642c3844909661a0c96f509d8b0e4272a31c4a301be46c64338f590a9e152c8d8545987e613d28d7c0df235d46b6a2c91aca8c3186ca2fc3e328bb213c44e51ad894646b2a2dc0df235a51662838484a8af198435554558f6a20e2a29c449095e477aa28c07502314ef62c3868320e54b7e96f93bca0e717147a99072a89f037c8d8544da35a219c4429138a8973d644428590a33f126c8cf92da8ba7129c2e95449896a30ea862d2932189511e8f392faa88b128464c506f8a36064c8375443880a149a8dbc513236d46267c49189004143168628130a88319dc59b543f82b613a2a1ec15b222550660639418a877003400e8178a8730b1c14d5437a54e1c322e9c49b195100a601485d3046950d67f89417a82e0ef2a19c147286301140bf542f8af647228ddc047237550b642483c2a8570abc71e54298ffa0efaa13c5eb07e950960228250a8473cb43b7542190820f0a9aec16b26b9507e1cd8b268097151c0b9804aa83b423c81b541b8af2136439f876306c63e4c8185419826204ec06c84990905505e4208fc5217d50567938b1ea6170e6c98554139d061aa2a08c7fd0779503e0eb8fc2a81b1b347d0540b848609041bb509f8df2427aa04c15d1611501e0a89028a80b03c47c454038d9a50069fc9038a7ff4d0c55e485f90be43629fec2cb059e017c13553fb8bc6178481853f982a2444a9fbc03f02f54fd681290cea7e7178c33653ab8a42144c31c93aa9f9b12d47e64c89a442491a641c5b10cd931fe63f84a70936322263fcc7f0942320a1bcc64d06f14fc69498130a7df16f433653ed9b4a0ab474f53eb898a0fa423953e9811e04c29f3d02f0b1d4f962a384c508794f8e1df90db03e14f860c38aa8a6bb079c9ae51cfa39e11ca9efc1ef27bb436c1df48b789923d6a43dc87b116d4f6e1698354a7b3132c23a47bb827e1eea88ec3f109f504f609e813f22394eee9dd8886904b21241df47bb8f7620929ebc0cf03e1012e1f788c725324abc02553d5a03a07ea88ed11d1fcd4a161f4809b250914e628b856e810b0fa429c8f91010a10da9e9c73126ce1d429e8c0df268d4f3e258859ea79b150c2cf53cb87e24cca8cfd19f11114f262e286630cb3112c1528658a36b0fe424d91b4a78f0e5c61a53c5915e23429e1c39717c54f061cb8bfc8def1bdc37485c4a77f14240ff53bd9ea615ba7d0c5371f41)))) (q (q (ReplayFast.packedGroup 6 0x4222218c78716461e44632848b1866155424c8595110e3f140ee81f1018e40a40a88fe9110a15f4891819118d61cc480787090a921d4c366848d0cb640dc62f84d521a61f6c5f78441068a11e40e784310e4d122e89181910762460c06c8b230f2231942aa84990b2a22443ec8849110e3f1444288670e1215248f095a30cde122c0a88c57251e07ba2aac79118ca439c6198555224606441d8918301b2443c51b95ab2b591556891910f146e06441d8918303ca26744d084a928d2313407d810107fe151c2c4844928a61a2c3c1868f224a155426f907300420fac04a8436ab5b54bc2ca55aba246439c619910f2b41568e1e1811906525192ad0d595146d439e87395a2ab2b033c591523b81b2408410a50e7964607743c88c650afa448c0c887310e12152424690e7110a221c7e28fe9248e40a43a9900f018e054432d86cd206e317c26a87db088211da873c99d0b261654793853118be313426c912528d2012c51b448d8f22319489181910b1215542ad8527091a28dc10b90e6891b0fdc2ad855907661e1410a866f01b2123462b946924765462abacb23214b033c8525123a2461e4463251238f261c245918b8b03ae2674620912302a256ac1ca957523c21a5462b9595146e07bc7e288871e4e4b6cad08c5eab57054459195a983ae569e0f787f11f8a3d6444391f50a02164a891d1232b471e1c635512398821c245918b8b03ae26744d091230a5622b47938bef110a221c44488671f8a3fa487d81ef2b460e54aba91e10cde1a4434586950a920d148098c570e4e18248ec862f189a0fe49a1849b2b4b152c20d84e30ea1568e620959f904a3c9a891cc4116461c245c581d7224628dca149595872a55d48f087452b29448e62f959f18be26748918f59110a164c29895a180963132891cb2303ae1ff41de832918be14f40cd899f133647d40fe81830a02062c0c68593039e221c04c8fc5179207bc0f8832b005a02ac8918166ab3f14f44ce89a1072a55d48f090172071567606c8112ab37068c27480750d9a3e7c6265599aad2315aacbc0f3269956568d6869518ad564e8a78bc8ab1f1f5c4234f2586523c94ac753eb80ea3132042d5930ad6156c262860527d6012c0a2950501a6021485155938ad6156c26283ed01aa11caac8c3ed012210daac7cc4106922f22ac6c545087953fe0c894fe86b717a41ad54f98b9653e2ac5c1e50e8a0ec41be4f699ed20982ac4c57707d211c2ac3c3b3020a1e142b4856d092e148c10a5323a6461c9aac2c18f02d6558a87cd0f90b25560e061864d1f4e0a9aac0c29d0536092c1319188a00340047f9557f89e6134a7e5cfcb03e155f61218241070155ee26e82e6aaf306441065577806e072aabac397186541be20b80d09f87064c4624f1d9e3a384a731c2ad1cc5320e2d38c829e3b38ac1548d8c9e37063c8374f198736075c3958ff10bf314247e144258bf2494c2128f158a760fd2789cf151e323c4434d8f129e2b3c5478d86a11e39495e73692571d41447e00582e89e073c0c7034ef19de20bc417d8e789de339f417a8ef09e07447c781538b899e18d49c58d64836b020404d81b523e555ce252944aa21f085c88751d98b8a3d4c37382dd23b149f6110927caae3064410d933ca79f15cc9e7556f879e38d290dc5a70bfa1bf439351e5aa56084a401c73703be0e74401489982b2486a0e9c73103a521ee44c83be904f13fc8f247bf865a21ec36f413d8e620e5c0ef8fd71f6e200c98d813d05ee551c36088c9104e52ac3df85cf0dbd55b68b885c4aad70414ab4c4b128f553fe10d854329fe54a4107556786560f0a41ac731106955961a68f9eaac70d148065561aa2622128c5c83f11321ff47fd84ff231502260c9808910e1557e98d8884a41b48343c2555d8736531480d555b9fd252aa8cfc6670b89406629883f9233d2196107901904290f561ea8864aab30e94153555788da13eaaaacdd31cb20bf47254f778baa3ddaa2dd45b0f09554e2ee83f4aaa3104c1f14f7789c63e3c7bb86e0aa9f138c7c78f770dbd388617982f71c4155362d8863caa97019413580630a4d3be606b80b704193a1e77c8de31d0e0bdc73c4ef99df2380c17a8e0c9df30bfc1798ef8aa93004400480a0aa8f1b0416b5545801209522e6c5cd04694a6e082929aaa870e6c44b50818a6a4202aa0c5471f2200840448436aa7f06440e8933b024b0494a9ec1e1041954ee0c9821701da0832025c09b0a8e15dc1f48605098a012c21b816d1f22034c8bd547382ce51cc1f35539880210ea186c30d1e4154de0a281eaaa6b19dca894fb9a88e14047dc5533847a08fc1a382949f73075c7dc92faaa633f144438594a0fb088c04d907c899b087c266552fa592045a980cf710fde4c042d182d68f93172c20b80010f920f8aa96c8d3205e4bdaa95c549069654a60e881cd00aa00e496c55278bbe095aa92d1c301323e0414a552389be13640bf52658322086493253698a7a05cc9b455218d8a0b8aa8fc19124d154760c89005041a04e40f0908886b70c6c1ad551b8b9608dc409c3e3109e204a1f2c5d71012213c1f28234aa33128c2ca55178a02141c20f5385a70a0a9a79bc1e50e8a3cdc81d4951862a2542856c53d2159545632a82a69a033be474382ed1e0533fe67f8d010add330e2518cc291af1cac1cd81d727aa) (ReplayFast.packedGroup 6 0x2c8c218d029083f0544a4b405188621e0c1db841f00a21eb2307c1d710650146028841f18d61e0c2188c6d1646086c399405180a2183c62f4051886231b420f8c6b0e561e0c591805117de3f9436c84ff1fae3f645c5839507323ed4619460f883e31ac3c1843118da2c8c307873391ae2e2a307cb23086231b43c1805117de107c635873307325444a06882f1082074c1de82ef05e240a4245d0971f79107e092841f146e183c62f848b11025384626448b8c1e317c591848b110e3f1482e8151222640a45c58733a08630ca245c48b043631943078c5f20ba0544376857909b21e0c5918191083e28dc2798c4d11022214443889110ce3f1442481ef205207542a68c3324761cfc976909d18ad183e591841f146e01445f785039e4e058c4438fc5092b033c0fa448b8f06107c1db879b0461107e591878300a22fbc2188c6d0f36319420f821717160e6c0eb923718be41740a895a6883f2c8c3c1879b18ca10c4636854900a22fbc20f8b8b0736462c91b83bd18be0ca4195905d1792054404c911303a21fc40c18f5923e9107e59187830f3631942188c6d2b2e30cc0ee83990e6e122c0a881ef03fb1fc47e28ffb110e1dd427f859281c307940c88217041d0146591878301c230cc2188c6d0e6e0e640ee805118ca150c4ce89a1092a07f4635841f171606441a29585201a07440a881712052472c3f8820d105e3fec0f183570eee4dd414f866f00b112560288c650b3a125220fc783164610c446b8c6c83fb0144092c79b18c903869ae805118ca150c24a899d1342038411281fd17160644ab89005024a03b484c81ca83fb1e0c2188c6d1646235c89240e180a2319424a8783086231b451b80e117160e6c0fe80df0962315a0fecb2303ae12640fe88010faa07ee067811681c301448208c6480a307ec619843118da125424c87830b2a221402880d90a062e2c079858d020a03fc07c80e109a507ee2188c6d092a12643c18b230b2a221402880d90a062e2c0798a3703ba55d2070c43118da125424c87830b2a221402880d90a062e2c0c8935d26ea05c404a80e480a32c8c3c1843118da364451b80e1186655dc5c5839b03ae01444198c6a81c310c4636849509321654442899d13424c6cacc4051a0ee317c6c88a37086231b43c18b23092a12642ca88870c3e22147ac899f13364d74abb8b8b03ae402c281904b03f6531402887350e66060c0c5841f025e03840a880e58a920d140e740e18a563f6ca2384e7005e02ac2ea80e10f661f34072441f886231b459181d70f06125424c8595110a412c39987350a56222487d899d133e26844cd8549068a0744845900d00d202648448c4d02a22f24054841d083e3f6c2ea83e10c1e44f2abbc191042e4cf2a95c58d0f5936462188c6d0f06125424c859511222124ad78d9117164a760c89021875a460a6c8c109086231b43c18b23092a12642ca88851eb216341db81f70736075c8a281fb0462531462b81830a0219bc6c8902102a20734288910f8892125a810cb23019e511a6c8c783092a12642ca889110920ca41e044958f060edc2188c6d164626744d0910f18ca54ac51b9021171608c41cd81d721e2535c4198c3318ae31ac9ae907718be3c9c4428f590a0653140fd80d90cde56540c18fb9092a4a746c8851102e255da810d52b146e443c63295ab020a40847dccfb909523132ad5d52b146e443c632946920431e0c8878c650b2a22444249021086231b43c1910f18ca165444888492b5656bea5d8c32ab57443c632859511221f641a28549032254ac51b899d13424d748c180d9239605c40e78069023154ae4ce89a12a5656665c594f78a9253daa95c783221e31942188c6d251f0e6c891d18b077d443e3c1843118da2c8c4ce89a10a86443c51b82250b3e15d463583452b0a42c45c59123018e04dc09d808d2525443e3c1843118da2c8c887821b17160e6c0eb928f1eb253140fe866f01b2037cacc528f8f0610c4636839b203544963cd8c6aa247075c1cd81f10fe23d647fd91f50a12455a887c5430ae6167a3c1cc41091a15563d48c64891b123462087831f8a3fa488785490696088c5918555086231b43ce8c6b0e561d4c0f881ef1f7a0abc0a886cd0392475c393932b1c25443e3c18fc516461554ad081f0a1cf024c0e750e38dea42b23c1c8870f0628dc4408c4d0b2a3ee67a094688f07088c44385930b2a14c424c8c4d013604e22aacb2303ae07745c5905f186512365918c41086231b4246855518651a3e01d81c88aab26744d090f11716064410c83a92a564b1a246cc41091a28dc06c8b2320be2e2c1a585490f3a31ac067843118da1cac5918fb902a215542c99167110a22440c185091ff61f640e7877300d219bc08a84a928d2514c62645558a6214ac626860518bd12362aa80d9091a165459181d70a920d2c1118885110e3d647e281f903064fe40e6455589321554626849b01ee315a2aac223133a26842a3809b0696422c0e48523031e10dc0239292891b03cc5c5443188621e4c620448b8322085c802899d134240f4626848b211204940f0820d01ea315c24d8e38891740f46268531042e0644245443196461e446329123032226744d08555093216544438fc5086228dc10b910f186640a40a8903d189a14c4092848b83920ca4871924a824b064410b9005024a)) (q (ReplayFast.packedGroup 6 0x30cc7e5c1dd27ad3646591806f146e0e1c63580cf1f950ee60288aa7164644e4448884911121fa429981591e0230cc19681a5030647ac1dc4ce180a208cc03786f51cb1217e0288aa71646319489c88871f8a28dc5c5819d83ae4f5a037cb2300a22a9c51b806f1716061c0eb819d19c2217c6329139110a221c7ac8fc5215607e242fca3700a22a9c6708075189a01bc42f8fd299c328dc0378b8b033a338462f8051154e061c36684f3189a14d46c881a3209705448054d91946e01bc5c5819d19c2317c36684f31646075c0288aa7030e1f943f48f59111247ec0fc913918ae0364632842f09623e8420391811ae1338659181d700a22a9c0c3815b0a5e068c3f287e70fd23d647e2861f111247ec08084e72272315c06383df18ca1124441c573096211ca0cecb2300de2e2c0eb8051154e061c3668a37033a220c62f815b0a5e068c3f287e71eb23f140fc810d0201220e51b86cd00de1264028878318ca14dc2b8859f10bf1ea4115419d9646075c0288aa7030e01d4088810f189a07e43ff8fc5020213cc62f410182b607b2037c6cd146e0144553885f18be067424c810100d201bc03a807300d604446268bc9110631ac36c8bef068615148304883824a0144553852f1646056c4cf899b000a49d2145c63b2b1900167e2861f03da139c0ec81db0baa0012080c19d10be317c1458a37020231044418c6b19c21e8c6324ce1820a51a2441c051154e14bc591815b0f5231946c8872b0932014455384a928d2164c6268449110a22248ef8ffb0fd219bc8b24101833a12640288aa710be317c2978b2302b60a2c3668a37020231ac36a86cf110631942548593189a43e44438329066233845e48c6d1f731c247cf4ceb8f2231b2441c051154e14bc591815b0f2231b467087e71106068a670cb2300a22a9c297815b1f8a187c7f481f509ce445ca55488380a22a9c0c481850a121cac06c8b23133e1f4446d877302260334064810518ae19eca4e410180a22a9c42f8c5f1646056c0808c3320523f14443879b1fe63192080c3b7033a2c8c0288aa710be317c0ad828b146e1e6c632823328d203ec0808449267e137c6758ce100724dd20ceca370516217c62f819d16460144553815b01b22c8c0678119088b430c0fa419d910631947dc8a3700a22a9c03580751106319442f8c5f0a5e2c8c0ad86cd133e266c0ce90990fce3f1430f910f09ce1754825419d946e01445538075189a01ac03780691106319442f8c5f0a5e2c8c0ad828b01b2267c4cd8507030a0674a16886f10ee139c1ef85d5096e315c24184450009443e0fa8b22a13301445538073179201d46268069164641fc194863b1f3e1484260958c91070144553885f18be14bc591815b0516036451b899f13364bdc8ad88910baa1f640678882a09748bc810c1d903dd220e08a888300de01d403581d903b6001242fc28b01b2217c08290208f0712a43c1502180a22a9c63286cd146e51a489c88910fb213cc8c68c4ca0171b34a4b4fb58202428a42fc6cd26663e840a883df05162c8c51b95a103ea217c0828c568fd705bc8e5428b8d9a0a2c3f58863946e218c7da8c329f731ea46204fb5a6663e8402383df1f6a1fc442f8ffb18ae26744d0956909621e443cd866f253e31b4635839529353ed659194071f41218e99983df0ae201445538a37133a26840f284f31f66313462b853500ea127c1fc841d10c61f0c41990209f6715c426c93cb2ad2427421785ff1ea5217e3fa90fb00a22a9c2798c4d0a6a01d424f8fb28fd70a2c2b9828b18be1ea46208051154e14bc591815b0d9a28dc3c8879b18da31ac3f58c33220e0e643f887f51f8a3fec3f488731082455c1de86ff0a123ed23f5ca370fd6315c217852320411fae3c88c6d0f3631ac3958b230a820144553852f02b63ee43f583ad2306060c83f87e71f8a187c7f481f509ce445c3a947eb83ca162c0288aa7133a2684194833117921fac24f8c4d1f3e1464290870b0e0e480c2e294af22e11fae0288aa70a5e2c8c0ad83ad230614947cf8c4d00ea060c29281a30e4e1fac304885e9f7316749a64f258b0213540ee91070e6e48c2399c56d04190a2e51b8c650516317c7928a3718ca3ee43998c3316460144553815b0a66164444487e9110e187c6208233267a060c292907f1f6b0ca4198959b17913c967dc8c5f0e6630cc5918051154e056c8ad83df0a66164444487e90d9a0e9c8c1818320fe068c194806900ea01ccac98c4c8e672c8c0288aa70863056c29990f50b210a2e6328a371f722c8c0288aa70a6616444438fc50d9a0a2c2188c3285171ccc620828b1b231e4c636428b8e6631041d39183032e079410881f7051520ce0c1851500a22a9c81b8151034601d43c1c4f318991cd685190368a0b15e42b7428b98ca31042928523030614541a884d9146e3ee43668051154e26744d08f250e4e0f343ce8c6b0e561cd4145910f0bee15dc84e88c31ea50a2e3048c65146e3ee40288aa70a66164444490fb110a3fec43386cd133e266c62b957f05161dcc28287010e060e7c240883908861ed427985d508363132145c051154e19bc168931705163e7c9f58d708e6b1cac6328a371f72014455385330b2222147fd87770cde443cabf8f068e67319451b8fb900a22a9c2998591110e3f141db82330e664d3461947338d9a) (q (ReplayFast.packedGroup 6 0x228430b50638ba200ac14083e310a6215445d88a10dba19842d04f8f80663e3a810c13f2601213e427901a934315dc4d0501b805653e27b4c5df240d3cce08e91e29c5b0aac7154ceb8be2014c7b442d9827e0b6262bc5e9240e1f1e62b8d8c87cb227445083e50f8e01ea636ce2d05523862635c5b90df9205640a861c98cb51742d04c5f862e3ff262bce3d055a38aa626c0990aa9310606f81d7214930ce42190fb0fd2545c8404befa396223a5c5c32d24912c8e0eb9428954f3d7427c4801873653123f9c1dd019e1fca124c80511c2200443580df0cee09223bcd5690cde1de251bc3992495268602492b0933f08cc1188191230526760ad8397112d266e8ac852691b30e6c42fd31b20351f360ef93d48aab15242aa46bf813204c2321d56125ed15561a681d083db4b24909412583ae4f541df8509107e21047fd8fc5217e1dd2071c0cf2b5900960ad84e6800b00140a8802516460144553815b20ba317a058c79b00490016012812500a22a9c591858d016231040f68c3301c631b42498b8b03ca00145f7832d249240ac285c18309770e54432449387364342002c025000a317c05881ed18664b8437c85792392310441e873f09b2207a0f6c051154e488c59140cb843a565a002c051154e23640288aa7000a22247f9400580a22a9c299806f10e6139c1ef800518ae032c0d1806903da31341ff84bb07c3151421b41ed96460144553853309ce0f7c012806f133a268420991390af612d4224888701e211cc7e280c701aa034c0f692fb004207745c584df267e30ca065c58700a22a9c29984e707be0094037899d1342061c5c580f50af612d42248493092203c423984710bfe145c06a80d30cd64404831856e800b001462080b18f3a0092002c0b1189a2c8c0288aa70a6621cc27383df29ce1b34002907f03460ca419880692b2500160288aa716463fcc4438fc50a6621cc2738005005e07d2002c051154e06240c2888710e6539c591853309ce17544cf899b000a0f8c42680cb0f5d038e3c3802481632c8c0288aa7093644e44438fc51eea01445538b23093644e44438fc5110a219c1fc853310e6139c1f094e70baa4d0c97686d10162408407140b1815602c408040e389aa2c8c2be806f02120144553899f13361ecc3e6850b0aaa44f435f80e28aab15f432180e38fb6075c071450b8a6615f42f980e3030e142a012c06f021201445538b23133e266c635802518be056c297855518ca164c44288871112219c7e2861f1fd21fa485f911303de07d427387530a9a07640ed80c7005e0f7c32d8475096a131462b8c4d25da1b443d987cd01c51b46026818903451556635806f0f5231042aa821f0da1155603782298a824152012c02518d601bc2aa8229043e3104368cb8b0da233aa36bc32d214d1b465918051154e3c64aa1832d10be2fba2aac0250a6e415403743a7830e075c1cd8f3280db03cc0739299118e04c2012c57700a22a9c6328533164631ac4cf899b0aaa11042248c57074e2fbc0ac8a37110a221c44488671f8a3fa487d906d03ea42fc0ec81db0a761d443a986cd0dae1b442799031189a0f7c24d83f92686406420d863f00da00942f7913c946f01447f98aa6874f1554226856b00a22a9c63285330b26221c7e283a7171633849fc8b22874f01445538b2318ca14cc2c988871f8a01bc4ce89a119c2054451b902918660e9c8a94a3782ee428c8ac80ed0429233e0f2856e906715b4432478386e6461a2aac051154e2c8c63285330b26221c7e285550f061fae6c890be8f0715546c88b2318d601445538c650a66164c4438fe90ea21b342798c4d0ea6196c7e2888510ce1364037899d134240a40fa81ef222630cc06381d50a9a2e2c23c84770b160fcc25a856f18ae1d1497687ad01b20e9c10e86508aab01445538c650a662c8c26c8c6b00de2fbc0ac85932576221c6198fc51fd241b485f911303aa1d445c586cd0b1614ec81b90310ade0fcc3a281790f5a087493d406f80de2c8c0288aa70aaa2fbc3c18c650fd6317c297943f1fde21cc2a788cf0ea244923f5c55517de1e0c63287a900a220cc24c8f5b045615c429b899d13421bd43f590368f0720cc0378b2300a22a9c51b85331fe6221c30f943f18be1bd43c14bc990e6153c8a6455590662c8c0288aa7146e05647da8c41217207d40888bc90fd222242aa4bc980a22a9c5918159106612640378a3703420cbc5e487a918ca14cc254946922c231341ff8c5f0a8a18ec887c3e9086942e60288aa71f8a221c2aacff30aa93ed60ac832d1f6a07d4855cfc528413ed60888f17878642e40d048339066310407d806f164601445538a370f361e446358c6d1f7a234c46a87f91092218c5f7885f0929218e19683c290bf15040288aa7164605440ad8c5f0ae21bd481b47eb90c605dc3f548338f5203ee5918051154e28dc6329139110e3f1407d8bef02b212521dcc0c90f5e21341f340fb8772217c0378051154e2c8c63285332272221c30f943f18be15dc44487e91f8a28dc4ce89a1215630cc1c183a7221e1bd44198f17230655fc07d8fb4a21f31940288aa7164644e4443806f0a66187ca1f8ce118bd42ae591909983ba07bc6c8c15119c31bd4a4b43b990be01bc0288aa7164631942999139110e187ca1f8c5f1fd23f1451b8c4104660ee45f78ce11b22) (ReplayFast.packedGroup 6 0x26244ea88f70e62162c2a4819126be37644f088849bb315242c5819126be1cc47938dd90fe227867fd89e09bb3152495a92db0b1606449af86ff07b240a42ca951902a212646ec83991fb21b3427c89909bb323ac98289d893ab37644d3496993124b6c4ea85950932128c2508969260a296a6ecc13d11ee15242c5819126be1bfc1ec92e1135e264439b839924863c9a4eec19125b925a64c4849b09324c1c91c89d4827b25a409e8988900b133c91c433989422772100c7370cee1dda09ec19b040207dc1cb9023100a238495a899d21a204f44f889db0e6e16142a089e1033104f64ce819b259204f495889de84034ad41008dd913e20ce4a8189da93e30f644ef92e113e1276e1ec89da9bb30f4c4d787370afe441c3f884d503ba1f6c2218fc510821fd44398ffb105e14bc1cc877704761dd41de867b0e02131e1968f828403080419c83d9244626444cc89af02a20e648288fec8673066c95889908403003c00f801b002e01f4007819b003e13840bd87311fc216fc1a885bb0e9a1d2c883815b0fe23f143fd8ffb110e23547f987530cb60ce4911873113c2162c3a6835107b20f7426d89af0ae611c41cc8777264e131c337820093c31bfc4d783990ee908069398201000a26bc49fc6771bb10ce6495893f107a15cc19c49db93c24b844ed52c983be0e5c82c90230ffe3fa47e283d9123a441c814900f13b60544828c6cd0fc525a64b48791256a056c911496992d226424b6c331078525a63848589076e0f64970853b26be060c3c892c909f24ad436686f512da403c82888d302b240bc7f9896892db25b4a67924913c14b263c881512447003c00f801b002e2664911807ca0a326644b18533065a41442c952b5801e007c00d801700f94ac61ec800f003e4814999929f8dea05e2813d027219d3a0639f8e809fc314bc7f052998a761bd427c4e2d8dea38b293dc151242f14f427a4e818b16079490b4e2d8a7a38b26f2cddf1bca0bbc1798e80a4e716142a0935e915b14b44564db78aca157c2934d9f81aa024409d4d979b2e367c1558db6a46354bc2c8519b83e204540ea919aa45f15e481852039ed640ca886c045062a0942438c8710a8e44328eecff302b247728f5c5e928454706181836126c14666a969210a31b12b43f943fb87f20fec2235187a9d2236a84ac175212943562c984ff22ad431e86a90c6a2cb0ea4300c21d0b1603ccacb926b24d245342b381e30a2a1494aa585b10c02454e15382cea29b0874079959724d60b2416881e322354496120823f01e60ea416451178322313285cc57b2139190e25086770c85429610f9596a0cf060c8c1506382b23c5a810c43d08720fb47c84ff7820a45a27dfc26f1d893eb627181ee9f0750fc01285d529453dee196940e9eef1cdc44e4f338ad611c2716c17509f120064008ff69c5705d46704e278322085c8224e118b2614047f34487894a121a6dec6f51f4135467fd88670cee1294a5044878736121a62bc191114303cc106489f86520e54a7f44878cee092406f848683ff061c06f839b049207fa44ecfbf0eed02c63d280b091270cb40ae90ce90ff14d48334853a55e3ff2416c23f047a0a5a410cf7b2a1520660eb8fee8fbb137c939430d8d8a0c323e9ce2704fa38423e2c31725891ebe9958d708dbb00e48cc40898136422c04481c9031e4ad2356c2232381066600b801f03324d7a341c1f9110a14042c84617898a11da2d1c5770d050ce600d801f03d6485a187c1d711590b660eb8187214d0b5e03a87d32101097e2ec86ad0cd904ae178954680f7172c208869f0b460f8a013ce2d004e384a027c8190541009e0958e371c6a097c71582ad0bd601247ae8f8104b2317c13682eb060636347198e411b9a38c409f84611c720b5c71d8291050e3574711819f004e408402787c50fba01ec0b3840d09c2509a16bc13f0d82173c13686a105b235741428e230be2186416b882111390b663608419033e168444d889d113e1fbc43f882d05b21b7419c83510e9a3eb212fc12b1c560ab47168e351c260c3c71b93831b1904ae71582ad1c5a38d4095825f1c260c3c6c68f691c75097e716825f1c2508e600582e6816708e4059804d0f5d097e0958e3b04be38d471582ad1b1a177c7c0802b0ba201049038c5f05d60c0c7198dcd1c8238c40cf84e3027e51ca12fc12b04be35749958e3a84bf38b4709412b9c6a0f7c71582ad1c5a097c2068417082204ac30b8e13061e214c7b9825100763542429c28d1ab904ae709804524aa0c546c68d5d1c7204ac06b846500220064051817f037e40c240ac17f02f21b8629e90308c2f37347168e1304be105c2e88e2b055a196c30b8c571c82138c6c68d5d1c663dcc17e826d050a388c2f88f8310a6215445d88a10dc2198430c46179c6a0c5c7208e331c6a0c0c27180330ba238c444983e684bf38d471582ad1c5a097c7098d8d00823dcc62f82eb062a39047bb8dcc8b47215430b425f9c5638b42d1802b04da17441568e131aba0a146de8e230be2205412f45a39c6a38ac1568e2d1e66168c2f88e131b1a388c0208283050a317c7198d5d1c82418c17582fd05e2481c6e68e31109f16ac790461d8c3a213c44e4f338ba2517c13685d10c3936f67098d8d1b7a00ec7994f8f882e00aca8d4f77806617447c78f772a9e215433085a30c2f))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa4a5584870cb64cbc474407f894a0922037c07f133222c405187a500dd028e051821b256222c44c485bb0b6a1a643c88697135e23a433b800f0436007c0bd84a51bca23dc4b28910827b0ff41e140a39162028c3c889ae814704f44be877111d226242dd85b5208602c434c8697001e005c7e980a30cee358447588f691c701fc4cc48b180fe04f4458821f133122c61149597136913f62a0890287fb491442143d380fe1e444cc433984fa358a0d6c1ad026106064cf934c80ff01fc0c088e880ff01fc4c4890506720f4c4d794d709120e6c33b89830f4e01421e9c7090e8a46b219cc01700360ce4007801f26a10ce648281811312410c1ee84db267e269c19c89dd135d0e7e1fe83d48673417c251858d0b2a22147fd858b0a9206449af86ff0e561dd41ca899f01b2128c007801f0036005c071807c81f70544a32407f91ee01fc4c484a30b1a003c00f911702f6060400b80a301f61a64269800f003e006c00b898500fa264403a815b1ab503ee007801f02f6005c05184a30b1a006c07d898500fa264403a815b1aae1e9c119407f99fe0014299898909461634482807f06721644443861f110a3fec0c082330f260edc88b83dd09b64cfc0fb813d135e35444d386770a660f4c007801f0036005c395919311be1c0c380807d11c626441cf8443287e1b54a2a433980fe241429989890946003c00f801b002e445c2c888890fd20ce44b2807c867315141ec83db208a060c0d1806900e610ec31d894a80ff24140c0858d1312003c00f801b002e041c88b822d02f622c42a28cff00fe241c49e815b11fa33b419c407f8a66128c2c888851eb20f64007801f0036005c06f84fd030e45148fd8dbf1b7619bc1ca81d700fe247c27186771b82248c38891e0916314cc2518591110a3d64007801f02f616341168017014624e40c391fb1162075c48b49399272241c49e8075128d33fe2619238928f056c6ab493f9eea4d0a482c13d12f9060609e818112f923f64a389890b7616d434b893f1285201630a90d89003126c67f4181801e007c00d801700fa23f4482898922a626bc4d3818107b200144d388050cee4b844c188011321454e47e89051312454c4d7872b000a12842ca9223910e48867f4946aa2a726bc30787a7130523f647e8f82a22f0f64007801f0a7615dc818929f122b15dc850490593121e1c3c789050e1253343379507000a34b44d349058942001247ed59707ba136c99f8989042e241448a8709207619bc47e89a69387541c69648fd91fa222c45794cb0009245648283dd09b64cfc10e952a920b1e3c1ec821707ba136c99f8989222e4f6432d891511fa221c7e28fe9134e52ac3a98905138642fa47ecff311f9245649089151246165489cc72b28e9445e10b800f003e006c00b80c711ee01f47f988871f8a07d40a8815b02b2258c6708990938705644e18974a0b3079493e44fd830e037c25184fd28991a0e0eb84a301be13f4a258682a0ab1bfc3b94fd982a21b344f64e0f8ff240a26f2c59d1c1d271e2bc83d9001e007c4e384f487570eac96349d9842e06444ec4de1842e06448454ddfa442441a4f6d0290ff6235480749e58e6e277e1cc86771139271e4e3903093b30ecc93349cf842e499a4e3c6f902f1240698982d091ff087c45b44d189a2087c7ad48eb80ea2612472d5070d5120163ce89a6827b24044c4813d0946003c00f801b002e1fcc03e413d91fe23944c48fd9027a241447589e51246077440291391e02221c4ba8fc503de270e1ec815102b64a644ef4805893612844ec880513d925960ad8990922b126c2508917100a247a09ec793027910c66f28ddf05e20bd46f0413d9fb204f44e988ff027a23ec47289c91312245421889c30a8a3fcc4438fc51fd225943c389ce92cb0f64814900f02a2056c36684f9138d10c61ec849b086244e4780853b110e25947e286f5222d3f6609e8fd9130510c621889c69fb341543b885bb0b6a1e9c34b88e906a216ec00d8fd91f0603cc8a94fd9801e007c00d80171fb1415682c9054a22f501c27c505991ca26641ce81df20b1415647f88f6a0a309ac1644d019de234027ecc3a926a123fe09e898311fe37663d3800493c31e9c24649d585f2390a47fc90111fe2214a64898891ff239447f8998920323944cc48ff931204f44c184a111fe3fec1008677073a544c06c800f003e006c00b926526a123fe09e89830f2626ba476c3a9258d239609e87a913051f36366900e86731c240cc413d827a0ce43cd89a6827b0ce409e8351003e006c0f587910e9a16141a884db0ae64c9a19cc339133104f619c813d11ca1f3447689990f4a0142476c8ff0f4a2402472c39913c226ba3e6c339027a26243e688ff0a8223b44728903843e4152476c8ed03ba0efc9f1883f1082031c6a88fe9120a15cc3c394ad1206196c93047cd86721f344cc4969842e445a3e6c9dd0f3615242c5819126be1bfc4d789a7230e455a19cc9d5001e007c00d801706724d423c4c39904010ce64c489d51bb21f341ec920b135e4b740c18fe71eb2221479389690b2a4b843c483388f9b1cc43e68f83072e077c80489ae9f07003c00f801b002e4d423e6d2dd0306003c00f801b002e4d441cb87cc91fb4b6c47e85949bb304f447b49d5827a27544f0c9dd11ed23f647e8499094248e448049d5827a) (ReplayFast.packedGroup 6 0x1ce48e08ef50f02083a77ac18303222aa41968ef4a3831ce43c88c66a35f1ce4592518b9d620d4c750517d89be55ea8b0c0990539455698c9156a2a70eb48e6514d8e6e0e64413c3bd1fe2209c42351458e460a52103c207024e08c288ec3431d59440e32390f78bc21d7c3365091840e08ba83cc28f1fa9414e26c84df28613f9e2f487269fcb00fca914f038ed63c0a287c50d0a1d3efe2fe85df050e47e412a4f839daa369c1568ea09e9f4fb47634f398b3208c279bc52f0e9d3c0e2f0945089af3c0c26b8de305f6383279ac371261d3b060a3817a9d3f51d42c84da59b4a39ac1548e9e9d2f07949004e938736462a747c3b11e6d3a0610e92b28f9300ac3e445b58a5616d26cfc4c51b3d398604393568d7f088c35f40258a5e00922e8c5d12aa10f9e2eb83e69c7f37048e0425f8c8e097a6f2c52f287d370618194fc9b7f4cc403748c38aee230a346c57b0d1922fe3d388be9b7714d48be4d73894a46ba6b7c57725bd35ae00393989ac715dc88e4d618b0e51ba6adc3a91e71355e29990ce9a3f02749514d1981064242676c39b1a310f9e01a83e693ab40a40a895a283db07b44404989a7aa0efc28094908beb077ca1443ed83224b540734333806e478a183c0370172347a173c7c5154d09761838363029a3d7a104c57728b1008e1e582e704ba08244c483a9250227541f682a7004616a42d885b90c9a0ba46768049007633fc1998cff04da1f1431e840d0bea355c6b08d5b1be209d46ac4d619d9609d46bb4d5b8d82358413a8ec71ab63b026b0cd751ade356e2e7954e9aaf3abc13a8d688beb3a4c6f38e8d1d3617542fa4cff99fe3cd47478cff99fe35ac13c8ec499ff09dc13a8d7299db0c8c38b842999da10a473582771ce133b67308e8f04fa3a5a214c2731f7d082610483a907db090494089d519ce005c07f86508413082412e826d0186002415385a90b62193423c847707da3d7401e8d650d7618f2104c25d04da030c2c580b91f523eaca8a85a90b62194c1d4914d01ae010c01b804108e231ac2b382091aca1aec2144209875208241684c6b8b1615bc28d820e931315ec1c842e785d60b9c82e839085cf0bac173825d04da26241e58431078a1d8c4ea82a7146f16a463549d58482002400d80bf0ca10b9e4ea82a7075216e494082e693ab0064170498984a609442d48009054d09764c482c104ba26d63ce839084bb0bac12e45f58d82553a199c04129a9097671f83cb076e388c71985f5066609724c7ce3f1c7a1a6c71d498b8a8e02540e549898752162c108855b0ace15b496082d0930b11dc26983ed87da11e249ec2f313a9248e07982d0885318f438984288fc341e4292903a8b4b0e543c38c610f2231743c98c3d0f1e001438487e1185e16948f047e1963e01460ee8051170e059e1cb942880a3248c0b38a3303ba01446318737073207f49eb40518e121e1c6308051130a314c3dbc6952b0d059e551898918c607744c5898f136a2e1c1cb87fd077a24f444288871eb23f147f394ef205207c40c1818b031a02ac0a8802d0f6e1f840b3832b178a273e04c91b8927b165449e8904936b26244ec8c62931326344c88737073243c45c394f712d22fac5e2832b21ee28da028ca3301e626344c88989136a2a8c0c88487042e083480283b3163e0784631908900a126d64c4892318792626079898d13220ea410e860101ce023c06a81308efb0ecc34a81052b0e1df4906498589461fca4a3c47908ee134c2168f4e92473fcca808c63128e00144918965a9d63fca4a3cff32a021e3c631493d895a128451994a518a524e634a819107660414ac382150a424552491c78718c1241e8688b86920b1e3c00248bb8f0e318a36fc21f09924d2a2d2c66f0d2a314c21bc4a11385014661e898b131e1524395860f170e24e40288923120e10dc44288871ff63fa43a987510b9e1b3449e890520f61ddc1de86ff0e061c0431f83290e4e169431b88bb178a0cac36f4905987a24e40288907086e221c7f48fc5110a219c3078b87124606442a48395073230bc8c1891701b204140e78c5302a207bc2a6890525da312249ec72b086e221c7f487510d9a248c2988c490c6a245c82949398c1e2e1c3958939107e21044238ffb1fd240bc3a985930b2a13fc34e8772927306442a4891703a2073c10b81511466493444383bf1f8a0e541cc81ef185e15348c188df020a314a483cc3d0c1e2e1c4838917124720fc4238ffb205e43542c983950a6231242438f3f146654646294907987a183c5c381910a92074410b8a33124624144838c49108e40bc440492391a640bc440951918923cfc62949078a9230f43078b870322073c0a881d1042e28cc4828c49110212a444388911f8a1f640f781d5120d245e19483c2920f064461e898d132215240e881cf042e011c519923b120a3124a1383f5242616a42d59499178924162c684c30c6a22fc47ec5212b1910de2a485930b2a14c424c8c49087210dc31a83ff00a2128462948eb8696152410c91b291c714ac7f248b182fe00840c988a689eb0ca4881431ba0620c6c27a46ad86120c2c27d45b582b64582243c191139d0f4e2bc8e808493128c07140a3868e1ab2037c06f1f060924051898284931ea447140a391c62624007801f0036005c3d2937507a626bc3cd89a7073619dc395877711b6)) (q (ReplayFast.packedGroup 6 0x7f481450f3843206448f290f28beb2d9c2fa8af1178e2ef48778793179917d65e38bbd177e0e5c2fa52998aee47b293ec2230132549414a85df053549d62b5855b01aa12d407a8473007a04ca86ec0cf21b943fe22490fea4e70d0c04e914ea27f4f5c1df80e303aa44fa320c72f0c821d4a89fc0d9227d499e1a691b9039206441184ea78e8a0e026d7ce731d4e0aa46d75261877e20fc4238ffb205e4352922d0f51e4d490e0be8ec1063d48e60a29537070e05fa732cd97055a0abc73251c1a38248069008ebb05da39d2900c2fb05e239a28fccda305e236c28e0cecb1cd60bd475750e78682439a8cbc1df072e50428bfc21b0322558a0d3c53521f61fa40d3841c9d2f0ec474b4cc586164e2252aca55198a037c5d651418dc61b2a811c57b08ed0b7e16f86ca9b27009c6c98e2f0552387a7c6c57721393dd629d85269e2715dc8944f0b8bca3e0277ed53103e93bd6952817c9ca714dc9524e0d847e09041654bfb8f2619f25fbc007232d2c167e2908e8f7712d42474795895a165488288868cfb1e3c3c88bfb1c1a152439c8b050f762fdc0ee867d0e861ca461f88e3187a00142b49105110e16542c784990f2a30e2706c67d17ca19f454e867d0f2230fc58292bb17ed37ae88292749af7058c0ac8abe983700248bf4bfb8cfa2f925fbc67d0f261d146144b058cfa1e4c58c49d582ba2ce23ddc7930f7525ae7a488808f7719f439c8c428f2b56248b984f28e3f00142568a388cfb1ce438f8bf10f2a19f42b6878121e6086c10b871f0e8a1d04171877d0f761e3c2a48a2317da2c0c3948b05110e3fa43a9865b11221f644248fc5032215b410a80d921e6086c10b9029248e0544063935912d612b44ea496b80de15b42b4855912d626148e64b05aa32493460d486d83ba3f149eb47bb8ada1e543be867d03221e0410a80d921e6086c10b871f0e8a2c145fd8a2517ee54642518885110e22444338fc510921f642b685690aca15642a4886d07ee568c24181511ee91e563a2871f027e1e0438f879516de1d145f185f517d91e563a28739076e0e343bf8f0b0e521e5472980050d3a4d9c3a9467d8f221d1438f83b70ada2f8c5f68b03151e3fcc0ee8885110e3d647e29023215e2dbc5f583b310ca1454882413f9f1a4f0c5b8402d827e00b43dd95468c33171c31f867d0c311c7e39c8745076e0e3438f91c09a9b42240e54a2182ba29b238fca211dea1c7c39487911bd635ec38f87291dea28843c88deb02c635326f5cb211fbe2c7a6bdc05118b935362d2921124fe234c7078b2094431c2439c8745076e0e3477a874105c60e5438f8a210e8615b42ac853b1af640dc818879107b237ac70691f91a9a064410781b90e4e34048088f6e9a9b0e5429d91f90ab240c41ec9037228217ac6a681b91a0138362ac9037076e15b49528a77028621926f5c5590a761e4481b83b70ada066c952814310ca2b8495d8b889af71ce43a283b7071a3bd43a082e30e3e28847898d7b048223cc486943b02b2380c1a98dea9af71e4437885590e721d141db838d1dea1d041718a210e3e0e547899201207e1c242b69141202a21947068523032a13c40bc871b0e2e011401c8607250e099491c8eff1dfa39f46bd827f082e2f02706c6f10ab2480481f853b0e121d143a082e30e720edc1c687430ada405443285230e361c5c30382651c1a48e61959213865a2a1a900c01f001e0f640bc90a09e2714ec1ca879123f23c4c4ee8932a3f315b4486892f132a1df424381dd130e239c88288872a313c4e37887910d9a14ec38483950ada15942c4903f2282064410782171b6e494c10a85ff08021014204878f000a134c789865b0eaa234c3fc80f923f205440b68173205201f28fcd3590412472a8a0c53b0e8215a45708b89202a0774882878f110e00142ca858f093212845c191df170938368509037274e179c9c98f6e919706e48a0483391960f0a38fca21072a3bd439c8745076e0e345bf91f915360cb4419853b162e2a6c0ac817d185e381c36c871f1c1920ce3a28739076e0e3477a839514422dfc8fc8a9b0e5220cc7f08c2e90671d1439c83b7071a3bd458b91f9153620cc366879123ba30c2419c7910ab21ce43a283b7071a3bd48fc92a5206e050c41951f98e8a25e44be874105c61d0c2b687290ab20644107821b042e30c45158fdf185e14f43848db723f240dc0b981b90e4e34048089526a3f325e44be86cd0de21d442e288d3080240bc4408c2a94433bd43a087430e8a1ca41cb897d162e25e48fc832906560cb45108a9b20221c242a487910e4e30c43668fdf0ea230bc46992390de240bc61585c50b2a027c20084992b1947e63a28397162e075c77a92011536484c61588ad185e14f491c91f8a20b1ca42ac8fc51fd244140f752398e5215642988593110e3f147f49113220b44143a852138a8e075c1cb87450e5215641e188411f8a3fa486981ef0ea2441461752018e8a0e5c58b82d90a6647e63c88c309deb1ce43a291f9278e3bd28fcc7450e720edc1c691c18f023b3277ac7391dea2e328d7d25308153bd61d991c1235e1ce42b691f924021e4463383b70b1a3bd443252018e7215b40c8821b042e085406c8c671472064449c8c5909461e3c2a48005249a221c4488fc510921f644ea51f98e8a1ce461a51c18e8a1ce461a856d235e) (q (ReplayFast.packedGroup 6 0xca41988069178e0934a4c545589c205f40ad8dcca8a3441c5bf544d866201cc1e1958f0225512e1d881809bef37342ce8df6a87f13140f288650b4a1454291959122b10146617805118b950c69eb8c3c805b20c401641578956055a854d0a9078550ae366914aa84f0e9497554238326074297dc17125f54fb62b4856b06f54f5e3d493eca78b51ac9e28d2ca18707d4861811aa12f51ac84b93d6a7f3425ca3553ed98ba074c58f529f873218fa708c39927c5335e94091cb0425241e06793e283a7074c483805099ab15642b4847282cf07740b349918fe23f147ac88871c21241e3c98906931b129c74f490783a6241c3d3879d27f228cc66b93ed170e3f440a8898d19aa12b4a989028931b3f440a8898d13224a7aa07cf490b1d4fe6a8f93f8a66b026c99a4907920e01440e94aa380ea4062483c1d30f262a8c7f988871f8a077448393f9281e3f2c519540f843a03cc89281f1018e180409b80e7096a01ba9fccb8727db43c46314907872a0ea448353dba7b60c829f5c885110e20bc7e2802d9fd200b266bc7370e62335a028c0511879074e0e98b1e90e313144384825904a49320e9c1d3185d4e1e26590eca08719642e245a581a611340f480e9270d0ee61958ebc83a7074c1dc85a52085467e331919ea08716345c390431c4e0eb44cf810501b2389c519824918a504560678114a7d315349eb53b78c5e4762957c4c3013e0a2a7f3c5df1fcd16961dc8c3d255e4edc2d28b22a76f318c3078c60a55f1e1c888513d8d964042888d4df16450ee61dc81d2a003125c037448d89864eda1dcc79318c6417c5c387a70f3a0edc0eb848d18c21cac1dc8a33095a2f162ca877d910e3f140ce43b9844651ac469902f0ff216542c781f109323124063809b0275074e1dc81d3154640043be8c2e91771c243c2477d8b1a31847f988871122222c7f48849115e22ec0f283ad10ca14945e280050f5a1df481d8c5321cb19bca654bc58a4a30f44b68bc5222231846318fbd0d9a420245dcb1f1fe6222c4578c3d170e124c63188bb0e8a1c243c78785000a19bc34a94cb18a543760799235217b034c87250818a4a14541a186370e4d22ee1ca83af117540065518c6120021e4c63150018a66164c4438fe91bb2355e395946a9867125c5f5c52323052ebe9eb854f28d522ee8688bae83a72c7c55183b91fe6221c7e28fe918c22fac0e9906d0a9e1efe3d38611a8d6001223dc65f22790ee63ce83b9163e2a8c61788bb187a3fcc44888490b1a124c5c381e50e7e263461e89910af61bbc8e4866b0cca41341e183bf0d960ca419883951e5a2f14314847b10c90ee658f879d1546074e7f988890fd2221c7e2858d187a2fac1968159249240046ab81ef03060e545c381d510c9069e2bd873f0ede0c8419382db05ba092c8c48f2d0106098cac085f705a1061644887d921b9055e1e188450faa210c3f48075186642040d0811b034e18440c2818902ae0ee2016c1dd03a6403c8149247217a00b231fc72b0a663fb42c9907b110a221c44887010e063fec7f488490eee52ac1de85cf0c7e1efa27ac3bd09ea40a244fc89d113e0f0a619c07518660f0a8d0d2af23414e6e1ce8200900b14d403c8804a73305cc45853918a86086c0c881ca9dff15cc84e47b18482090c3d848cf8b160b9417094a90d92233a73ec0f522d1215e77f88571cf933fe2148cff00764e42909c32d274d35ee121823d1d0d27566bd89d514c93b2e09c8037026d3abe9ab929102713aae9098bbe9ccb11240784df19be23b2c17b8eae9b2f2524195895e86ff39947558d97055239fa0e3c55b06fd06d60e381b4a6430bfc75d4dada6420b226d4c223068e470a6cdcd531b3636a47c78dac8a272a3419d92088a2314442898606a6af0f749ab448f87b60f74247806ea7270a3c4ad538985b63e1a8d2c3db07ba01bc25f91a4a7074e545c4535787b64d5c03753758d1201bc4a953679d7a37cc1778eb08a0b13642825357897e1242705c00d003a05fa0dfc1bf2a46382a9a8c013000e05fa9a5c045055d4cf60138e4ea663472c3285309a61239aa300c60101e64fa282bc53d20ad4cbe128910d25f54bf67b892fc9c7b009c71e4e2f804e38ba6c6ce132856363277cc03706663be282bc57921c2214c9174e638af213ea6e0cdef1bfe0bc46f84d899b120ab46fd4dafa0ae370412c4d9d90a640c26cac39d29e10abe6d78d95055e398a6cacd9505563672993c14d1f394c66301925308514b9697293191be20bcc757531985f20bb46f752e59cd64b946ee530f8032002c06b4e0580123812672c2f919c944de17f8df0a0af16a42d59137054d3e062ef8f809cb317a49034e4d850e3f52722c03b04a138961558dfa9c33379455247d386920a720a4c013029247ca387c3cd1c790d6e348870f299909be13787d31c4909be1ad8e4d04de38721adc27304ee385a12bc35b04ae415c7d18f5e84af095c1adce4b1c8a0bb417882ef1cb238641ad8dd2a60f22a4353526d86ee49b41be4f5f9c96386417c8dd2998b234c3fc81f484af095caaa8f5f0016331212bc045273616ac12b5305895a493a980c5f517954bee111808d03914b7e0c9947ea5931cfc1c391888d970b7436552c18aee14ec8184e719d8a09ec73852b582524032959c5410b3d4a8e7e8815124894a7e879839523cb) (ReplayFast.packedGroup 6 0x1cc43de8e9f02a2031c6ea84410cb61e142ac894686070ecc3c3834513ba06442a48709076e07943a2903b03024d741ad957d0d160b048a990132b160e040b8872706060394199825f055d15fe00284eb0afe25344c287871339261651a8709299a1a543378b8903ae2fb44c28c54929b1e1c4a6899d98ce30c45f681630db227b24a6c709076e19f41d987850f0e060416083932b150b1e16381910a920d34a5485271eda18ec9d1457f876e13ac182857f046225345c48c3103ae0e5ca2f93d502a2060cab1494d8f0e0d142a48b89147e319a45ac06901c915fe3c3894d13ba06441a285490e1224e41d98a35186226546338c550e6215fc25288b51baa1e142b68db7042a018406c899d0d9a1d444f688d311aa05443eb88492b45267638487851b6e15942c4899c9bab1c2433786910d161aa4809914a916b1cc40ee819109aa22a445588b3116a1f6c7e28fe90fae2124220924720521d4c06381510cb6568c4a3855b24752676393899d235d25361d8874503ca55f49ae83b703021c2481d89dd03221e1c1a2854906b61a2c8e682c1202605c4ac583810e4e0394181803720660aba275c4eb000909be10b8969032215241a290b12ac646cc2d785b7047e08f40a8933504de40a44a64cd7a1a62fb2275c787060a1c241db84eb0a56164c443889111163fa442488af077e0f0c1ca832919ae0e5c753867d0f0a19bc2a48dd5152d3a9e2958593110e224442483c306520efc1ca888b115e3fa42a48ea70f0e1c2461a8c870f0a407e394946a990f25f44bc87090cde1a54348868b190e30b2753c3c306521e1c2a48709299a0d6c33786950d1601bc6ea89a5292631626eac6610eaa50ac3524cd799ae1e1c4ec880499af1e1c4ec8b8d0a56164c4488849111622bc66b88871fd22764a368b7e99af0f0c19489d90a921c24a66835b0cde1a54345806f125e2e14643d01322792b46907872689d70c14568878718ce13ac640cc31072e31fa275c1d719022fb40b186d921a622b48a887f518962104439809b2ace13ac2628bc707be3d2a640c549068a28fe38494cd0d2a01bc345866f06b6075c4ca8c5520264c7c39390150c1218bc625852d07f2127435488a9115622cc4338fc51fd2218451f4c7f877e53a44204ad193b22e22558c5f517b92a5e633923717e128fe24095a503dd20165c4847f96de2e3420dc16324fd0c163c88805060a106c23f499d8e121514a2d8726930b434cab987f088ff11fc552883794ee059c54d447f8e121d14a668695154a27cc53b91ad1541106e1828805106e0014552852b0b26222c457888921f6221c7f48fc5110a2a6c0ee9029248e031c38487b700de1e1c1d9852b0afa0edc26a88f3154227cc55484a129ea1cc480783290fb61d4c36684e30882196c4c285150e4e1824354866f08fe516c20d8a9e930b01bc119886519ae156c4c24837954a14ac1db87870b26222c45787090f6e0ecc119903b251219bc06c8837159e09244fc48379542532c5544305900a0c140028837133a3fcc90f88871f8a51424cecc31133a2e2241bc709299a1a543378787106e3fcc90f88871f8a3fa45c68baf141520de0ad8b8903ae315451a83e3aae6407a182c3b704661c243db8305220e3f144438ff303ba3fbc3668841000a315451a84a507860ca41988bc71f72134c71c4305876e08cc1d992810e121edc3c381f70ee20c143a283e2860b0edc11983b325021c243db878703ee056c3b8830507c72a5c2068c35000a30c41f184ad094228fa1f1c15b186216d48ad8efd0daa00bc1f1884d145620dc1d18824952f134c5588c7f152e3232558c15b076e08cc2708dd502f600e49bf8d70952f31fc6408c7f093a321a182c70907661e143c383b703ca4a24160958b1d4e0e4c1828dcc900b1e44a2a8805287e001454b870907661e1c3db8aa90a56164c44588af110e3fa4384946d28d62ac439491a929952a5e384903b0cde0ec43a281e52afa1e1c2958593111622bc4488849076e1edc1ad88650d1601bc28a945902c643945688a97292712848099492a1cb14ac2c9888b115e4392a2cc78728b22aa2a49c3c3298e1aa2a2cc52b0b265164443543fa8aa201455252218e121bcc37390150f0a0b44132903e900b20149108ff3110e3f14883800529221e1c61a5221800a48843c38c66a44330c488387fb11aa51b2402d221100a001289ec7270942483a402cff311121e1c3849491134e43ec2da86cd07621d140f2957d20760edc3db88650d1650fc62c85150306313c250923f100a0ca41968bcb0e4e44f45f854919fe6221c0ad94599fd23f14a2c5221800a1e1c9108c669f9b03d47e6547f8a5e1d4c3a788d311a21b343f688af034a531c35252218e121d141d8903b0cde0794abe815b076e1edc037943f18aa312c24e83f928fe07bc85f854d09024884434547f893a0d66a5387f685a70b4c1568358a8eb524c3a8547384965262a37c49d100951563c39454a8cb058c54754558f2251540028aa50a56164c443888b1fd222bc55490e528da2a6a872d4a515421c2487294cca8bf0e5c0eb93dea8bb21041df54558f225154002815b17123fcc4438fc51fd22e34a2cd0bf28d5515690f8791076e08bca2a899d030e075c0ad852f0e1230c44ca899929e220640f783950d9a1fd48f0868b263e1fa480a907f0346)))) (q (q (ReplayFast.packedGroup 6 0x1ae0028db70be601ac1d188d70e561f0c53b88f5101602ce33080cf147e51ac3829097087e1f4445588d102c6207415a945704fa02ca405c4ab094a2a7c91e8aa08f871cac0ad843e8f7312ac2528be7247a2fa22ead04d22961aaa21fc0cf198a51aa207c10528f50e8e4f9815b2a86282c1d6815b2a86282c39585410cc251ac4648ffb03b61dcc37f90b083b719bc33b8a3109624a6a035c5f300c228ec03583bf147e21020eccfef17923792035c06b00c22aac2078b8e80d707dc1a88061155626b44d483a302b614bc41c883b101601ac21f8189866201cc78b406b8f861fec0f781f503b6076406687b9031201ac0d1443f8a5e4d0443b88d5004a37942ea8661019e2ebc3fb881d087e0ad20c5c163031502ce06786ab03f602cc08d50e587322f8a835c105253922d69ae819103ca4a748a980d902e222d408c4e9f8cee31526eac3031469286620d8bf292072ef450c8bc707322092305c60b171d1c0e0c88549201a382ca9f90ea8be717cc9778db68d8330d4322cb8d21e2319a2f9ce9f1baa15042f9906b0c8a2adc1cc890310be2a0a322c5f31baa3a7c83590e503ba441c1cc87371e4a3fbc3f887f51f8a0f5c4178ffb10e621041ab83550476131e32286c10a5e1dd41de8703098d43962f98dd51d3e30d4835d06b15363864002506ba0d6433e883839927b941ae0ad95430a8241aa858c15b0e56464c284947ea0d7240c5bf4e9f80c231bc6ea800500c22aac2a08061081e240c5c74dd58be6375474f901598ce3c9c4438fc51552441c61a4e9f800a1cac74f8aa51d4f488c7934e9fa92230c470cc39918fd3756030800518de2aaca488c6890f308fc11e829490331b64a79922689d3445427445f39b6e4bbc2f9474f8736075c09293d502a2060c80645f380c236dc2f98c6f1552056c8529543171917ce6db8061214a17cc0b186d92682454427f852d1082236c3a7872b1fae1dcc0028b830cee559c5c2916316cd1d3e9a0852f25de2aaa2f9cdb70be64bbc46b90a516de001439590a514ee1d3c5b383310e091d3e8528a770a5e056c395866128d61d3c46988d10d9a1fe443a88af03ea009406383df24e615cc2648473170611245c28677093a34b2382d0a928d517ce6db92ef214a01845c7800500c22aac207c1d70b06018426a815b0a5e20640c381ef0d9a1b3c36a89ad13521fc43fa87f70ff61fa443988af11aa433c0d180250c820ca4198806907be2f348a78c51081e104c20b88790d5217cc3824db780c2153a643c18317152a5e5f98bed100f183c54b47b58c1e2aa2305c60b243e2aaa305d3b329e22b6a2a7c3b70f5906360c687b511a6153c30547b59fde06345548aab11a63ef233ac1e5075a2192309c54f0a9a2aaca4f8aa48c171d4463385b51551063681788751e4e38620c5c6d922a101c63f8858309aa1fec46a86410fee1f547ac80df2ae647ec252944f023246c433a818d0316045c057807128e9058630a860b20d60cda059c54f03b21d4c46988d10ff220740fa82b3056a058405988070b991836374931e815b05c4873404f8cc213543f887f71f8a1fec40e88af1082235435283c30eaa1904309827d0c1a1b3c15882b50f6a02b40274a3f9f8a3fa45d74a258ae6287e2589128942f0ecc50b928100de4cc250bc3b30f6e04142928212929b253481d499d850e26161d982d0929b0ec42929182928f0ec40f283808f9b0cac5b3467d88aa11942b7457f8026063c8f9407b8bde01ea275c4e102fa0edc1178a7702b637441968b6e80c31e3c03043058486003400e823d02f60c8a030c79100c10b1e34a806f20290186002857f09d60c141db806104620b1c3de83b70cfa1c243e68785072a20923e6c4ad0a56164c44588af0a921c2433786950d5218243e68fdb0d9a1c9c19494f48f9b058c5f4848916dd1ef6505923714450b1e2958593111622bc163852b0b26224442487bd104a0e542a4852b0b2622147ac88871f8a222c45783450e121f340eb911302ce054464395630f0a060c2b491fb26e630b23e6c825072a15242958593110e3f147f4888b115e0d143c384ad0e1213844998b8d16fe1f3480787312052491c3c286cd0ea6054406385590ad21c9c32d94ed03911ef61df934f14150b1e1a285490e125334337869500de0b1c2568dd50d4e090401342c78e12533434a806f11ce28c42508dd480c315fc275830500c20b1a181ca23083628e2163c3b70cfa06442958593111622bc44887d91092221c30f8fc50a921c243c383b30f0a19bc1638303095a53d435386a90652196c30487270d9a3f6c272815107be568c0e780d900d208548cd855b0ad6031c23c43038a56164c4438fc506060c360ee90d314450c0e512841b14890b1e38483b70cfa0ecc3c2866f0f0e06442958593111622bc44887d9109215242c481e5030203641608381058e0c0c25694f52b461aa4194830d22950c0e181956714450c0e50f9341142d0186182857f09d61e1c1a289dd032214ac2c9888b115e22443ec88871fd23f142a4870907660c0c3de84ad0f9a1e142b68db7042a018406c80f9023201a4072815102d605c4814897900411f366438dd52052090c11e89a502a21f3419147bd8a56164c44588af06060ecc49c8787068a27740c888871f8a15f42a4870909aa28ac4738a311472077481492470942) (q (ReplayFast.packedGroup 6 0x10ce0678efc8747182c1aacaa502b6550c5c4430d80061bbc0d38109076e08cc03082b1047609bc107cf271122212444487e9110e3f142958109076e08cc275887b29ea056c88390af12da0e5419481d512060e8c107426f8e9a01841aa84ea8477018415984ea834f000c3cd823b000601840d3826f0d1a3c9c4438fc508660c34515443380c21a343388f27110e3f1421984f5986e07748698bf2886710cc27a467189c20644243821701e60e5410681e10ce20ca4801468d946a1a346188c6909ea4c6c5f687f102c640a2346c4e10322121c10b80f3072a08340ea81e10ce20ca41de867390823f1466b4671842e06442a48703039a003c0bf426f8476069c03086711e4e2244424867304de0efc309c399145510ce295861284df14ac79388871f8a09bc7938891109224641df426f907a15240c8826f090e03cc1ed83dd00de4d7c1ca8491092e1bfc24c866f086519ce338852b0ce64c2c43d46738ce228ec79388871f8a2e3c0c8826f042e558ca0389c08ce30edc33893a918d2217c6184671971228d40c88487042e03cc1ca9563041a05440ea93de856b064c04081d0834f0184001823b056a069c33887bd146919c6030830f09ea0e6cacf85f380d62fb227acb890a563c9c4438fc50c3e2dbc0b190d3217e07d4273854d018e0f7c46f844717090c3e5c78bf3246e31a20d3c06104760ad40d38a3b146a3c9c44888490b02282a0d3c0030476018415a86ef00c2069c18784f50a5617cc309c39b10f517ce2ea83870e7e24cc497868d28f9175639f870705ba450227acb8929865572187c4f51e4e22444458849115e0c3c2c0c39b077d0c3e5c284a10cee0c3c35344f597123a7caae41a798d213d479388911092221c7e286ef068a0e1c0d38b8f03ae444c0f88151018e0c9c7ae8446834f03dc3778345070e026443c8b8f135e444c1df8151072a069a27acf27111622bc295806f0dde0d141c3854910f60e54a058c5b094215ec8e4865b0cd619942ea42b59c4e4a7406c8105056a28ea263d29d020a01bc07f873f075a0794abe8191070e0d149ae86ef259205c4193803b01c908ee001879b0476000c03084c709d72a94793889110922a6ca5d8aaa898f131c51a8ddf1455131e030815b0e9a0acc1aa8f27110e3f1430f9107217e07bc0fa80250a9a031c1ef88df185a111e2bd903486ab01841598c31132e264c0ee91071e4a0e6439b8fef0fe21fd47e2882f1ff621cc4208357098e0d52159cc691bbe30da11dc00300c208ea150c9f31416487c51a423b8f360a8411d82b3076e08cc1d6928901b2041415aca350c8628c211dc23b056a29dc1cd912315490ad60ad9543076e08bc5c48f27112221241e1832909d60ac61c38e3484770edc0f283ad0cea148c11d8aa51e4e221c4488fc5103621241e18329056a0544a32873f070e1bbc1be829f064e0914158830f8cb650ba15ac1ef1f9a184a11dc3b70cea065429281830a2a03cc1d681e509c2056c29788a521be0cc411d817d17da3c9c4438df31f8a187c3b3876903de42fc012854d07be237c87f8be884771cfcabe84e1070e1bbc365823b178e252c79388871f8a07bc85f854d11be2f0c2bd868d1ac108ee1c3823b1be6003c0bd42b393e6056caa18a0a84771cfcabe83870dde1b2c1a1823a8543182c1db81e5075a19d428a81830a4a0a84555423b86fa08ec39342a18e7e55f429788a518d226bc5f9923f070e1bbc365832906620df43938bcd04770a9480840c991b623847e2884909e9000e00285f3000603240308a39186a07746378399120d03260018db70be60a8415a80c911ae1504159872b16fe25f44bc8191043615cc9e792b3185a126433b91f7107e227a064c72b0b0213540ee83991eee4f4c9f183bf0ce219cc33b86cf0daa032441f882f0fb608ec1eb844685671cac2708a9b02b606240ec8fe1177a2f8c1a182b3061e3f4c6e6937f25a246046ae42b38a82236c15985210dfe464c3378677016630b2159c7e710b61b347cf872718564dfc15943a3830614940d18f9f26fd0c3e0ad8fc50c3e3fa40fa80252956031c1ef865b0b3a11d215ac2a1000617cc70c8a2a85430a840018061186e07743989096856712ac3049068854317cc0308a3a80d70e6c0b18124800701842f98db700d6000c6378a3920822e340eb839b120d08d625286771aa24c1a0c5d0c9063902ce2589148809f062c1959420800700140358db70be6000c027904111ae1cac11a8b67126219840678a3f28d61c1405987d111a212ac252881d17062e1415a8f4104f6567211ac931016601c625584a517063fac5c2404fa082235c505400380d636dc2f980611476000c8208b8f03ae2fcc187818b115a14043ff884118a247ecab38c5b1fd62f32001c5f31b6e01ac0308a3b20820d440018b8f179a26a44d681d70b0619840678a3f033a013c42087d10fee01c433783c3103a316c15a827b2b3a55a2001c061171e160c0eb819d04da0bac0cd835109aa1fc43fb8fc50ff6207442088d50786190419b88291056205c4048661019e1d5415982b50daa0a84001823480d701ac55485f300d6018463783a314711f0e82687268747056caa18b8d075a14bc0ad8495019e1fd43fb8fc50fd221cc3ea8841004a37941e183df0d9a0ca41988bcb0746044c0d180d920cd0e8e034914f2701) (ReplayFast.packedGroup 6 0xc3c1cd88d72b3e1e64633430f97123c9c4438fe91f8a0edc1ea82310f320d142a48933125e2e345058fbd29561b3432d830f0e4e475c0a8849487ab2e2479388871fd222147fd8799068a15241aac4cb126624bc5c6872b1f7a52ac366865b061e1c9c35e86ff234d0c3e31686230d621c4c7a986cb20850ace00187a500c2000c027820f061e0acc48c8b2318d10c3e0278061171d0ace3cc8b8f05661e946378c6908362a5a159c7a5171e31a429581d70b26221c7e281f1018e444c0a889ab135e4d740ce8a3b0b4a422491a80e5054303640c19166841f000c3cc80610006013c150820f05663c9c4438fc5060629dc186c15b09290c0e307849315510a8615980610006013c1818f27110e3fa430f8fc50b1a0a84186830f0f6a29da187c49324c22e32186c39b171a29dca55815b004a196c0d3c1f507be069a181c58d0c150ace0308003009e083c001804f0f4a0d52107c7a50c15013e0018799009d07b65e3832b17d904f61cc8c30819b4dd41ee922900dd013e00187a500c2013c066813d03da3c9c4438fc5186a07748698bf083db14ac2c988871fd23f14442882f08362fcc39594ab061e2f8a09ecc6718d230c41cc881917d90336066804f027a000c0f682b31e4e221c4368f27110e22444248fc503223fdc1078c2c83db0acc79388871f8a0c0c0f68a3886073c9c4438fc503da3c9c4438fe9295622143958fc5105e184c51581dd06190ace27582b2831b20c40c642b3946a0d140c88549042e03cc802958523664d5c4ca9088819b013c066852b0b26221c7e2813d00c207b451d8fcb186d07b60c8821701e6083485a9562819b0184634404f856604f4001806107fa07b4027843306063c9c443861f1f8a2214433852b027a4a7483580d917e231644d1816321a6128c7ed81f509ce1534a8986db0da6033497686790cf60f52219cdd51e4e221c20d889110923f140c8906b17d2083e251913e809f319c1078bed009e2f1a107c34d0c6e06442a4929d17da4d042968c4b013e11140e793a1053907b663484331432142c5f08c2702c614ac94e906b01b23344251859122b607b444883df041e1f6431a84c3242a0462285c637069a309c0b1852b0a924a7483580d919a2128c2c8862122b6221444386cd07be219c7e2872721a63ca42a692ed041d111604f9439091910ce52e841b14510ff6159813d000601841fe906b253a036421984451472131e1248c58888b3c9c44887d9110e3fa47e2888510ce4a7406c806f26ba3ef4a55865b088a131c27ac249130d131e94e935d0322472c45a817109324644072444581b201bc0c88a3111ce472c0b880e500d2025451792ed203215347d64433a53a0364037935d032228d44ca8c552396033c0b880e500d202540898c4b0f9e1f4424f88671f8a420c8bc43fd9fee4a7406c8c691476092462d42b39c4e04f2000c5a124ee0002107cccb182e106c663413d80061e9400187990279069e06393d8827b018409e81a7041e0acc80a8f27110e3fa4a55872b1f8a22144178a9b061f07741cc830d86ae0ab492342b380c2000c09e81a7041e405479388870c3e00941ef8fc5220e056c7f494ab03ea031c32d93d9019e28aa107c061027a069c55290cf1861069e1598aaa831b0e3c0d3413d8006018409e818d061a2aa40f28c67076e2fc4107832d0a164922186c30d154a106c547430d831a1cac270817d076e056c2978fe117da164c4438fc50c3e3fa40fa80252956031c1ef865b27b208cc1c98dd2831b31bc0c68a9908362b6a0c6c52f26822fca09ec06100060edc33a81970a4a0eb40c6818101b2041403781d9027a2a944f9826f84922a820ecc6370d6218b43118717262e38347a982cb0d963fd20c6c3b70cea065c2928515075a03cc0ec813d154a14ac2c9818d11221b3442489170e4d04f629281830a2a04f463385b504de48fa0ecc637047504f629281830a2a07643668727065204f2137c6cd297d08ee358948c841f0cb40ad9435077a14241fe41a783ba1cdc1cc84c72051045e06c84ad03f501ae2ea86ef0af647243358f2d0cca4134314872680070014001879b00d6069c030820f022e09bc11d8825123220941cc83951e4e221c7e2819117c6058c86990bf03aa153410a88df020a30b2137c23b186207741cc8673077d08ee6348f27110e3f1427a4117841e01ac0d38061022e09bc11d84ad104a0e6c5b780cf02c63bf2137d29d01b204140718bed18aa058c06784a50cee07d4a8987f0822f0c3c94e80d9020a038c6118ccf019e058c2528445022d083e03581a700c209bc18685f308660d1410745f398d210ce48c8824861b01840d3806b04de10cc0c8830d09d730c406781dd1c21131e0a893da88670644634830d9e4e12b444388911f8a212489f426f80d6000c0d383b70212131c11882b0841f0edc08482310e9e2e22035c0030f36069c030830d041e09bc035852b09c205f408483b7046621ec305839b14ea058c6e6406b80c229fc305806b152509be107830d034e01840ad826f074712b4219426f8c1608ee2f98b88841f0c340d38061074613ac0d3826f061a16d436680610746083c11d426f8006069c186826f074704241db8233269a411406c81830746038e25680e287472a9429788a517d90c3603081a7061a182c1d184ad0a5621ec1cd8a7702b6))) (q (ReplayFast.packedGroup 6 0x25a429d813d17da07b412b83bd0e36210462b87759f8a1f521a7caa907aa2a940ec802d15350a2e1ea81d90e9e2a940feca9b155200b6395839927d607f486a802d11b507660ec828b1012417497080470b1613640f2873f0af215bc1e9819112d2085ca9d816d1ede4014010881f08b209046c9428b83b2417497080470dda14ec1db857907a61cfc0f280f3075a19d4797957d032e4b24952423b8652365c45341d98eea076429d8771076e03cc1d68e270cea3cbc0cb8a8f15520a2c1a78a87065608ec403c6cd21523ef211dc5250e4e08ec3d6428b9552148c14588871fd23ef436688068517164c2ca853109322a7c04e828a900f14ec40d4775876e1d3c33a81970dea14ec47988f7100907667138aa4831b000c22281d907aa06343ba84bb9fe6221c7e2905d02a240a429d86ed0faa066c1db8807097614cc43d480792f24174970804702a2066c29d89c70dda13642c581830a4a4564451832906621c9c5de86290c6211348ca4775831a1dd43fbcff3110e3f144038159065a07bc81581d50fed201e5f1896112ba4a7c5f847f783360edc1ca90e5190e21923bac3d50a7606347f988871f8a1bd43ea8891109222147fd853303360edc3ba950312da2ef23bac771102e19ec43286ff072a1dd483d873718691f562ad81d5283906360c6813d18621cdc3cc8005113a19bc33b947d18a906360c6813d18622fb439b87f6831b0f54633813d0e5630c40c6860b1b221f520c6c6f50ee20edc1a1867b0dfe455c46d8fc5031919ee1a186f50a764c8a0ecc003088a201c0cd83d50a760edc0ec881d0af21bb433d905c903b07641ea8ff3110e3fa40cd853b076e03cc1d686751e5e060c5c58bf11f7a1b3440dc577254907661ea81d910130e1c40441d99fe6224442483d50ee21bd40cd853b076e0eb433a8525032e205c1e1832906621c9c4a581d90f59205e37a90810f59201e0018445100e0f540cd8bed065a205a40cd4170fa9205e29d80f3075a3cbc40b85790dda4a9240bc53b18ce1cac38286db0009201e001880690131bd40f284d90b161cfc2bc92e1103e3cea403c3d5033626544cc86f50a760edc33a8197100b40e42d290a28fef056419687d59fe20ef428484ff21751f4610b8c568f9f263c00247bd80061ed63c88c628e9f064410b81752ac51d06248806e8c170cc45e3444589fa000c22287990f1e182c27346d38c0a3f64279460b8e0615dc29d84cb076e03cc84293570c1625a410b90ed1c5608f44b8838d0da5182e3058c69155630dc95d8bf28c17338437a815109e631a43058ab915a62b2c8148f4925b51c0e29d86db8aee03cc2d283ad26ae460c79781970d82008446390dc8d8308fc12082c8888b000c22286c113b2139c2a4874d13e2538410b905d02da05442438c57072a075463481ef1f8a210444383bd0b260ca429889d726751b4e12b871b273e40da360c3b70d1b27643d6444580061114346878709ce4174a7081510d822b6c55c8add1596503c81446c182a231a4305cff3110e3f14305468d8af6162c1db878703ca1cfc27384d90dda4174970853b103e472433dd2a5028619d2338c5771186445c29d84d90c0a0fa4275943b0b8a02148b844eb898a534a222c44509d62aac22284eb0006139c6348ff3110e3f14305815102b233845f9460ba05230da2d0c32d17e513ae00185a109d603cc2bb853b07663cbca52806f0e12182c2b681e30f0a1a2c15386710cf24a92338c53b09b219c2305c53b01e615dc1d98f2f294a01bc2c583b710ca065c3058bfb254a483433cc8f3202d182e2bb84d91186142c1db838f294a01bc67086f502ee4b0433c87430e821dfc30546798aee13642b78f93089a030c851823d1b41168600185a08c8b000c02845a180a2230c29d83b7071e0ecc38485a11fe6221c7e2864503aa15b40f181ef03e21e140a880c70d1633841048d630cda0a9c6d0464581e616847f988871f8a15dc46184d9076e0e3c1d98f2f294a01bc384858b10ca142c0cb86450aee136429d94a500de1dfc2b7844d018619cc9529017047e0b22339cce102a2428c81489788be713cc31e45a18b4215dc29d83b7071e03cc1d98f2f294a01bc384856d03c61e1434582a70be614ec26c83b3294a1c24338c0f319c21bd40bb84f3059201bc2c5823f22b220822d0c577118613641db838f01e60ecc79794a500de1c242c588650a16065c2d086458f0a1d0c3a08bfb19c205dc305ce0d05a242f42e2826504aa4af22d0c5770a7613643bf856f018616842f9c2e1254a1c6c42990172876484c4b345a1889a338437a90a3258208f422c8da080a30edc028444580061112285cf6b0cd913ae0e98ad4888b0edc22287ac89cf074c6694445876e19d42918fcd00de06540cb83ad0b4a03cc0f28745129a55f4010818b07ab074c62e418b87e6405c960411387be062a07dc0fb02250ace7fd9156841f01bc949418b888211c2027c18b063d000e00187a5009d018691b8be2809f0acc0308003009e083c3cc83d5100e0e6c54b881918cd10ce1e1832b16dd0ff604d84cf2b190f561ea879917190f563a68804861f033c6d3420f80061e9410782b3009e000c18783d50f321b021eac8d705650c3e027820f0566000c18787990c8a2e52187c2b3009e0184107891924c22e22107c0030f4a0acc001804f041e) (q (ReplayFast.packedGroup 6 0x2fac2484189800a28cc3958c4918a612ac0abc677278904f6820813d0f222aaa09ec7b5031204f43d2858b0f22079495881d90b42055c2d08f1700ea31420ecc6052876062a0abc15912e625bc6128157182d062609e92b103ca1e442c58aab0dea3e840a8857109b215044d58189179a0d0c461881b0e4e52bc31486cb1075062e2a084c107d213cc372871729a220ea09ec791147501460c68003031607640fe813d061e014482e8151069e28ac82e8151069e1bb40c8854929c230ac2548881110a221c44888671f8a21240f787d50a9a48ec8bc8445185a0e547fb882500090c3e09e805120ba05441a784bb153504f63a689db061e01444ca905d02da05cc618813d02a20d5c1f7c79900090d5e39b81dd1eee0efc3378677107e210462a882f1f8a0d5c0fa829f018e113c64f8020861f28d4028813d154a1e6400283bf1086538487d87e9189601d42558dba83fb07640c5818d00060c3c028853b03fa06441f7849b186a0e641a7914d104a054419481cf00d2001430289151fee313c1ef901918b1126e028853b07de07f40cd802d0936221c7f48fbd0d9a11141ca92608937220492695191856001479f8c2c888b15dc4be8979032240dc279816d02e630ac8e688811e921f521f7c1fd033611120fec3ef0fee07f21f7c0511c560fba222ca2b005a28e21f7c051076e08cc1f7844518690fbe1f784459b220d3a1f7c97712f625e454d897d0c7e33841ca817702de4cc21e9c32d02b22062187c1d9031a062c09e8a3518620774483426f85de20d2124c53b0dea1cd20ecc00303b21cfc124819107aa0f4c82e816d02e60b5a124c3b707aa0f4c82e92e1101250ec60d8047103907660c6800303160f5412481d904de28e494e80d920d6131a137c26f07de0eb41db830f0726502a187d06b00de4a7429d882b207218143668fbd11a640bc4409519188d09be473857711864a7406c906b00de064429d84d903ca162c415881b146218142938a2f07ee126c2224249831a0edc119818b000607641ea8675269a04140c180d90c8a13d40c6800303160f540ec83b7046619d40c18645269a041406c830f04922e2c137424984922fa2187d34d020a01bc07f80f9061d19169a6810500de03fc07c88e713e62e2c511830fa14633820ecc3d503b22654633929d20d601bc322882b061e07b41e188411fd2402c7de430fa0d601bc94e882b146a0edc933839306660c3a322c19103ca05d4716935d1332265407284e7807a454a1f7c1910dea05d4716935d215a03941ec8559007a0b5e0f283ad10ed07661ea83b7046628d44cc8995154a07645f68159065a3ed440c839503023cac07c80d9030645640c4906305ae2f1c0348c4b0c760fbc94341d9876e08cc3b88a35154a0edc33a934d102e03645e380cf2899062e0c6800303b2062c27387870c8a1bb429d8a3b114a30da322c78718d1139e3c384e6831707640c68645031619cc29d8a3b113e31bc45286cd13da4df40a885310c0a3142452d03909e60544628896b2051227e0ec8645031630da413cadf2576309a339c1d90c8a31a40c5c18d104e062c3848e2b17f6277429d878f12720ecc3c2866f000a19cca3494f5249a0ca4443888b1fd222bc35486090e4e1b3480b89a5201e25e2339c70907661e1471589dd0a76239c80b88c3113e40e20c5c3b704661c243c787b7000a062ca34924d110e3f14339902902a24a8471c46738f1e001492688911092221c7e287090f6e01bc4bc8a9b142e0f0c0038009065a19cc5f1418b8e121edc03783b30a7628ac51c88e713e6077450b8deb03161e12413c18d104e1c247158bfb13ba0ecc3c28995202e525c461889fa05a217e38682c6904f0edc119882710b70e3471a48278a761bd44ca8a1702ee40e2322c64503b3063400183d503b24174413819102da216c3c3873f07a64b8482e8047147607943cc885f104a0e5443bd57d2399217e0f289eb22a5216e82e882702da0644970804707a61e1c0f289e322a5209e970905d008e20241e983b72876306c40ed1590ce90766001818d07aa216c0ec881d253a036451d819103ca162c29d84d9135e31bc4d588c30aee0a2c40d8c5b0a4e128c413481d83b214ec0f2858b076e08cc4d78c6f14762aac4d58ff30aee2214443886707da153c2d1934d18b60364251848322f20fdc40e8c5090b70f540ec8c6890771364461857710633d4cab641d98e1240ec3a281e5076255f41db944b0a7613642c581d903222774293823b9eda17fc11d41d984660762415c16d02e6472a413c3f70889207631a84c3221d11162ca8885088a221a40dc70b209a3d4c8b8444590ce120c1f6c4d90a9a1104882856e851742743a48f53209a510a0ecc3b11e5607943a2957d0e1240ec88b81d8847715dca7241d98aee31ac226818b22b1063627e844500060f5429d818d03b20a2c376905d25c205441ec8047103620741a78827032225a410b816d200a25e411d83ed00420e54a9d83bd21b61f52413d05d02a220741a781d91535207682e92e1008e0f645528191042e05b4802899521120084076951d08c204c240dd05d02a2076483b8aa515360d3e1cc873723c90a2e1ea81d905160d3c0c88969042e401440d881d186a269c11d914c903b064410b900525aa1cac016897d12f2039c11d8395104d206e1db838d042e) (ReplayFast.packedGroup 6 0x559439386290b1201bc2bf82e10e1a34048088f23292d06be09f87090b1214ec26c835b299a19bc34a84bb09ea0ca438d8723250a40e40d7948502a2131c1e18841108e3f147f4902f217e1d4c350859489eb162429d84d906b61c24aa594cd0d2a01bc337813f09ea405c38b823d0852249227ac53b0e4e182426385af0be5131e263956716cd131e4228847115e40bc354858f0942012c5d344bb8e12533434a806f0b1214ec04c834d10f2405cab28ead292e124e04c84d902e6124c41082590529124e1db81ab072638d209fc709092653345b8813f18fd124e494892b0a7619bc34a901716ee12842ca804b207222144438b7502a2219c7e2893e880b01442028b89088b319c221c8d718d110160028051018a03241378b89080a3204633440598ce1c24a66869500de075c5f68995202e10145e3956710823f1420f81ee880b1c24a66869500de265480b8c550cde14ec1a695650e4e312c304849d07f2198435187c11156152c824426f876e09bc3d643ed87da10141818ade880b124c0c38b8b184d0fb63078aab0c1e061c5c58bf2872f0e5c55243d387363dea1cbcbed27665422137c051019203142028445088609bc554818721a22e2c1cb8bfe84df032402880c5080a111422181d707a60fb454a8ab5072e465c4c8902905fa09ba1f6c18721a22e2c9e043d380a203140648003080a111422183ed0dca12145fd85890ce20f4a1f6c0c50192000c0288405088a110c1f68485830e43445c593c288870014242844309371c242c4853b033219e4a664443890a1c242c4853b03320d6ca66869511e6110c55044858e12061c7f98b8b110e3f1488981511186525c372844f92be036a222c405088a113a23dcb7b25762a02227ca7716fe4aec5b74445800a14ec384858903325334222892f202d111638494cd0d2a0d6c29d8589033211144778a7d088712842ca88871f8a1f54221444586b60ebc29d87090b1206645fd8ff3110e3f143ea957d0887162429d8577286e20ea202cb89080a10be5528bed1f8230c2202c1a517110b66196853505b106960eb87090b1214ec5528199132a061ca66901717da0cb4853853509e6312a0c6c6e50de2036a064c0c51c5603240628051031a06941acc1fd1552124c63741fd8c1e07f455541a5834a29dc37a853b1fe6221c7e287d51122212441e83b712da2d9c33d870b0e0e24cc497883a831b014406480c5000606321abc58f09e62aba0c6c18d06ae1c2437a853b06b24f1c8688aa886b30d6400283ed89e60f4e54d8a9f072e0e669f5858e86b3075c7f990d11bd6222c1ca8397000a22bc3c286950cde532c616435783fa1c2437a88f302a507f637a853b1fe6221c7e29400831b06340d2ca771fe6221c7e2909916fd063638483af06b614ec41e81990dea4c7c3a28a770a763fcc4438fc50faa05beabe883a819303141db80c902de1eb437a90ad1c5a0d1429d87090e4e17740c68c67190200120c6c55b0ab20ebcabe80dc82df0edc3d6816f0dea14ec5528c31072e233444b4189a23a03720b7c7090dea26540a9c8c301bb4c7c06dc2c7299903260288b88818b000c1ea405180a21e6c028818d0006037410d80c9018a036c1db885a819303143d28791043606442a08c63185e0e6400280c904024f3c62940dd8006063402880c501ba054c3d2879118de4ac461a8aa9073205bc1e98bf082df1bd47d0816f02ee0e644d2800523963ddc33786772ad231620a9c05101ba000c0c680c502a61e943c880c503122aac0d28a9a83131e4406283b703121cac00281a503fa0e345f18fb526c907f60fe8ce0834b0e64a06945c8313062461b940d1082218c5f941898dea3e840a88c3720521fec46a815f8e6218420abc6610009054e02887a500a21e440c68a3b1456184c63f800481bb000c63080510f4a037209ec7090f6d037609e81050006063402880c501ba1cac61783992ad219bc44e413d8006063402880c501ba1cac617800513be314a06ec7bd00a1031682080c481b705d48bf40c582ae031406d92b1155207942c589a517e2062c196938120c5036e3d292b115521bd47d0816f02ee054499983e903ca28e44d28005189e4e048e591530956430c8ac80c7288903163d2813d02ae06240d280c511e600142c581e52562062c3958a8f11ea23c454f880b061e1b343728fbd106620ec46488d106520cac2f688af150e0994314835702a6057c06d8aa1020a101421740db9ff6219c33b83f9235612048c986a701ba036c221870108f50d5e6fb86dd05350c3e7d081fd82a210fa0c4c13d02ae031400281a5031205440ac92051f421ee41ef83e90d9a2f9c7de80750a6a234c43087d7083a04641fb83f901b210bc5f44189827a055c0c480c483b71cac21f41898e5606220d2c72b018a1bd47d08151031310fc00240c5818a27cc511800502b20cb440c839513e6288c0ac88e7256215c40f285410b16062c0ed8a2f0a6a069406c8105146212741fc8188834b15c48c18f2f0306394c0d286cd22a21f9a0c4c72b090a544c43487e507da069428491a2818b4ac40f286f51f4205dc0b7800511ce454c8e591591f42054415183ad11ce07942c5818b1f66076c2268a2f1462031424e80c706b207d20abc7a518c228cc09e8189000a48f43958c53094a055a0c4c18903b312c422483ad020a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45a48a485232a5106ce30789ab135e30dc2bb81b30606316c6b784b3193e45247c4852326d10c0ea8c8885110e518c0fecfc51fd2500c3a841ed8d9a23320d9c66f0d121a0c62d41a5805a319c3c78442805b03245c48b870a92066c3c78a0b12662e344978b8f005a2dfc0d28885110e219c7e28fe91f7a1b3481c84f325821f540a88b8307be168c0f781f509522e142a69179021640620d2c8812a322e0c5c2863507d212e209fc00300a2000406280c9076e08c41ea813f034a06cc2a741c79476183c51c41b397f61c242a481b302ce0014412924d29ea12b41ca888711160ca43c28fc5115e19bc88986a902a218248068727031e1b9437892e9038e0bbc71841c7889e2f8a0d9cbfb0e12152400288e711d206cc3c28395164506ce80b8695207213cc0a8921d0ce506960288001018a000c06483d5027e1114062870900a2000400180c907aa04fc2a483b7046228d40028995034a533442d41a59332075c33790170d2a40e462a815107c504fe1db87ad171215243848bfb000a24cc4978a0b104a4934a7a84ad072a222c1948785115e19bc80b8ad08193032409f878f072d04fe0648b890f1e29dc5b78b8d171e477436681b281930f54064813f0ee20e5a09fc53b0192075c09f800507da1c245fd81a51312493425694f5072a222c1948785115e19bc35486090e4e1b9437881c7093620da0e3c709065a113c24241a583ae27cc51181870a661b5a09fc0c9085e069463440c99712282c0028a7716de0cb4a7a40c580a2000400180c9018a04fc0e383d506061dc41cc41c7827e2e1c37a8b8d03672e1c29d8771171229dc7f98933126224b44978a0b110e18fc7e289190faa13cc96085a317060f7c5518b84827f04fc1ea84050f1e07f4637413f8f1e2e3a062ce2b07a900060d98051018a04fc1aa83590002071c1d3839b03da0ca41dc843283db0e6c2928c4d0dfe475c0a881ed0c1e50d425f8bf083db05440f643a780a2031409f8355000206cc0e3871500a2031409f878f06aa06cc00081c7083e31a20e3c359038e124c1d343b99d260ef21d3c78f038e0ee46348329179a1c8c1d38c510a6222342c943b98f1e0ee40e3c3b7038e216a000c13f036601441aa835907fa000425d84938736075c249860f0ffa141a25dc525139e05441cd95a90dfe07b61cd81d718ce41948ab400183660ff400083290736075ca088329086500060d983fd073604fc02880c506aa0d643c783b709760e341da8efb00024c040f6832b0c1e2fc2000c19b0d32042400044bb876e071c1cd84bb0c1e3a4c283cbf1077a12fe1958bca89770edc0e3849383da10ce78c8c6687fb04fc20283fd0e2a107e028813f0f1e0d540d98359077214949d589cf02a2444c6288fc50a62457a1fec051018a04fc1aa83590f1e0edc1fe838d076a2464766400184da026431b8d7d1e12000420c84cb1e0d0ff61fe871b0372525a1fec3b7038e0ee61db8bf3179a0e4c1dc41c78a7602641a68637053a21e414d83fd0e4e09943729375083e3d4c2e282a507263d940e38852883f01bc25f848e880b1e3c63443fd8a761bc4a6d41b380a20d54062813f06b21e3c5c481b307fa2d9c20f83a708090ff629d8099069a18dc8e28555236e0a7428f85231fce0ff404c91b726aa124a1d3c09b07fa01949c541b3971e0e9c5b78b8d16ce1f3420f8433100e06ca219cb670a420ff4202441f96ce18d4202cb830a62164c4488849086506ce29d84d90e4e232c0dc81b30382154c27c85271ede01946b243a78a760d345c783a7171a18dc7f686cd0e4e1bfc9d5907b0a622e0a1d3c637069a026414d8879076e0e5448c826512660e9c37286f11ea6171415283930b410e9e31b834d01320a6c13188790a761c9c29281cf02da05cc2d2802086b31e3c1ac839787da0e5a1acc3b7045e2e245b78a770a6605641968ff3171643e444288870a0e01a44338fc526aa41b40fa8b850a9a50621aac0c51c560314028813f0f1e000c1d38359171a1e3c1aa8b8f14ee24c4496863e86ab1e3c29d840506520d52202ca77111a3fca1aac919171e29dc7f98885110e3fec7f48354874f0144062813f0f1e2e241ccc3a7080a4ecc0eb85f9073110163058aa4874f0edc33d86ff0733319c6348aa50e560e9a137c63507f904fe1db813f0f5906be0a8853123d104fe00287090006014406280c904de101409f84bb035e2fc45e5832b2ace465c4248c35112253342ca8695094231620d7c1af0732107cab388411f8a444c0a88604883f2524025439992be012a0d7c19b083e4c041cc832b2ace465c0d78c2a883f1c24a66869500de17b43398891083e212480b9567129119ce2ca858f0942311a20fc8871f8a107c88945ed8e1253343378be71772131e253861511c912ee02880c5019209bc202813f03ae0edc25d838d098e4f1ca1444c7869a026443c800300960d340cd853b0732529426387170bda45821ccd3c317c60e645f3413f876e04fc3d64671a0b62e0a322d08927e104fe002813f1719184e0b982088b430ddc937837c89eb13642bb84b508924b0484e80f107b23e220d7cfff0b1d04fe09f83b7035e0e3427a93012ace211c81785950b1e1284a528ba71276012a27ac34d09ea1b34a9085a102a24d9a2f6c57710a516864f68b7e89eb5294263c4d90a761c241a6809910f2) (ReplayFast.packedGroup 6 0x1ccc36e867b00e21cd40eb872b0eeb425c6ec47518a7a438442986e08e6b08645c4473380e22a92382c4b50892501484e46dd80e216fa145c58b0886478c39940718f5219ec36e879b00e24bbc27a40718f4a1504038828a8e03051c95b40718002183451685070f4a01c2145c001158a2b0c14589f48dbb19ec27a879b0e02000436e8b7317462e7439592270aa613fc29688c917323fec3b9866f0f4a2e8433b945317351b763d2821b0a8215cc9e7859f09321b72380c79b00022e0410d8f5b0f4a126425886dd8002410428393b5000a1b5e9e2867718751b2e2bb84d90b0e12d422480f11e263e24285468381a6229c0c78193217912161a384848cf731a43d484ba8cf30004339c79b188516860008c388517075c0fb8001021201fc11593cf157901c6000807119da30a42d0931b2a2101c60eb80011302260c621800500fe30ec0388c3d0db2122c8694071a3e212c42b985410b0a13641cc88c300e23e241458f530a46538a03fc07f0cee47ec6b9850910d623748c946598cb2286c03c8a488cb301d40398bd08c7f1b343ba461382a2056ca4b93d68c1f0cbc5e3460d80022f92305c00111fe28b22fcc52f268117b60008c288ba33f44476926511d6041407f8995007201bc96c45bf800230fa2d0c00118520acc61e45538db23ef22a7c0011301141e0008c428567489c90884ff0566232227ac001153912fe1e38ebc8977000462244b9832a078443241c7889212d407881c6893754dc2b74493823e04b416682870d790fce306835b0af63cb48e493af07e61bda242c09922664e648e1444f9ada042c6e1444583ca454a211c4230a4d03ee06780fb03e9110e2bb8e00886740f40b68f90885f06e4a44441f8012107a212c4cb0cd21af220fc44d239d10168cf847087fb01ac87641a581a606921fdc6f322390fce3a4865887db047c8f143e5879a3ce2173d10d05cd0f8e15e925e80d70f6c03543d78e8a251a1eac33d25f50f4e3a386ca86671c1c8a0411d823a0cca1dec6af22050ee601585d0874f4f5c59c43998a7a184a1cbc8792b010d661eb83fa86ab16cc90d434f8b4e1092198d40b23110c6643c9498861f0edc4f0403180620f92044c3d901110c0e28f8f1a85b33e4421e42d78c0a0c6427942b19ea6254c9e441ffa2b20b5a036c0f30d8201b20edc1770411071e85e813483673cc493141a1865a06820d2c4cb1ec1062e226860507d2130c0b69540819b476c42340b38322085c8028d4c80d716b42df80cc80a30f6c1ee9000805b224442487d92b45000e8db8726800300043d2800100060144016806b000a02cc3c881d70f3631bc1cd955d27aa0efc9a386770a1220fc06c8c591ff61de2059c79103ae15c426c854125de02cc46b89af1356062c9e883bf27c6316c42080c709621124a06910508e630dc1f9807083171e4446b88c3135626bc0eb857109b215042c2930b0316316c22491f1034a08240388f891ea6441414586930ffe4dca0d2c541279e230c2b884d90b0a05cc0d58f890515062e2528c40827f3e2441d40b391ae28ea038d1f11f123bfa035c00500d61e6c5c6406b8ae2438c5b78791171e1cac0358a0b027e1b347de883311a6234446a87cd0fae22bc4248071077e246469688c3126624bc2b884d90a8216143378677170a47c4ab480b301b2148cad1828b02e64b6209fc791171e01ac505872b061d03261788e3080d7089445b402d8002000c03580c90f361e4401693e118de2fc41e98aa8805b075c09f86cd1fae2fcc0168aaa82cf02140c5413f89e6235c5f98aab05b23142064c0050006000437a8fa102a201443c8806b0192246444b945f153503263cd83b70f2203247ad822b027e4f84637839b203a47d209fc6f509e63e840a881d7256215040f78fc511ae21044d58aab18a225b44028bcd23e20d0c4ab8c5b062a127476840c98dea3e840a8879b0f22126426480c918de2aa451c81ff09623162064c1d703de1fd43f488d7155628ec0c3887f09823142035c0010f360014028806b000203245c68a7716de1cac1968704824b02747a5406b800a014400080030f2201ac48c8b8d18fe2dfa035c06b1eb60edc11592b114ee1bd47d0892f02a215042798805170647c45c2849d024a2d9c19880791e2d04961a19363062a255a035c6f51f42054403580c903b62e32064c791171d01ae2648a0a800700043cd8001000601ac3c88c6111ae318a035c05100062e1a000c0010f3201aa062ce311c820bd4709406b80a20004001806b024a0314064905d02a204fc1cd95a8827f1e1c82e8151000a2fcc8898fc51082221cab3924d0b2a163c5e68a3b094231448b18c5a81931e1c82e815101922e3c1a78b7e81930324002892f0e7e4174970804702a21bb4a708b83094e163c77e8887019e3f1450581ef217e13d42a688df170903263c38b8e818b1e1c062406b81921e1c092806b027e41740a89077251e2f34555833124f104fe83b8a7716ce3fcc198888c80d70edc83b822f00d62c8c158930a80d72e3c82e8151069e0d0c83b853b138e24bc0358b7e824b03243c39111170d03263c38c5d018b2e249d9905d02a20494634402d865a42ac83640018002014400180c5027e069401680c9076e08c43c78549038e074c0b381b318de269c4d28c3507363a4ca6b83bd18b20ca43448d6f0966)) (q (ReplayFast.packedGroup 6 0x13242b989390a121fb40eb8933187230f429a88ed19c11fb627e8b808a1313242b982d720b6355c46488d31ff61fb42848933187924e65d281d7126632d467082d702a2328c0f7853527e924ce0c385830226056c83f9025217d14265cd8b9d0cee41fc28491928e9b1d341c748d1925a02c446889328daf1cac36b49338f2222744658a2d12633114395909703ae2e02465c8cb1539234649680b1113a066c468822b170228b40eb87910a824f3c7e9889d1aba01d4651807f193123463c8892d01621d3444e838f087f28b40eccc450e56355c21f88d102a2056c4578dbd11e20764652492d913a2c62495c7a9163124a60008b1a922f0004581490796360b5c58f489d918200043d28791120e227459348b58cc20efc9d893d4913b13f400288b50e56000448b889d077e2b84337883f2ad23d647fd80d9277e455a45ac0011169241e3c8890711c124962908f9e920f1e944608791000a241c2c0c5811aad23660008ae111b22c5a48bc72b0002227433b8b1c920f001448388ab83b200044ff866111562c72483c72b000a00041db89038e66000444e866f0cee55ac58e458180022354424858115c123d6000941e8feb16142248a1f27e6191c3fa8f6a91e319dc2528d2c915719dc2528d2d2ab622aa477c5b10b661d2a460c79b118d21ce25295348feb145c8a4413381e604ca089c15b03ae07bc3fa87fb10e6235446081129197086c46548ed82a2409a474c001163d23960008ae091c3000459348dd8002298a46bc1111b0d232e2a19391062246ca463c001164922d61cd8ae0903b207445a48b780022d2245acf111b02105c78648a5914a369a456c1952a791d061ed83dd0e8122966e1810d1da1227e0089232912f0eb416848939ada369c0888ed0911b31b46c7427184e23a4243fced31d7a0a046b6487d9cda35b413f8ed29017202c6b64879800e004406b4877817248b2405c80b1da121c620b8c65203521ae5038001149d21a602b88c490cb294403b8ca090b7156c799427184e239b242bc53b0a8a3d8a429c5591efd210e2ac919c90830004537483d8ab6475241bc191042920d65ea800115f920ce1198210891708c424548259b720b8a40ec81d1e1e10646bf481d8822104c6c14819903239e41778de290330bb417c8e02902f13647ba47a38156042c3d1427184e235b2227c44f1b4d202e0878dc28387070c0d88526900f004400480a6900b162c4cd47f7a2b208523f3c3750d920ba2242c485053917d62fa8afe8fcb0104024847880bb02fc0838f7d00ba041a3e6cd4b1a82138c67847c184823d4ca8a47bf837a399a3dec1c104651ee634d92fe8f6b02ac08680d18822172c06847a38b8e41ba297c52f11251de69d98c3e8e6b51045a0473396324d2458b46ed9f6215ba36ec65913e919ee2a1867b279e01ba33dc54329fe4f3c99c460f8b5616e4336460b8caa1d2a2a8cddd1c4a37a2159c0271bad044e26a802502261542001c28b00062fb43d1860c80070a2c06580030336182c0be8c1b09b215e497086ed0a76438402392a72a0a34cc15985bf9e761dbca8a92568917009c72a42b38eb2207a145c00305660a2c5f64485806e21f2145c48500060acc14593d70bf2319a145c0cb1c6a16fc242821d079e000c0cd860b28762fdc3d380cb0566445c46194b7091604a485e81471a023bc438b829d0516183c42b460b800605640658df28b7f000c0ac80cb033616fc0be8df28b7f121400181590196066c6f98c1b231e1e9c461848ba96e4af4a599258890b000c2df82b38f5218343d4848500021e9424582b3196a17e4660448b897613f40ac80010916033c0fa87fb11aa310c000872b0bf251ac658448b800229442fc8a32890b1ea40ac84bb090a1e9428380050e5610fc305448589761e94159c0011702075c33c906d0e564fe400240cb81960acc3ce860c8567032c5f687a907250a2e5ee8b6d17be075c15940cb85161e74001828b0f5205640658c6918ce2e2439581d703de1fec46a87be81970e44001828b0f5205646348c670e56319c3d38005019610fc51a42b3891641b2145c001187e0e4c3a6867880e300045df4003800601c45f6400385161b7439987350f4e088c24280710cf6265400189691b5202646268b8902a2063c0eb93950f3a001463386610e56266461887530566234c9eb87f902e64312001c34b0a92088c5e38003048e39b23bace4504a201140e447358dba26d4242c28b0dba1ccc1a58485284d000e9628e451faa000a242c6dd0e660a2c038867b0696152411184850e6a36a493e80990146382c28d851f031e05fc95b800f008a1afc09d916105721c5c31882af295e114c231856f06c6470239ac48527ae0e141a58223265e319c5e392270db2091c2968e7518961c5c04d8870890b1cd41a5927d047e088c4cc85a509091cd626c83850696088c99787a718ce26544cc8005178e19841238e731a0e0e642bb88c30d06142c0f381e90c89154ea3e867715990a2e36e879d00e2319c0388a350516075c33d872b0eea1b72145c071146a1cd439986dd00e219ec14585d116f10a2e067828b27ae058c2a992271192234c27f8ffb0ff2455c0f9839503aa4b1c5c4428b819e0e642bb87510ef20e445c4834b0a9206441458fd11b3236d481682ed1b651de682f8b888e6b01c451a807118ce) (q (ReplayFast.packedGroup 6 0x1faca3589cb06b620ea0c4c5330b26221c7e290291b2220a20a9c7090312054c4188859155a2b14532878f20762b0c337843f13ea184455f883f1007200c97b483f894e128441f8aba8c231c2430848598f1e310c0a98b190e120624308816e906320c454e483fa0ea2af2418c15303121c2441886118dea14ec393910b19c1054e38486092276054c5568ac511f21e3c81d8ac30e2e198498f93450c222aea0a9c78f188644ec304870902a605bc4898b3d165240ec38b8661263e4d1459a86118c5e0b1a0b7cff3110e3f147f481d302b642fc30841538dea44ec384816f1226054c594416f8e121edc03783b30a761bd42c48ff3110e3f143ea838f0e8a4c7c1ad816e90632c64414cff3110e3f1418247f5848608f419147f184661fb2351c5b503a50c1688381d283131e4c36587930311057e2c988871fd2057a0c4c0df22760c145628c7b167e3fcc4438fc50c3e1a8c5d181890d9a1bd46f28cb28d47075c88990af02a233846594305a2761c241828aad11f21a8c37386f301b51a8e532870906863e7c3c787f115762b0c96b8661087e221444389f510ce3fa43a9854b299a529433793fe860b1c241c783050d9a1b9c37986f501b627142da8912860b0e3c06f8189045e14cc3c7870906863e7ca6686950ba6164444588af110e3f14037866f0e8a1624351850d0a761c8418280dd049a1fd44148b3d10d606745d048298a661644401d4a711151fd64ab8297053a0aec0478e3d1e3a3e247ce46a38e125334337878f06860fec39380dd0c1209044e580270d4506261d787450e12079433a957d0a2a06223f8c70906863e7c3c78abb094e2b0a3f7c53b208e4b02188d03d062237823edc00116bd084610882130a2a1f523ebc0010a851d36a3684a1249d1cd600086ca8daf067451646cb81be30fa33dd18d147119e60a88175222649049eb46738b1e2c6a32ed30528d9160e002918d14151606765803f128d15c606f8ff316bd150e06f8b208a8307540ee926b172913a606f8383186110fe9268a3f110d008e15c8022866b1cc40ee87da862f298c1968b02846b1cac39b8b30844b2d440008caa83b332f40008b6283872e8c0008aea82c3246498a412b8e6a2cf208dd00f0eaa198463c4113862e4cac39340df8162046c27e81130002037c570411b8f361e44089800101be046c4728b25000222ac593411b8226231c3d4811b01be044c2a0812b11c21cac0008902825708ac9e7812a82ab132423a41138ce624ac2c6893301be1ea40b08113214a2e02089c16102261e443d4811b01be150421f8a0f04562e940ec894c8227046c08940df8f22037c00081c3030e055446080de8387046c46e80de82ab507c45a41138f522a7206fc79b044a1ea458c87910f52046c0aa854101be28b43d486790f523114264857303ae160c3958d5711a61fe40f781511b7a2a740898c3c81bf07dc084822b019e3f4c9e7889f25ea06a46c280df066a32aa08dc79b0f52046c1c9405b80b6070a112c7a9163216343c88002825700045768ae313ca2b9208dc11b118219cc08dc11b0f521e444708c44823704ac977811a82c31ea43a6412b8ae2438a08dc345025605840aa81b104361ea40348581145a076458c872b0a86355c067909711a6075c3fc87d71736046c07d84490956036479e8b9882c31ea482085430ae64f3c959849902c2160450081d9166d058600086d682570d14175816104361ea446c8b190f52086c3b888d9262a0ed40cd812b1d7d05863d4822522fe055401c81510cf656140c885430ae63f4c9e792b30932058411a83bb80022c5a11ac06f165226c463991cb23ee08343f890b282c30bac0b088e9187905860c88395033601a4365800113fe2c7458d890b121e47dc2968235107e216427490d90cbe19741dd86cf02c11b2e1ca8c3b230e0802112c7a90a86089233dc7a90d321dc41a285430cf608922b1cb9d00022b9a112c5630d964f3c11246cb91b230a22b1c8e517010896112850993fe08a60008a2c844b077c03f88d91875076647888a910e6037c5c04155913a1ea458c879b02a9059e85e847482ab1e440aa8225043e16642cd859d03b21ea4284889d0f4a1fbc33c858d000636fc194858504522e8449b8ba51aae1cac46488d31ff61fe443088750ac62e7426c8dbd0dea059c9e581db02a21f545cc881b03ea1c9c1e980c710621b2c3148b9b28de2da22b1cba10b0a056c01281ef03ea0f7c0ea80c70fea11cc23a8b9b0ac624fc33b9054845316340018c450b061cac089800503ae355c46987f903de05446de8c3c83b305543d4889d03b20896114815483b3089454e4155927222743d48a2d0f4a001444e87a90f36310c44e87a90b1a1e440018803105207640aa4829913a1ea42c687910006232c0aa48038f361fbe3d4838e82ab1ea40aa892c8a6b185442e946e866b06743fd88d51aae4f3c65641558a6a1ea444e8a2d0f5222743d2879112620012095cb81066a30a461e88291f6e200c98d87ef02aa23240958fbc929b4f3c5cd494b9c42392417f8e14928f119c9c6493fa40645d4285493b817e339a0b3c58502cd14262848939913a24aa284c5090b1a24ce3c880ca91db0b0494448d183b61fb694093308a13142429a46738f5219ca29ac79b0f52227462145098f5224b4058889d0f2223449778a9d09fa) (ReplayFast.packedGroup 6 0x64437a81751c5a03943fa803d239900b600089ff163e2c7403e8f27094605c401643238302389c173c18101f600041db872b0046037c33a88dd0a66164c7e788910d9a2124840896d15e106062c083bb01f703ec29d86f509aa07940c08191068a4d740ba8e2d039e1fd41ec84e68303135407d85810046060406f838304661bd429d858b06463fcc108888706be0d9c7f48f2b088652ac840865b05ce3632191c38311f223ec6ad88d08303135407d853b0db6008a089c3f90fdd03ee0118335071e135407d81d3074d03ee3d38b190f4e28b4793888711221f647e2872b0a563f3c3668549068a064406781f502a2039407d839506ba41ec19186ff022503ee0c887a70a920d1406f818101b203ea26ac0230f4e1604614438f866a008c06f87a704660e3c58c81d30e56037c2958f271f9e221c44486cd1f8a3fa43f494ab004e0d7c79581830a4a420454e815b247e07d40d18329019e22fc36e43358b020cd4a8f83599c4e26c44d994f6866b008c2a08b19004615040e98f27110e3fa4a55865b0c3e3f1454e81a782b6069c01240af8a920d1471581dd0afa074c3ea84d51e4e4df442e8885110e222436786d502a2138c19a8fc51fd243ec0e781f10c8201a4516897f187202bc25483590839160e0a98c448a830ea42a0458186a2150e283838e8a83087489280f322ca01ac3288ecb011e092c35d87d28a0f1e9c01142119fe6009c89c402381be008c633821102a6008c06f8c688423008c2a1802304221cd2274cb9f00022ba2108c0050706084401180df1862037c6ab88c926362e22108c2111061084e2ad909a8423084401180df0ba10846011854300461cd4002802309d2008c06f821116421cac06f8d5703ba234c84b87f913ee40a444f861284230874330802301be266419f8023078a037c89287ed22ca03cc5528601011e1602011c5830046141c59240238b06054c63780230b060e0c61a821124162baa108d0f11719008e01185830706054c1088b6519be325c8c6951f14b9084601181910432160c1c1821116c627a44f38c930752547c93287ed020a296c0b8898b19861fca108c33d0322086484a93d707060844932810501b2190c64542118322086410883a90426041406c864316a108460c88219231a0ea410980d90c86121c0828a56804700142c1838302a6008c10883830a822cc42b8cb9510c22ada2a0c11714e22bacaaf8570822f07748788a83113e3fcc4438fc5022d08465b28adf192e227c2998177a3ce077408bc61303dd008e0fb8583070621045988ab71fe6221c4488fc50fb20ea42a093d70dea0e0c59889bd13760f343f681170a2a05dc10884f90046010c0248f1c8a83056c85781f50a82033c5224117a4d2084c08b8a44908321049eb86f507520f345548b251fe646344438a391f8a03cc10848419e4e221c7e28b25220e2aa23aac84115850d5e753946b27ae234c37a902f06ad19e63aa867890d73f14a1e458382a6160c418838310d619e4002872b070621d47158ea727ad21d63f58a9a8cf32ccc64a8b970cc210fc52388611572088c33c91c520fa2f3ca5e8c8490d70e0c3aa886b136e26e45978875156a0f1487948758e5614cc7f98fcf110e1b347e2861303de07d40ea80cf24d6290a435c383162e0e0c4be89791aae10fc4698a2b205e53dc7f98a9a8eab26fc4e08b33192a198421f8a4729ee2ae47f988871f8a3fa43a9875510d642fa430c1d71fe6221c7e290af222619ce0a8865d99c2074a2c1c83110ea001433988611c564f5c295946d0e9a1974469902f0b1e160c58d89ff20b62c722c1d0f10b062e0c82d8b8490c351b4469902f10c2482c5704861a1e23fcc53b4673800a19cc71593d70a562184486891129ee19744ff46739152298c299946d0e9a19744698b1d13fe40bc07a8f410ce522a66ab843f12ca234c4f988f311ee0ea4817821d01ce45942c7808f04962a7c31d87d2913f1b3437a92f927ad22763098e0e90eb054c00288751c564f5c295815e90eb259455548738a664df442e886b8d9a184a430d2a327ad217687a859290b32e048788b189063037c0a987ac8fd73fcc365cf471aad10de7138a5282a710dc3eb81528d2b000459044378f1e054c00083b7071e2c940028709299a1a543378001086e2c720a9c79302a518465c98a0d087e2e520a9c78f0d9618441c78cbd139a054c1a285490e12533406e866f0d2a1bcc11287270942541c907461182a60d1430887eb139624dc48981d71c5627144188f270d9a221c58287f48fd71fac1c748318cc21d547ee81d28fd71c240a983450a921844a6680dd0cde1a543798fe70e4e097c31785dd0ba638b43f58831167a200c1d348318b2a221c7e281d703e207bc063815106460d8415747eb9742200c5ce47d58a56326a06ec70901b61b9c06e46118766054c2a48709068a184439386f30dce44ec1eb80db185118460a989dd22760f5c0c883450a9218440e7817102d647340f28c288c23054c89d81910e120d142a48c292076460c160825f0226047415743d7848609041eb89b086b7152439386cd26f90666597943d172505be7ee946c82a71e4c0a9407980f2129c30a906882a7037c0a98c3e80db156c28a806c82a72a74621878f1632054c2998593110e3fa47e287090b120624614816f0dea14ec98f81990faa)))) (q (q (ReplayFast.packedGroup 6 0x1a8c3668ff311121fa4443861f1f8a14cc0e9815b247e068c194872722621ad40d386588313076c36d87f082370b9c0c4800100a230a203cc0510046163403c811b075a19d4a0585150a4a065c74b82dd07f6036a0cbc11b00f2163402886750a4a145401183ad281607942a0800113060d0c2c086ef0f59046e03c819700a200043c383430e121edc16b811b197a22a463c411b9fe6222487d85330e120d0c000811b0dea3ee42e9867318e6044c63846738a6600044b28cab0226328216bc7090f6e01bc028878706860ecc0008ac3155a2b1455e82d70e9a03cc29886431f722aea0cbc051032e54aa1c4c6ef06861cec39e8875202209343e1411b82360004659896518e9046e7f988871fd23f14000815b220e42fca358c7a80f3046c33980510e7e0794011858d0cea14940c18515124e202437784f500e2001401181e5075a15047f988890fd243ec0008983187a16d491f8079065230e41c487268ce7046c0288197832e0b9e02884f4832f00041738c288237014408d83b32a55046e0288001188601442c6883f02360ca445886750306228c91f8672823720fc2c6802300a212e408d86752816145429281970f5a53343db87e101ba01bc11986f31fce42f4393825f2579046e01185330b26221c7f4800102361b34414853b1186076c45a825510621c9c3638824916b14ec01188c309e6076c31e8255106216cc4124829800220a461448b1800200144b28c28907f00040288023158a2b0c544843f0cc227d4a5e8abb098a20fc76840518f4e0142455c24b064d22a63988ff3110e3fa43a98885105e14cc42e81511f9e1b3464481dd05a70b4c190406d843a0ea4934806d24d501463c980508fc31f84476958a80a300143ce805083170f740c541498ac205222e8c5ef0ba121d60118db890b3008c7cc484180464d4a418c023218d0c5e00083169037008c4da40cb8046032a3dcc5c70f7112fe1e284be89d7151427548019cca21e23fac02326ed1fce011936c8f97008c3e54563a7ae158a3f7d07720ad1fae011909e864b008c192432180460c82193c023064d0c7e011831e863b008c18e439180460e421c9c02307250e2e011838a871b008c1c6406b8b8601aa199c73b06651f4e0118f028eab008c7f2473580464dc236ec0231ee51b5e0118d1c872f008c1cb46d5916205e233dc5191035197600694728c871b04910460187521802320c0832259062e1cc818a809f008c027457f89be15fa0dfc039037d1866011932e8293137c0a4461385f644da2e8c69b0c310d5638583548b07037c9b2454384da33fa221c06b270d0c8e1a3927c84af0bac12b417781be4d8a028c023075205dc0f285412816150c25684431fe6222c45788910fb20cfc19181fb01b2460c28a8525032e1c9c30486a90cde014416893170b030f4c808872682ef110c2c0832302ed16061c185810cf630d22c0c7eb0885150e1c18543147515f6082806f2395150e22183831fe6221c7f48d57147115063a491fc8887110c002450793f212a42518ac9247a2b3a221c79d0885139e92c9397257913563a08ecb01cd110e1c1838f93e610fc55443898c4e4eda1c1c3a9043a0e0a0bbc53302ee30da1c3c4ad094e28f21c1c023066b0cfc1e8431581b20c52191c6cd0dea16d49eb4315819e12b4918419d887e355c51d402380460e2406f819d005903c622484b501e242740f181e124ea0082188c52b0a6629aa0cec0230f320c440ce800100460e1c1c48733077e211c18a902f09c2067400080050b1e241a18ac847205e5052188c78700450676011819d07122c62108c4a318750676108802307121e1c6228023033a0e2442c42e79fe63d24173419d84220c440ce802320ee074c79388871f8a3f2c011838914590c460118389033a41dc18883058faa085c0ee81910b26221c7e281ef02a2558a173c1dd03de435c18242d793ea46343aa419d833a08460118387071230a20cec023071206740ee8ff3110e3f1488381ef21ae30f20cec02307122a720c0d0f11869008e0c0800100462c920c0c0230a0e310a0a9d0810d9a1bd435140ff8c1615ba01ec91d00022722016c695187d008e06f80231642141c06f8001187e008e0a98023007a2382011c1530b0200b401e80ff0a0e31f45a0818100460844529819d1c563f147f18cb4842315241a2935d042238ac65a421183ae274c4e8852b1e4e221c7e2911303e20544063821081ff2e5c1c180fe830300f40a988e102a6150c1c1803d005a03fc5a08861158d03fe5768001174900f60c080ff00790a8631b86bc807b008c01e854303020e0c58c8549068a4d740eb8981130638ac61e852b1e4e221c7e2911303e2054406386d70423132c2d29089039e0a8409a4181805a23942a1802d07062e0201ec02d007a239407fc39b24c103ee2358f92807b150c1c18b190a860e0c01e802d153a3fcc4438fc510c2283c06781f502a2056c32e403d89aa0e0c58c802d01be13541c1822f0e56008c54e85331fe608447e7888704820d941b391a50d9a3fa4a55865b1fe6221c7e2861f034e074ca4b92c1007a0c5422c8d8c807b0e0c26588610b4615dc16b8b9910022e6a016c02d02a6238401e8383005a160a01ec02d0b02054c61b402d81f6060419182e726ba06440f28549253a41ac1d680f901fe0364037802d068a) (ReplayFast.packedGroup 6 0x144035808d253a058c415906b0a92065c3028109000203d42ca88871fd203e47de4163832e00040b18c0d0a0632ca0b1c1d3032e000420d8be482334fa49764115812a07d403b819700a2000408a843718f90456035819700a20004046929d1c4e289c528841b146620ac028872b1c4e15240cb8001022a181452441158a623f3c07cc6cd2071025607c800100a2065c03b835903ea0144715819700a20644000808d26ba4a74035906b088a03640b880e500d202543ea80f50b2622443ec811481f30004028819700ee0d6451640af9962302c20d8cbc811b00040cb8c2900ef065c0008981015e023403b819700a206442c584d90a8e054c0e684c30aee0fa4279818b0dca1012057c0f903a63c9c4368886811b01440cb808d015e08a429e85a10a6222044438fc52052054482e800120721b349be8c42815f02bc0cb849481f3065c0468228815f01dc3cc8197000202340288191015d03d6a419486811b014403b8197011a03d40c8821725aa4014000826f130210ca07ac051011a01dc6f0903d099e0d1470583fc811b014410b8077032e02343a78e7d00de064496a853d200a0d442a780f5114e05440b681bd004203b4028821700ee07740cb800107fa04c424c80c703e63f1444385910a6230e2046c08d01f201dc1a8811881eb085c07a80b28233014473e819703a60e2c0b181191c16110a08cc54900de085c0c8858b01ea40340e58cf101661c542db81b481f302340cb860c811b065c0288001060901de04681dd032e01440c8800107f61c2407c80770f0e04640ec815105ce07bc45e8fc5110e165492684a31951076603b81d90c0a074a0ecc19701f21c2403b811906a20e3402885490322162c000852b0236302c60684ad26fa1b3468d92f308463b4208cc1970002289c528811b0da6074a03bc0f90e1207740cb8001290216544438fc50f0e423c0008197290216544438fe900a208a408c834d00ee302c65e811b201e402c0e94077800252042ca8887111243ec7f480772016403c6508bd70a62245430a8865084101de2ca88871f8a07740f7888921f63fa400087d503a6058c6068c031776403c30a807723dd04660cb8595111243ec4438fe900a215240c8858b0002073c0348119102e0fdca4b86cd201e3284298841d07be245208cc595110e3f140ee819703de222487d805100021f540e98163181a300c9be835b09c6448207cc05103ba38ac24381f100a20644072809500d20d1496f873525ba1e1c3848e2b0a92065c00081d30a563c9c44887d90766223c21e80d901f2137c402842b06b6076452884ad023107c60288e2b03ba121c02881910e1238ac1a2854906a2162c072873529b20a4437986e7032e0004a4087d50b22221c7e281dd0b1a07c406383b30f6e0b1c3c284d319a90a4607283450a920c9c393829105ad0fee046819707f607d425d94e1092912ee00094810b2a221c7e28495280e417224ac00117ca046c0e943fb811a0fec0fa448782a20b9a21ec58b26be15f45f782150ace212a1fdc05120ee065c00081d31e4e221c7e28fcb14590e3e121823d063d0b9e0f7924103a50b5e1a2854901ca0c9c190803b014a004c17484dd0e0e3f0a057c0af188507d60cb952a811b01444ec8197000226040fa800100a2065c16b87d103c207340c88217200a42240468549188a00141738c390e46162c8958c3b266e1104262843d204210e428b840103c20fac8ca42e7832e00046228051042e163c4428ffb090e1f441ca855b0ace15b410080f1187507360008982811b152410b81912366073404682e7267607843e842e7803e0f64970817e85af260ca7b41f580a2065c2c6868c83b70f2cab741858952061444041978f4e065a0d3c3a90fd9065e1d480511fa205440cb92c703aa00147e3924c8347001c00986d4833b1a6c77140f58322162c0f09143041a0b8c07a85b30d8e15fa0cbc0511fa223ac01c8219032e0ea4932928111ce15f20cbd51f00a1054e385912e80a300040288153032e3fcc4438fc500f2056424a8a2c832f00040288a9c82a7054c028c79300a1060e1e7829c80a31e740c18ff300a205640cb88871f8a01e424a8a3880a3065c0288bf0832f1e9c0c18ff3110e3fa403c819d0009060e0c18797000a060c3c68079071d062626c8f8c83071e7455481890306106c9eb853b087e1e9c03c8add0a0e16544438fe91f7a1b3406788cd1df9060e03c89f28237058c9224079832e01e4028818317f60004384811b1fe64aec442888710ce3f1461481e50f0e40ec621866f23ba17e483686cd187a153426c857709e6427461c93431875065e02880790c19060e0cb87990305065e0cb818300a200040d181a703b614cc25d8c43244e1c0c61e41db832e13d20d3c051032e18320d1c0010c1a13d495d8c28832f060c10e83a901e6449426584d4831301445474183823614cc03c858d00023fcc44388891f8a1fa425d800501e6054c0ac92bb185219d40c181a300d207bc0fa90bf0a9a031c46f94490269054e028860c823713d403cc79d043a565c03c805124d607547f988871f8a41b44b18be300da377c9eb4079843a565c028821d224a0ea407984d509322aa454d88f7151e466403693d680a3046c03c80510b1a19d428a81830a4a0b9c0a981970cea145401183ad281601ac0c441978002)) (q (ReplayFast.packedGroup 6 0x14f402886d301c614c407a8887249a1e9c5d440f59f8a3fa4814904b201d012e3c987a70095038e9be81ed10b902be028887314ed02ae3238696809701dc4618577072202ac02581d7015e325c64a89bf1382291c33086791802226455c834b0ea2088c3418e5529662232057c0770156012c1c880af01c603e436980f481f315dc3a88399069614ec27089f114ba27bc6138223056a1a0c12b8f5f111a1afc0b6893a81eb0c3ca3688d3205e163c62840e380ee02bc07186d3104d038e0718cdf02b62b7c61384a71e01038e071887315b9038ea36896511a64f9c56540af9c561bd4670886109e60544565853110b9012e0288bb5172e2edc50a894528da25944698a85205e012c2c78bac81570e4407a80af21e201dc055834b01c618140a895a9072a4bac51540e38302001487881d70e56355c80488d3072a40bc97583870b2902ae87881d701c602ac302815103de3f143fd888711aa3fcc6ab8ab681c72ad444c8bfc815743c40eb80ab01c6163c4438fc51fd2444c6ab8159156d038e44c8aae81572ffc54880ab17e902be03b8051015e28345ca8b93126a355c469902f1fe6163c53c804b172102be07a8077015e014400280e31706163c4438fe901f1038e497804b141502be02880e3015e355c4b286d311a64f9c53d40f580ee38ac37a84f319c2054407a90f110c22adc55a872b06ad03d602880f500a240a47e287fb110e23547f9811928da2a0207acb95172629e45c880ab8e561984299898c80ef1e740124061a826164a012d3d7004a48dc05540258236045c3c987a70156057c637815f020601849eb852b004a164c4428f5910ce00146b98c59134e3fec2a480230f620e949ae833d02e22f2c3fa807701ea0cc401087290e920a8c07e8163059d05c60af8025030a313c9eb852b004a164c4428f5910ce00146b98c5902121c7c44887d903f603647a040ab8156057e3d3815e82c719bc349877320261bfc2c0415f800a10fc0124077867a092c03b80930e2e060a0add0f119950506878879318dd018608d80608207040c08dd3d7004a1df479341038f4e01445c693d70a5600942c988871f8a0c34028843f150101863d393d7004a14ac2c988871f8a04240288fcb0c2100969eb8103246e01840128a2280c31e9c08193d7246e1e74030879327ae040c79388871fd23f14012811b04460d2c0a0897512e2444c0a88f43039216940c79088828300146ab8bf082374f5c08180251e4e221c4358a8e82332ecc2c78baa822f01445b741038f3a00949eb805108fd03d608180f4822b008c9c44101807600e419340eb874a008c19087f3064e0b7416d824b06624a4c0418263072e0b4416485f723fd02ae0288b8c804b1e9c012800501561e7451c40aba7ae00943c9811514750096075833f00c2008c9eb8025284e1e7479388871f8a50f45544025867e0184011942701d6018400293d70f260bac1a881170049025615282c8804b3c9c44487e9110e187c7e288851eb2075c2958001135226b4555815b21a2061c2da916b0202009436883a10d9e00bc0558839104602543d94117a7ae04563658f26809f090c11e804e81d70144075879d171903ae9eb852b00a2164c4438fe90f2600146ab8b8e80c31e9c03040af80a22a0c95d8b7c80c31e4c030409585aa0502030c095015e03ac03093d681d702bc04a93d70a5601445b88b97244e1e745ca40af812a4f5c05790f102362fca071c05108f502be9eb805102362dba04ad3d7012a038c515879d067e008c61b80ad03ae3c9c4428ffb1eb230d4057915481c71e7407193d70a56057c63740e3812a4f5c02890f10e6e3c9c4428ffb01c6284c7538a1081c70cfc11180e301d6221c7f4800521e2014407c40eb867e152415a83d52b0a43c49eb852b00a2164424c81151282250c07590bd026d0456295859121e20144253867081f351b45c640e3800a43c40118051170a0804057c39525d502563ce8094815b01445bf4095a7ae025402885710cf24f5c79388871fd23f140288d5703322ad204acf27110e3fa47e28885105e14ac0288ddf012a045c56f409583ba0cfc398885d248e403c3a981510d9a0b4a046c53d0ef602b495f407782e222aa035c197000203e4622405181f2065c00080510f1e27443cc806a80a302340f28095021201440c88077032e162c2c68001015e038c96e870928960f5c81d823b102d038e057809501f2065c0008cbf03ea41740a883a2815f023404a8109032e163400081190f0e512c08a80af023202340cb858d012a0424a2580d901c504563848114823303e40cb8001196a065c07c8001197e14ac046809500a20c5494e411580463a3a07cc051022a03e4046873f03ca0eb4835957d02310456046805120d6074c04a8f27011a22443ec8051022a065c00082108233014404680f900de4a74415905c822b4a7406c81fa81f302343b8819700d60eb41c9940a81eb101c7304095811a01440cb80011c4e28b2035c09503ea01442a48077032e06442c58001022a01ac63e89d31982303c0f2841b196a168c2bb88c3195a19ec25188170b2a0fdc4428887253a219c7f480d91056120c81c854b1f9101ae08a809503ea01440cb800100d6023494e906b02c620ac07a8cab09461654442888710ce3f14302819700a241ac0008cab253a036408c8ca081eb) (q (ReplayFast.packedGroup 6 0x4fc819864d078a3c7412f80230855061e988842882e31524393413f82e200f41e680230f2604fc0c3807a827f0f343078023034604fc87092511e160f7c005891529624f5c17282011b8104fe1c8803d078a05c4641860f0046095c1de94b1027e4ff212bcda507b2470417e82fb1e42377209fc00f052e098c011838d0aee230c29d91a11ea604fc7c4851d07021c9c790825c83471e4c0b8803d079a008c21981878aee14ec12b8f1c82e3489432691730cda1e4c461839106c2470403dd3d70866008c06f818705222c3a01ec46f08b600f432683791f560d9c8b990330a1e1c9c28c851d1f3900f6011920908da119c1e6803d22e640cc03d8e371c2638e471981711bfe3ba417c82a882e3184c1548e3a80f700f43368023078a0f3464188c3256e4d440be930f028631342a4826b03a20474164403d80464824236846708de0f34641860f0b52191c3248391007a1f4c38b94b12a1a068c6838d271a4634bc695803500f500f6007864908de0f340118391071a33ec0b8803f0eaa4b0c7ce803d1f1105c6011920908da24549eb84371f3a0d8c218843d00ee05c221ec023160510de690911919dd10ce03b80ca8553175c01a827d0822203c2e641a3801e00fc2bb838d027e4b0c05d81a284bb003c011838d1b4a4b9412e883b1a2610cc1548d0688673394671442b9c9a0b2a211d17d0dd910867a78e9d055a47e220ec2f71ca1106e20d8e9d05de37a220dcd89055a0bbc6d14405880a3d3a1fecf4f1d6e0bbc1fe4407804636ba202ceb705e23bb2191c6bf05720c8a1fecd891bd90fee1e68e3c87ef0bf49ad43e585f60bfc70443df80463c2c347925087bb3a6476d8f8f1dc90f6e8a1857c87b3497473a421b869a086a1ebcf27209e14ba1c6c38d034226021d1c71b1d0d0e36000890c8637090411e9258834306841e682411c7a16f40d083cb0b5e1e7411e823f0cda1ad414b85431291086e31b8296834306842de8241047a16bc67492568343090411e925924ae11b44af875f1af650ec0fd8e0a820b15649464081801e0904915407da57209440208f82802b0054040803d039101be03b8b02807b003c00881a2804b0a6ca5c8294803f21d4418911f04a9005e2a88e7b05ee4d6a007c01700de12d42e1800f003e07b43a0401b82ba068200bc3a30f4e003c00d80d700de0f7426d801f002e086c08283a900fa339c9448025267e16ec2d6866d07ed009610d806f020a0ea400b801f0036003c03e8ce7230614540f2803d07b216b412c802502f625442ac831a804b16b40078259002e007c00d807d19ce1e9c3ce821b00de04141d491830a2a41643a0849907b60f7424b866f07b20e3418584f927ae2664012891f100624821c6c7a70b7616b400b801f0036003c03e8ce70f3a19b4011821b01ae0f64421928a80fb1e9c2dd85ad07ae003c00d80d700f9086e007801b01ae086c03e87a70b7616b41eb421b8f4e00f42dd85ad071a086c1ebc79d0cd90e3600d800f0b76556401e85ad04b209543fa87a90459086e007801b01ae4af406f822d1b1901f600785ad1f060abc0118258807b0e8c3d483a30f3a0e8c3d383a3007a0f5c00785bb0b5a19b403e802304b2363203ec00f0b5a4af403e8258807b003c00f801b002e0e3410d821900790e361c6879d07bd0e361ef822707ae003c2dd85ad00fa09641c6866d295a0f9495e407d87b2003c00f801b002e38b44cc807700f90fde1e692bc87bf08c41eb806f07b20f74441403d807a014403e43d7801e006c06b43a3801e007c00d80171306000403e43a19cd239d417b8ddc871b01bc2598689091d0e1e08f80b5231e48b4192435b88963dac23843598de63f9c19343579d26433219fc3430c6218ca198c4a1019b03341e1431586861602187d191204107fe15181fe861b253c0008908860b034c2269022833b067476f8ee50d3a3b9a0cec19d0d421a7c775419d833a3b82173d5371f390b6e2bc84d924b2495c68e80d30ebe1d6422d849b2aad0b5e17a8e1685ab221caad8b3285230a4458a42d39906176499a42919e4e3d1c3958fbd1d4e1b64588426fa57a3ebc92b40af861602ba12bd0e11b3908ee299853114cd08a646185f28423000c587420f8ebe0c7a100c15d14c5046608c8b2683f715dc37041f5991e337439b8bb1073a33649cd8777298633320f9c3e909d507c637a92c083db03dc10741d9800a129c58d41cd88921eea0dec629296906d658a80511845025e315829d1ad6025a0ccc9ff00a228d20cbc6d902ba3cda0c5cc6700962c920c3cb13004a30820c2c6a11da50606043942282e31e4c1454163864e051c18f415f82be148c203888e82bf3d1424b856b0fed054e2a2815282b7032c1e8415987522ac402585f4828301dc001411b80a2000a08cc39d15c1045e2d582e482072f1c03b8af081fb12842568a0281f34a9c7c392a4815b0c9c0568320815f0c2481c40ad86122a9a03fc64724ad012e3c987a7015e30d405780ad009601dc03f860509e60544366911322a21fec44388d5249a3ef464a407f8a7630dc0eb872b000a30ac926879500fe14c44438c2d031218fc7e740f59c2a0bbc70b40af815e050405640af815a012c03b853b21de075c08480510da6038c07a85010a621ffc44381f9249a03643c98cc922d22952056c0ad00a22e3402580af00ee) (ReplayFast.packedGroup 6 0x99c033857901a6078ca4582bf0e663b322bcc4cb047a099c34082d501e60a7c033842b054e0b241ca8579026e020c1068a8d1eba216a2bcc21f16322c849308b2685ab132c079829f047a07941d685a50965015e02b848284cf132c079829f047a15e4041821d04ce0b5409a8285112d0b56079823d09960a7c2bc8083043a099c10f821701a610ac33a4083899604dc069808284cf132c11e80f3053e15e403382670b02034c041821f042e2c84150865b08da496c16a4581899603cc14f857904ce019c09a81372656027404c821f0d7a196c59082d584762c942c9947705a90a7e020803b0269099e0288001099603cc0338267089a034c7a68135026e0a7c9958285043e1af465d8cb918ee196c331872b03ba1d4c9c288c9072a4de22bcd2cb04aa177c35e4267899608f40798083043e01440164083915a3aba033c4cb01e615e403386870d7a26744ad406781aa034c237845b0d5e08f42f2866302ea4b2c21580f30b02099c3c080f3099608f42a780130106019c8df8eae84cf03cc265823d0b160a1409c82050f02153c2b7826709ba11fa2c0d15d096515e607984cb026a00ec9958687130a1af414292ca8aeb02747b145718002014465c45558c4a4e922a9d0e108e1153e2c587dd0a8708f401084830a8515362b485590082150e02484728a83172c20885ef28c114be35982cc8a0f04dc99281348a073c9c36c93ba89f309d474844f58a761bd419080af064d13ae2b385610ada02dc96184e18352072226dc87901ae0b0c05c837c89ab0cac267c4450e4d0e762df80b924ad0b862ba876e846b288458741ffa5e64f5a0fbc73f0af61dbc23c8f6527d9039e06a80e683eb287402889fa83bf05341b9884105c106ce5fb8e66832f194c03640258f5200540128adb19ba336c5b08c9100064744a35889f113a234a012c197004a077c9eb87a90006075c67081510366323c64690071aad06ce0fb87a9002a0e747db8ad9036607d20efc1f70f5200540ef81f523a207fc1ce8d950eee2b5c337855283ff075c6468ab31aae234c3fc90ae83bf075c46d8fc51fd242bc56c8d5715ad065e01287a916ba2cb411a8197073a4e6c3bb94c3169d065e3d48b2d03be0e7400a910914d900960ff87a7099e065c01293d6832f1ea45af8b5d0cc22d84395801514da065c1c18b0e899f07fc3d48ae883ff1ea45c483830005003e00781fe812f003c04b415f801e057a0d3c00f034d03ae00780ea811b003c04640f1801e03c21c4c00f07110c560078314897f003c3e044bb801e1c12259c00f0fed0fce00783f2838f003c0e340b3801e02ca158c00f0561126e007882a8493003c1244497801e19ea24ac00f1075123e007865c890f003c3214483801e42f223fc00f233d11ee0078640888b003c826443f801e4a4221bc00f202d02160078084872f003c1cb4433801e1bda215c00f22b10f7e00794f68607003c18143d9801e47621eac00f1d010f1600795408733003c33f4379801e52ba1aac00f275d0d3e0079072868f003c9de4319801e0c62195c00f20210c8e00792d885a7003c97342c3801e3e22073c00f01cd0ad600786508517003c3154229801e4402111c00f2025074600790888343003c375418f801e428a0c0c00f117105d6007908682b3003c81f40ad801e3d4a044c00f111d01ee0078f2c80db003c2e24021801e0082012c00f00d900563d38089068e088c00a881b07a2003c0448099044615540c783470a920604a998025217a0f549f840158f3a003c00a8089013254cc1a38da9044615242aa87930302063ca1390bd00f605cc9f840158f4e003c1758089068e088c3ce8015013236a4a9980ad007a0e442d28159064642f40c7855482b305640c78c4c82b3003c01090bd269502b6044834704460f4417585490049028e9ad930905e239ea012c00f01120d1c1118015013236a401295330146063c16190bd0d7d02261a5879d01122bc40ac8793015a38ac14540ad82b2003c02587a702ea02b41118683284e056e01e8d8c82b305643c9822303a201dc0ad4159874a05620bac1a102ea1cd20acc7a901120562056c53d04461dd41ea8175015a1bec12a41d181122bc20d6c5af27dd02261a5826d044606b41e880890eea0f5412a85df03a23b4c7488277097d059e007816683a306b4044826d04461dd41ea82550b4e177c988887e8113088c0d683d10f4e074492b92bd017255642d485b10172090413682b7085218f499a908b011209720e8c7a70f3a320c111826d0a920ad4135842920660b4c2ec825f0c7a16f432681d1059a367c19541ad801e09b430c81ad25e210a43ce822300460e341c880150a920194135870b06aa16943418399102e063c32241ad801e008c111826d0c321e9c1c6879d007a00541c887930e2e06b47a19497031e01ec85e8378835b003c11187170f2609b430c80230f4e0e343ce803d002a4c5c68883c509b24b041148683073205b41a782af010206b21e2c79d07221e9c01e826d0c32008c03d83790e0247021bcc2af06c24702197c1411605046608c8b168657063c0f642a982f205f4023922e8523037c3b387ac84bb148c28a912684af0bac00142019d560cac1978a9c8347174c64e8ca7093a32da07ac1a3127a03d20d1cdcf1ba20bb46e5407180e22bc209fcb1906562bc201ec3cd007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1314076812b11164bcc4578b4d29962d62030c01b0e1208f407983b30d163cbc02b80f100f20484a5282bb0d22276406c80510b1a19bc09980830a2a06d47f382c704b204ac386830919c23ee4393831102ce182403041b586863ff4870817925824bcc58f413382660a9a0d3c0d301aa3ea4099c1e5096504ae11e85e90e361c5c111829b00760962090cf83252a120a078c01b0e7215ec348823d01e21dbc2f48355058e096472c86c50fca3e0c74b80c281e3006c2bd83b301e63cbc11e807b09ba1d7c38680f124a20a7c22988ce81e3006c39c857b076603cc797823d0b16092c1f9958305aa4a5401040e780360ecc079823d0fca11c423c812d0569036600d83b301e615e2059c4c90ae601aa041c0f30022034c0f1948b057e022203cc5e51f1501ae23a84730bca112c336401b847a006c10e83a9034e039c300401b80f2010401d801b043e1324099401b8242015c133807900924b840208447008a002c2bd823d0166006c0118767023611d423c8499088200140358083169e2d1c0788a6d161e0fe41968481285a21ba041c11b01da224442483bf0106299c4318b088107046c442889110ce21249a18677036901ae0f08b3b166e2cd409591b525ed006e11e80790016011402b80b30242099c0248041088e001400d800100d6068c5608cbb193a329c33b80830a6a2f4a041c0010496095c604401b96320e24304805704ce01e40248041088e4b840908045000a0c540b3823d001602cc11a808300361bbc18288851122219c7fd884901b21454292872706520c041e083950e66079493840d99636185457b8b0107f219dc8a38789255a03648c28af281671524059401b87be111c0b382e114e629a4535867700350f7e584861515dd0b8617088911092218a041c0490082111c02b800502ce25a412583df161a29ac041886287bf059c97b88911092006c0da8677077f29a44318b0a836b06d44318a7280374bdc44487e9110e187c44288670af61a9c32d8479108611043b786cd29ce139400d940914cd006e9a1841714d2006c585423580ae099c03c804925c215ec0228005071201042238121062a059c5aa8b4701e218543538afb0cb625a4125884314da08d4587876f065a1c6c703438980ae099c03c80490082111c9708121008a001418a8167001608f4133857b000a4b8422386ab0d52196c07888430ede1b34377871901660e2433b8b0b14d23fe45a64389836a29cc7fc8b5a862b059c01688b3205e4bdc2c78b44860b059c11e824b07be0b8453592f714d90b860b380ed02ce2d3c5a38afb01e214d20b3c167169e12745a34167894e12845a141258d563a0c2c8412180ae099c03c804925c20104223803b00160024003857b047a1314266854d02ce153c21c865b0bca110430486270c7601ec12985d5024a1ccc090412580d600b2090c00502420efc4228847115e40bc35286ab01e23c9c2508b4c81e32d8433b8b4e80f3015c1338079098a151409286ef01e23d7404e834320c103c626281250dde08f4078927325950496870812504a10b7e34b819c84cf13f43d64121800a2ca459d8b41266e2cda076c23b0b21020e11d948e80f3020c133857b047a01e407882511ffa03b422680d308f103b60768969024108367548eed055a36c2102ce9d1d6e0ab46d1412188561342076c57b01d903c62bd80230dde03b63b790fd020a210c090812d01a610ac106407980ae020c13392e1047a1794332875f0eb2494412a844506860814078845b089a114c03c8021087e03b409a4079847a015c92885e504aa19942228343040a03c4226845308b60f7c16f832b099e0b842948f51047a10ac2f2825508f60e5403c887b005901e60168079163107861d3806b195d03c62bd858b01e215bc0f181e10041081628684dd09a903c61a183df0cca15ec2c592d1064203c42b7850f062a51c2078c0ed002600442b381e5054e0ba42d980f1040a4a52078c0f10d2e4a5a133c57b043e13242cf8515200a099c2f2875904aa0b8468c854e85c314542b588a084cf087c264857b0b3e145406f823d08ea11c408282e10ad6396492a830b041a450c07684828107015c2c58f6309b223fc2bb87ad010611340f1856f0eb2099c182408380ae3d8c47f88570f5a17ac11e858b0856020c8708f5d101202bc1c483330fd601ec332840900cd099e26c8451267e117c42b823d21c23d741c487ea810708f47b1857704924382033c445102d015e07984cb00ae19a4033813527b2214c8708f5d0fd615d2033c057047a132c33480f3053e019c04185eb04ce1cec114862526ea1092133c05701064384265866901e60a7c0338459047a0c14215857b0a9e1fac2018f628107132c02b866901e60a7c033823d060a10ac0418129042e1e7c2bd87a108e2041422582670ede134633a838a84cf08f472c8313086618942aa842480cf15ec7ae82550dba04149b5405781e6132c11e8067043a22b409b813900ae020a033c26700ce014407984d1057e15e636f802c89a3019c265823d00a203cc133829f05aa10ac268802c8107132c079829f047a020c1068f5d2596216a268c0f30996087c2688fd30ae608343578f631e65019e592806704ce132c079829f047a0aec16a842b058a12cc044855b0ad6098c7ae92cb08e10b5606981e32915019e07982d50726) (ReplayFast.packedGroup 6 0xfec29482db24b211bc233822708da4ccc98793f70a69089e11393cc866b14a4ab742e7864e135c21e42db8a9615042948d1b24b234741fd8335078e0c7c16d87970f42034c331836b05cd0b6e2a08335078e0c7c29492591a3634741fd82db06d70db41b58f9c85b700542949259007e0cd41e3924307f6150416d860f10e90cd62a085390a520cd2173c2d505cd153634f8ed68a7314a492c8015007e0f3c92183fb0a5214e492c4541802a14a41fd85410a970fec294925908de14d22a0d25902fa14e623692c08a6b4964aab925927ae11b497945298f3a0fec1e585258f4e00f21fdc3fb24ad140e04f83f489ab053417440fd89aa03f42528b4e89fb137c0a2881e89cb139424e84a71831139660a84a11821135607e8a0489a31e74912414182822bba00fc2a70b5216e400f44cfaa2a15ba01ac03504fa10aa266c0d708de02dc05d84978eb2142a128c5e5008a095208bc25104a6002c08b41c9806e00fc0e4448f909e52da240c0b9035103b60768bec88f701f492c4003922e000c5834441922e2f9221ec9170f4e2f9221bd1290a720cc21bcc38f06f104362e0810c88571a7c2a04425a78e2e32099c1650265106e1c784ce801f0904007440383b638ca1fec09b27c9013e027838c85671b2415941978482065a1c7c38f07190fe612186c500d90e5e08a839687bf147424b43dd8686123a1ebc4df264d0c3e004830e878305ec192430f801a002c18743bf9f0648b492b43bb854600821dbcb4b000232821c4cf83274249621abcb4d093e2d121aac30927410d1e06f84d71a0205f40a392aa85670dd4305408180aa0202086c22307a5036606c8d71021a355206cc0d905650cc62248667068d0c160a68320834349540118c5f0f8a438401d8305034209b46fd83550d3218dc1c441a18342008c1db91eb060a0d5c3e290e101ce4954177833104da3adc75983550d3218dc4388eb486630cc41dbc02321c2495448a433183420c1462f803b23d60cc46bc43899bf235644388df483430c141ab832918be00ec0118e590f8a039c92a823d0ed60e247b283fd0cae06821c4c3b70eda1d743b5830506ae008c72c92551eca0ca407383fd07120d942b78d3705de33d21dbc76d0ed60c141ab83290046438472c80e724aa22541fe80c308f10e2669a82ef19e50c161c483570652317c01d87c51ece49540738c5f001238fc32d835706520aec3e28287060a1d8c6ec83928713196c1ab80231cb2039c92a8f6508350d5e1c4835687530f746ba43a19bea379c7c78df8873f34a4695856e87130f2c1ab83cd1c650d5e3b18392834306f40d04331a4aa008c870833106ab1dac01183518c1e2454a5843318f4e21620f9c1e50715065e2fb819682cb0a34722408583e605940428494865b30fc0288b1885db0bb417d8eba862b0c5417d82ed1a710c5668782f11a110c460eb889901cd0c161828ec71d6e0bbc6fd430585c20bcc1778dfd0d3637e2179cec50d363b22170ceb90d363ad20c6c70903190b5e1a6817085ab1b243a542b5836e08ca087ce6725c62312086c10d1aa5036608780d88567235c6e2429187420a446f782f51bfd0a46179932084ff252c77b8dda84cf39c413f8e6a8477394416b8e42846b00040e98cae83ef118c7dd41e181be4c720bac175299907660008b1c83ab075465384a51499075625684a1149506d6073923703a506260d1800102cd059637284f28227044c1a883b70715053e17e82b2827f1ad4148413380763f9c12c4113800206d459281e10f1e0eec0998001036a2c940f087090e8a037c1db802d1216039c002813f072a1e14a6e866f163a12842ca8885110e2244433861f1092559c578834d02262c7c7ef85030db249fc2a5872f0e5a197c2728165029d044e06f83b7005a008c1c68437022504fe00283bb000206d459281e10e8a037c1db802d01ce0764578813f2ace400c19887fd163e2c740ea818883b3000406f83b7005a06d459283bb026607841a681d92b3e2c7a0ecc70901be0edc0168023071a0634089c0050e1200047dc8b1b03b214c42c7888921f653740898b1c83c3037c1db802d00022c9c47a9260836b037c1db802d00021e1c59388f5224504ce0998001163e1f5c00080e707ae298a099c3bb0fae04cc46e80e7065a0d5c470413391ba039c196927902a204cc1ca8023071a03c421b9496829f4d0c1cf84808267039c299832d249504860b6802081e31c248f040e781ce1e740118bf10f4e1e74002866103b600f438740e781e2039a085c14f004103c6000843c81db014458140e780462f9206ccdc5021636aa030c06100361a441d980f300ae08f42c580d90bca01e495c82c702b209542bd83f309ba001cac18dac81b303b40308f5d00361a2c1d980f301b208f4078812101a60354259855b0ad6039a090cf5d00360ecc0798f2f13b2014402b8f8308ea030c1538499098a039c0049299047615ec12a817b0b2217a444392f31fd22d5c5ac946d165503c607680611eba006c1d980f31e5e1a2c4ec80d900a216343378057047a1d14ac58e970cea069c0078f650a2a07dc23a804525e6082424c8b5713862d62076c0830035018600d806101071e1c1c9406180ae001411e80f300360ecc3458f2f00ae03c403c8121294a0aec34889d901b201443378061008a012414f89150932)) (q (ReplayFast.packedGroup 6 0xbd470e8cf719f219f470d86a107dd0bd63b4827f0ece008c87092070b4e16a487f87990ece04fc3e787870d2d0aae721841d1ba109fe08b876301ce0aac17a80270172463c916827e85eb0aac06281170eb61da40118027048a0d847d48cf90186108a155c13f0ec61d9c08b82ab05ea009c011942521c2039c1228e311c8238ec71b82f11c6605941418d5d1f1e388a17ac7671b190aae6c680e7004e09146e68e4105ee38c2122c361080d03163ce81170556039c12287670ec603141c583611c5d093e04c824f05ad0bb61b1838a81cb039c3b387630f3a0e2c07282ed0a963a2211dc02303ca54143709238822f045c3ce87670ed21d8c07380231cbe340c70f82ff05ea375c723823b1b261c040a3838b09da506a11dc79d09f1051e01187010dc23e5a08bc7670ed21d8c09f802321c2045c1368e5d1cb60c440a38e4f051a0a0c71483851abd051e72f802321c2039c17e82f11bae391c02281471029068e60d87ef1c09045e01181170345053e0a78e5e834744343b387630b46039a0aec11314be05742b14061876603cc1c1806103464a22030c0610686008c1d987870f1e1a2c24388750b5619b492b92bd0172446a030c23d04960f540304173836e04da090c1730241004e008801329f5038642f8174801f038425c800e827f08ec09f879907250b8e1719308832b05142b7413f847604fc1c54169832a064477a413f8476037c20187ad0eb61da409f87230e2e05a4073843123820c541b08363055e039c17180230eaa1c042a0cf9325c10c56073831506c2150468682fb1a9d150668382fb05563452218c23b02d21c5c3918403027e10c41b093088863470407344038f0e08ec1c94169847605a4073802320f20e4c7c08259240e06843b3800904e638fc1fbc5bb1be109ce0d083f701cd08ee0b480e700460f2c3ce839104e608ec1b083371f02481c0d083f78b6a3d3a19bc79d07220d8429442e387ee154211dc717079a039c11d8f810b76100a11dc0e7079608ea139c79d07961ad401e41698e4605a211dc3cd240208ec073416981ce176c2ef80230b5605a479091c082d316ac2ef85db0046039c21882e305ca05a42ec8361055e052c390863104e64ad40e7427381ce10c41b082730f3a0804984427381ce10c41b080230a820e4a0b4c5df0bb2039c2ed843106c24c3c157402b9d9e00ac76c8df325e6067c17e81690fbe0cda130c43d0009075601181e5075a0454007837c80a703f400081d4806710440ce86a105820aec6fd8dc71ce63a64019827300a617c4409826084cf0a04133454b85f60bc42a545bb8b760bf41778eba8b7737fc1788dee8b6b083417e85af9b1237a22d6d0e11dba393415c8ee90f4637221d0c5ad05ee0e846ac45ad9d663a346b48f8f1d69168e7768dfb05ee3ada2d0c283022d0e1620b838487cb067400243c1897205e21bfcbd300022bea072c73f01ce008c69f8d3d1cfe1d8c3b48f0507ca0bd47798361028e0d8c1bf8f93256e07ec7ca401d868a03949958326801b0d14121800d003a0f022cac6490e95019e37a838d0dca1bc4033840900d9164e75e82f11d610ede11e824124ad093e38a91b6844b0a1498841a7844a12741db41a38f22164c38494dd075e008ca0580dd0f1e1d1408a81a32b16003c12780230e123a3c8c185230a361e44a25958b03ca16a4a0587450b12069c95e81f727723b441acc1890009068e3c885930e1253741d7802328160374379878f046208bc1a28fa506b23f9c2ee862f0bb206dc95e812d1ada3b3c76881a30312104c45b45938a2a152433a822e8b1f07f418e843c8b031cfca8a45798eae1d2a245c877091505d612082a502e903fe06180fe8a033d7423a44ff863e10f227cc361071511f606f8393071608c422a933e8197032c529800114110e162f8861c8623172c2e485c71e3d07f640c93a683f335b427c8ebc83333b3c6b68ed31f1e3a4203fc65300fd032e0fc80cb01be27fc0cc8a0b062227ca0fcc57903f214241c28a3883f3039c4ff872b0196238c519853d00a2282c0eb81fd0ffe221c46d85930b2a140427f853103f2464c517847d0cde514c518457981be15e40cc8a0a8af328ac06590f113fd032e06f8771019628122bac08700411466152806c8a2f346c01190e0826710ec87081328a1b0a1c4ad4133826610ee0118d1a8267146428681330a1a145c21d863b1fa915569eb8abf000229aa1d8c3b10035061e0c3828088571364ac187970c1500be35c86b50d5e00bc7688ed708563b4a23dc2eb08f60d246da82fd1b15154e2a68ed08a9f0b9c0b181471a0210f22a5d2011ced14e612c833b04a914760a6814506410c1616180bd06460c140f543fb9a8e35147b543c78a2e0daa1b6c3251d0e10f219cc5190a3a0daa19ad2510aa507263d381c885b709a4303428185020ce20e4c3fb0a52072492c84671da20ef40028717044f153476941c987f614a468d82db1a3a089c0e487a724b20cd41b684cd0bb20f24987866b01ae02dc23780bb078e0c9c0db81830b4e13868f1887920a10f1e5fd926d27390db692c846f007e14d20e4c227066a0fec29492590f4e0b6c68d8d1d039213342949259044e0cd41fd82db1a363474335846f06da4b0c05d84e086db0f443c083a52739089e2948e3505b6089c116436b88de142c3ac8f9c844f) (q (ReplayFast.packedGroup 6 0xce00b8e350046005c08092571a3a346c081837506e603ec33e87a70e2e005c768925701720f3c76980c7231e06a46b68183087210641338bdb1d9e172c01940c7802e3b4c76883cf018e1ea400a821d025235b40c184390832099c5ed8af517b22a2c5b58f570a66067ca234103802e040492b80b91a3634741e780231f46446ca8a81df0cfa1c5c3d383e48203008c00b875f0bc211bc23684670202347468d81031f3a142c1ad8797271d040e7d581c9077a0f2410182ce8203040406281e503910406011875f0792005ca8780c98f4e45ca011c023002e032426c857701ea0f24081858b043a040492c846d2aae00fc961903123c615b48bb41018046040406441038192008c0e48101a5820314326857709b2005c236845708be34742b7875906ea1b2421593f280df01bc5f640e789ca0982064c0c90046005c3ce87a7000a183c07380f5079e04040e49259043a4c3c9fb832705c904063ce80230f4e320c3c9864d018a0acc81980171a363474769909d1eaa07dc2a940f5802e38d2073c0171c6a008c06487a9079e1e4c073801708de0f3c75e879d08d2496432680cb1da61e9c307817d248604041ee80f481931ea4011801701921d9423784690aee496432680cb1da61e4c3d3834b0c1e3af4412836907a2039c0db829d01eb0a0408140e7802e135c193832e8197535481940c9802e032c92c80c906ea545400c87e68193005c01180c90196347468d81f7213a005c92c864d1a3a346c3c9879d0f4e00149018c831da61a5c2a940cb8046032422d80cb1f5602e41ba850f01ea3e7428f80e681eb146c073c0150352463c0e583cf039d032e233846d0192005c68e81c91a360d6c82f83ab1f3a1d6416a40c9802a005c2ad856b029a03140e49259043213ac19e88ce818b15b42b085670ab60dccac140a3817245ea011c1db004500f617f8df2804f1d14a8a4023802e495c011836906e60dd495e80b91a363474013803f231e005407d92c12485009e00b8d1b1a3a4af401385571f2613ec00b84d7064e1e4c1974027864e005c26b8d1b1a3a15bc00b83d10b322fb4581857700ed008e00b9257257a3ea42dc8824802f009c05180c90a520f2c00b80cb007a0f3409f80c506ca0d9c0ad87550172463c00a8cfb0cfa001467d802302fa0e344c782bb05820a5c09c80850365032601380a30796005c065803d079a032405181a100464384072918f002a4b040be40e5983607ec70240c98342039c3e382450191032e3d380a2804f028c1e580170a4a028c1e583cd01ce009c19b80f4804f039c0d080cb048a009c0a7933c819b00ec92840cb8556032c6ed82ef1c91032e17882fd1b9d032672080c91c65031600b83908147005c1c94083889a141200bc0e5018a1e743b3875b0ed21d8c07380230262045c15780a30106005c0f081b90b1607cc2a0817c81071d8c3b4875b0ece1e74072813f018a04c408b80a326b60abc1c580e700460bb41ae81470aa20bfc0b484f702ba039c17f82af01be39bc27180830ac6044c1d381b5195d020e0e283290046037c41b821723c6020c23e80cb061e046c84e83a716aa0d5c066416981ca1d8c3b381170046031415787690eb61e74098838b06ba0bb41c680df045e08cc2c5811f01760354259414783723e5a051d35b055e039c17180a326120bb40a382fb02bb341c7c9411781ca03143b3876301ce008c0b481a302ba06e408b415d804643840ae41178fde50cc08b84048347008c0b487630ed243843ce838b008a068c11d9425027e1d9c06280e502621d6c8c7814707da04b40948381041a078414d82c509260f920b4c023027e1d8c3b487670f3a031407281310eb605a47b9804107da0814106c0410716008c1c6858b03e602ec91683b1096508163b4879d018a1d6c011838d01be09fc1184169804643841028273041a05942d083a91b36173c1568ea31d163a946b38279070904c6098802320a6039c6778d3105ee52a468b413181ce0abc9ad87550aa20bfc68240e58f3a0314127838b06be1d8c09f802301ca05a4a128131037210bc15d82150f320bcc00242158f0e0314127879d01be0e2c1af8763004604fc3b380e502d204c40d58365284a10bc15c821504620aec1b087ef036e05440738799000a067424c812d05220aec8fc82e105e216b46bb429181ce000412b81b5173a188417882e082d30e2c1af836101ce04c40dc91c08263008c06f822f097205a433a40e58f3a0314127838b06c21d9c3b487630046037c14880e503c206e4098867485230e2c1af836101ce01141488eb71dda06e41788ec68523008c06f83c1045d093e011824f01ce1d8c3b3824507ee0594870813f0f3200142d182911dd23b746bb869b1dde3e3c15d8e9a8523039c15482f705220b82154c0e71bf21a6c6fe829185760e8213fc22f0606273a127c79d0ec6039c1c58361052105a628a82a8826314540b4411788423d3c178820c818b1e741c580c50ece008c08b8d8d21c204c40aed2e102f904c608b813f0ec61d9c13f80c51b1a093c88641178ec6045c013836101ce0a4417a879d0ec6039c01190e11cc604c46e689d500020572098c02321c21d9c08b80c5004e09fc09f831102620b049ec87ce86230264722420581ce083410282f70b5d0bd6acb827e818b1e741c5875b022e0314013813f06ca) (ReplayFast.packedGroup 6 0x5c92a803524b219343af91730d72021427380bf01463814969802d02e648d2051c4f109de028a042c01724aa00d492c864d0ebe45cc35a86b91a3a0c6c04291bb037e13bc23980a300ef15ac38d87110dca1bd424a8ebd087a4c3403b8120837f005c042803524aa4964326875f22e61ad4769871b1d7a06fc053829d05022bd40008bd0814f005c92a80350e36021492c864d0ebe45cc35a8d1b1a3a0c6c01c82a30e221c641118869261a00849ae80a6837f005c01a92550e363af43af808524b219348b986b51da634740be94b126a21c442d981cb039e06fc842840a83970a741408bc0810b1c6c00b80850396073c01a925524b219343af91730d6a3b4c75e828103bd021600b9255006a4964326875f22e61ad435c8d1d063613c421c8085039d077e00b9255006a4964326875f22e61ad43d286cd02a2072c0ad81cf053a0dfc0288fdb15f1073e00b9255006a4964326875f22e61e9415a8e348397005c92a803524b2193468d8d1d0636072c01c809b02f605f40a181530445072e00b9255006a4964326875f22e61abc35a86b90bc2347418d9235087223f415c804708ae11a4077832326f60d3a0e2c0171a3a346c96141ad802e02dc68e8d1b1f3900d63af8017032a00fc92a85e1006a06b48b98f8b08ce347468d8ed108da11bc324835b258602ec0a28021002e346c68e81b90e361c4438c87171d7a21a47698281053a153441a41b5802e346a0cac75f0cc606d40ca41b98392087407a4195802e49542f0845b1a3611bc68e86b5007e1e9c38d81b900da088c36186e5032a05fa0dcc23f105a10a418641b58b62005c2db85b308de116c68d8d1d007e1c443c78077036a15e405d856f028a00820dac01724aa1ad438d930d1d7a16dc2d9871100ee1c643d381b9005a120c0a181b4837316cc3d294b1087a06e406980b518364a740ad41b98b6e04860908200806b005c01f92550bc20904326813f1f5202e43d2846d08ce116c23786b50d5e463c01a85b30f4e1c4438d871900ee4c340108143036a52c421e86db024208bc1008e4a836b137c36b931900e100d67d48241007e0ac400b83f924aa1c6c11186e5087a05fc74281e7069e351c6858d431a9200d469d407784d201da0d9c12d01e9068e09480f4833f005c6e1419785d6204412d4171832621a40e7402d8f4e1e94016815b846203d2016c79902b62c940ad86f50f4a1e9c3c786cd005a2c9c3958fcf0a562c7a0adc7a700021e94196414b868a05c2015c0171a0213fa00fc7a7002e007c06c925700261af415f87a50172446c160899f01e9007e00b92bd002e495c05c8d1b1a3a463c987845506da11941ce878f056615bc1b982e90b720a9a009c723002e188c31686370056256c173854f007e1c4c68e92571a3602e4009817f003e0e3c1e982b08027005c311862d017212fc31b895b05ce00fc1c7854f0042052c21e8d0100260dcc0ad414b81720c7c96080fb06e6007a015c62d0c6e036412a8fd50056011419040d9802e4af2015c62d071e188c31b82551faa0114035802b05ba1462035c0171f0500ae00b802b1faa177c12a8009003e3e0a015c0170bbe4cac31d8f830186525c7b192f3005613742dc82a70012030405f825906421b2406486d70ade01ac2cb8235163d01ae06c8135146500ae00b863b292e3d8c9798ebd0c6e09b4995814b07ee0c840028c1317f201ac60e85310056301c0358c1d0f3a51e460f402b802e00040158d6c8297005c7c1823d065619542ef81972656067c3c9879111760ba40a591b90766068600b822f1c69067e00b86370c76525c7c1823d065619547b192f303421dbc9eb80170bbe067c21d8f83047a0cac32a80c3265a13542b741a1802e3d8c979857b27ae15cc3d6419f847209620c7c1b904650616aa481a8830705e40fd817e82d3030c87087e508f202e49b0415d9e5e08b20adc0fb2581053e117801b0465037e1138ed080d7037c95e879b0ae61e94870806b028f16740a3414d854e4e3c0618fa6828f037c71a413f8bc252ca098c29b04ca0a7412680ad072d046e22587e4822f3ea495e4113851a4ca2081cf35099d04069f680c281d7061476840838eb21d7c19083050106063a063c0410bca1332045c309286501de35a86af275a11fa019c077029a008c0458041048602dc010856d00660d549048a8d0a2621e406380eb03d5031e1ea801a80ef022c011803306aa11bcaab846d0bca005c9eb87cd018e0dac3cb87ab00ed031e2c2858900ef008c019808b018e0d54237955708ce116c0208a8d0a26179400b81010f3a1e9c03c8339000a3e147cf864907f6143c0b3872700ee0a1c16682cb23c60e9401241018116119c22d80230bca161c080947b09221abc1e34101808204748f1811f22d9031e9048a8d0a260d541218fab06ea03ac43b408b8f3a00be00b8023005e031c7ae804908be0c2412187a71f0a183c3248d1d1a36207c0a682e903d20b0c024885719c23d8c045863b05b1032e05e82ce818f008c01780c7061200cc064c01703fd031e2bb86ac805f008c01990e127424ae4928826d007626841a480c70b72183c06587970d7210f414d802f0572036414f89ff00ee095a017c0171db211ec0178ece818f008c941925080674954362830b0ebe530487089148047005c011803324b24af4326875f0191)))) (q (q (ReplayFast.packedGroup 6 0x114c061806a819303243d48024819303241268167008203d411e83ed10ee09fc0568265059103260b3804121c2396491680e51ac603220b3c7a9004a00cc0b780550caa057c126823d088a1d1c19580ad0abe1594125816701ea076c116935d0a9206ac0b883ba835706ec21781ab0c05059e07a81db047a0884012815f00660154126824b02de19540b382c105720f6c92a80ad0e8e0cac288837882cf03d41108025006605bc0af824b04324aa411e82a309650156012823d02be0cec126803302de07740f4816704ce045412582c3056a015432982b0856b10fc043822c80ab057c125823d004a00cc0ee82c3067605bc12682a504c60b4402a82b182620abe19581bd088a0432080c3a5004900ce0af8301061213d40af8309061600cc3d3802500d60dcc080824b049a0c0411e93d7000a090c1fa8f9f0c760f7c222845d0ca60672080cf5d0fc6032200bc0170201037e00b80de81d7005c0754117802e045a156c01709150aae00b85928553005c1db429f802e153214ec0170b1d07e600b81f88523005c1b6407f802e01fa146c01710150a0600b83be84ff005c26d407d802e01f2139c017074509c600b831a84df005c2734269802e09ba133c017251503e600b80f884b7005c4524257802e21fa127c01710f9091600b844e8487005c9794241802e16fa11fc01727d908ee00b87b08473005c79d4235802e502a113c0172125089600b8ece843b005c3b74217802e3b5a107c0171cad081600b8df28403005c68e41ff802e3b320fec01719f907be00b837c83bb005c1bd41c5802e3a420ccc0171cd9065600b8d8e8317005c6d34183802e35b20b7c01706ed059e00b83d082bf005c0af93d70f3a4384012818302de00f40b3416f8f4e05ba0c1c01721c247ac24792f282df005c87093a11f0a28dc979415f82be123c0af90e11eca1f8a0afc01702be00f4870802502cf424c9f6847882bf43849d08914829b005c7c286490c96347468d856e8297005c75e4119802e066207ec0171da500963d3879d004a0014025818a8197005c758404b8cc2029a022c01703fa00d468040258f3a052c3d385e5008a00d400280cb240e33849eb802500962c5c0b78b24804b032c3c980410bca52cc03c803d004a478c16740cb8bca52cc01980cb0f26005c025803d1d9a00946d38eb11d420d4c52040cb802e00cc2f294b3007a3b348c58b16808b00cc0ed80cb008a0012065c0170642438448a81fe808b1794a59814d1f0a192403c823d008a09440af80cb01fa005c07a821d00961794a59803d04a2054403c8c3103ba07bc3fd88d5059651b4142889314b103f600b80790bca52cc7c28649029a094411e804502be032c025803d1d9a1e4c9c140cb802e00f47668ed10712346c68e80f50306032c40f81192292059c93980fc823314843c281188307087420780fc82bf005c68d8d1d007a03d40fb81450196087410c820302f6057cabf40cb807a032ca9b414d8bca52cc03c803301ea481c1c3803d059d052e00b803301ea076c3ce814b24b206e40e4846d08de4c3c10c814d0c1e060c18f8f950a69060e2f08035063a54320a6c0170b1e0654015414b802e00cc0ed879d0c9a4e5c0a5857708d2053401a858f22e5053600b93d7063e3814979414b802e4e5c0608d1d1a36030c326803303b615bc0a5813f0c1e0c7c5fd85948297076c3cb814d005500f61e480f480070814001400d83b600cc107400380061bbc0df866b007a1d640068183007d003600b800d24b100fe00b9258801b000c37781bf08da4b8401f800d071d00fe0df8467007a00143cd80030dde19ac3328445038a00fc0a58201042b08cc07a4201802e0804241403f802e000c0df81c508ce00f4002879b0eb21bbc3918327007e06b401082019002062476841c58cca19ac222846d25c2119c3ac86ef0dae15ec0e287230c4e0c9c03d93f7007e137405d83c4838b15140a58727087210d41a18037030a034c7c841838dae137c1b586d7028a0f5c192403d802e00f2001c0170006001401ec66924ad000e3cd801724b2005c92b8017007a035434c820500060e34335875f0eb2119c2368d1d1a363b441b582010906060c40084d703121c8c9b7403d800615ec0df875f0eb2071400b8e6d007a3b620e2c017038a4962106c01724b2119c92b4003802e08340018261040a496492b84671da2245c60484ad144d083600b800304c2081492c925708ce3b4448b8c09094e128407a8c03180a047c7a04003840a1e1c2c68002840b005c0df857b0ebe06e43ac9259035a463c29a4201802e0f5c0a28e8683f712eca9b41f38bda2c5a031c4090a4e018c30341e1802e4b3c76941df802e09c20e7d35d0ae9072e00b80410582495a0dfc01724ad05fe265823d01aa034c0bf8e2b1ec505fe2468639084e2144a33816b1f21048601d8225050a169c12a40a7802e3b52051c0171db1021600b8ed080ef005c98e8e34806b005c92a803524b219343af91730f4e01da017c017005e03d41e4909280ef005c92a803524b219343af91731a36347418d86b90d6a021420691bb19aa029c27780a308e601dcac140a7802e021420691bb24aa00d492c864d0ebe45cc35a86b91a3a0484388871902e600e40e780a7210a05f4a58817f0b6615fa0b9c0171039048600b84e725a620740db8e34810b) (q (ReplayFast.packedGroup 6 0x1654159810101ce00340ad818f2af2042a02dc01f00b601de35a885280b7007c13888530aca157c2ac8f6b0ad245bc03b8009003203a41cc81371eba00fc151827110a619a42f1855f0aca3d743c784450b2a23bc02d8101100e0fa49694077801a3d7400f803f04e2214c2f185690abe15942ac87a504de040c25f837507be1a1404a810501ce011c39280210286180c4918076803f11ac230846d038e007c0d280971eba076c0df84bf0d0a07220edcf5d08d611b40d284610bce17741f5815d0abe15940df8085048203f401382b308320a4401581830e2a1c9443487be812f071c236846103b616a42f585e70bba0fc404b81bf0d7a0dd415d829104360cfc0be41db803e11ac23681a5038e11840ed81bf03ba12fa0edc46d003e11ac0e3846121c2215c2af8565055218dc1a186bd0c9e106c37a822323a617fc68f401f838e11b4230846b003e08f487085eb1eba076c0f08229015a05642af85650542193c9c781ef8c6e0d0c20d41e18d0a07820f4c02d0835078600f8f5d0c4a118423686bc83bb1a1415041db90ae007e0e3846d08c2007c2f3801f0d860aa40df80b9097e4dd40e4c6230d79071e0da845908d608042b741bd813605720ddc2751d2906e60b981ab887205720cec00d02c20ed40ff4187813e05720c2c44923be05720bdc573256505e6214803c82e31e44030416f801a2a72030c06102bd059e00688371065057e006832c827b00340f940618f1e00143c8813d0066059c0af815d00c21e4434a4061876614c42c888871fd2018480f88ba80c314c42c888911092276433784c7007a018418b83c282af055c0534167800227fc3c8800116421e44384815d09521e3c3db84d30109057e000878716490576494800d187105060068232827f00346214131810a060c2098224825700dc01d80d8823f00342b88b3e823703f40a5825704ee09f40e28121033104560f081c4821f156c0f295828217036435c8cd50f3200fc3c782b301b2041401a802b0e2a1c9435a86b9036a080402381150686036401a81b5040200fc138810b02f615f4279825b021e48d412781f4821700342b685690ab200640854115801a15b42b48559183605e4085c10309710416148871b0539040636486c30521032608f80f4812f03647d481be812b102416d4071801a255202ac00d0a1100f60068070806700341ac4015804617a400a803300d61d7c38b806b1906095400393291eba09ac08c4033804600542f482530dde003401185e9002a0954004825326523d743d687170dce009c13882c711760adc08c4023807e03643af813e802b003492a801506261bd4011806b0ebe45cc03c87ad0e861c5c45d83b301fa09b40128109005e066c04c91bd07fa3d8c11287c9030500be00681a0804b00340ad4023801a00542f4826d04e2008c3b087ad244a1c5c3738771058e029c07e85d1042d008e00680150dea092c18985e904e2008c3d692250e221c5c06e83e30186121c23c8477056e0fd4216829a80471bbc00ad25521c2245492a90e1002a008c2bd8ffd007617a4138875f02361b8c036871b0379008e0068ffd001217a437e8a370b661c1c153812b0f5a0aeca66401580d61d7c1a8400d807a1ea4012800d002a00cc11f816f044e1e740af802f0f4e489430b84790fca3d8c7ae85eb0a721bd442b837900a9005601787a9004a0e9407a811f0252003411e80150bbe4e4c7b4895b050e02541574015805e1e4c3d48025074a03d408f812d0252003411e80151eba059c5468959020a04543d385a70b52071c16f8004802b00bc3d48025074a03d40968129001a010411e8349053604c413187a721c248241618005020a07bc15d819c801b1ea4080809701920034012809701921cfc08a802f002a03643f593f703b6008c18e40c981ea00bc06480d9025a06d404b8025046a1b5c017801503b6008c113823f063e0c7423891bb0bce1f2c9fb81150286054c05640c98192076c01180e7853a00d401540c98192025c09f81db00460c7a064c1b9005d025e01283a50f26009404b80f5005e00540ed8023044e08fc02291c125ca03640be84f121d1025e108802f002a2a3c1308bf31fe6221c7f48d570f3a2fc2039c0e7010900be3d481db005d01be2d4954c805f01bc3ce802f004a032411d83a501ea008c3d3816f002e089ca59860f0c9a0a8c3188319052e098c15c82bb00e64fcc04b8093036e06c4161810a812f193404b84d3186608b204bc15d012d01ce017806f0f3a00941d280c9004605bc3d394b30c6204fc23381ab090a151449293b880df00bc01280c901ea03640da8201037e02e41d282a50046005c11381ab255215bc3a381a9063100be3ce8025005e03d495487a70f26032401e802302de089c0ee85650abe01bc0a580d9027e52cc2f18c83008a480c18f92c101fa061c0a0406f8192008c07a8025007a05bc05c918f063a4b940178793045a0614108818300a22984577807313f900be2a4802520be1e9c06481710356036432680230f3a00bc022866d027e4fec18f806e8357009482f81710a92032405c918f01ae0824011831d25ca01ba0b8c1c9019305c406481ab0f4e3d74268803d0f5200cc0128017044e11e20d5c87702e3032401e87a902e225642d3804109c105c6012803302dd059e3d48f7302bd032601e80c881cb) (ReplayFast.packedGroup 6 0x183c23184c9096a19240378f6b005a0a1c38987211176052416680bd0416036c0f5401d80ee080401f80e904e204d409d80570d6a00747ae804921c20a3c03d8f6300fa40cc32484f509fa07b203ec03f1eba0a3c077807d043e020e030801a80fb00fc7b187ef21c20124100827100fa02bc041407d8a6e030203dc01d00ee015c01f863b1eb9007603b80570d6a03a409d8135007e04c400e815d04be3354059802d0e463d2c1f088bb04a246f4082401d81d201dc098815d00ae1e6c09d825d0c761d7c01f807d04a21e1c00e801b0181017e098815c80af06e403b803f0bca06d4100801308d2015c2b6849680af06e40098077007e015c03c80df0009015e074813b026a06e403b803f00ae080c87080491eba09c403d805f05061d7c182407b807e06e48708f5d06860a6a03bc0e900ee01ec04681b9026a178c15c80bf01de52cc9cb8581036a038400c86d721c10386138881f00320124161408d80ee03a422f84c503c101ee03b86b9039101de0c185d90c9a03a4138807702ba131409a82b9017e4e5c04690330c761114313807b021a094c0ef803c811b004ca6a407781d209c403b81350d6e132400a864d0d6e40cc3ac85d90992117c2bd84990c12196c10081b5044a07dcac18415021e03141b780e1000a07fc0928103028501de2ec80e9017e0b049cb82bd01ee05d40798111010a07fc35a8005093a023403b839b00cd044607480f1824e03d2074c055022207740da8245028e080407a80e90eb207a40fb40e980aa06d40ee811108a61ae40a3824501e200fc2f280f504e201e40168c8302b203a445d40f18c9a02fc16082a7057a03c4016933f0049077602a8245022201ac05f80f50b3a077400a81ef005a0af402a824500d60b0405f8027117507be2bd8581043907760358055048a0ae40e2818302221aec0ee827901f907a6101802483cf130c0ae41938326085a0f0c15d034b060c0d280fc83bb072435c81e102ba060c26586b901fa105c11287a503b9078605380fd0b8e1a6420681c50be2186c44d8f71046e060a0eec0d91eba438414d834103b7050407a41c9802606e2088c183010a04440c541c7800a070e042869d042d04b609681c301ea04a401e895b04ad04b60e180f5025204b43918f5d0371070e07a803d0252093c391814b030609ec0cc41a784ee07120d2c4170449068604280fd082208920c9c69b01f9063e051814b05f606620c4c3ff02b905fe29f815c82c30b0401f407780ee0004572408d96a60004046414f8d7a0b04035400d801a053a0adc00d0881003e006800e82a700341564145801a069a029c00d00a5050e00684e8827300340c44137801a070a085c00d0f7904160069090820700343bc4101801a19d2074c00d040d039e00682308183003411740ad801a08aa04bc00d188902560068c04811b00346564077801a2e6a033c00d1875018e0068ca680b7003465c4047801a2b1a022c00d167d00b600687ac805700345c0401f801a30fa00ccd65053200f2009c00d0f4a00642ad85670ac215b4016801308da117c00f803f0182043c062958303ce056c01781d10732011c082401f8026198c2f1845f005a43847ae863710ae11140f786af0dea088c7b184011f360a1430340138f1e00643d28013107a036426190e10bd601241fa800d01b238ac0a780f4802700643d28461003e00ac02286bd0e2e004a022c00d037e02dc88d81e5034100ae00c804500b600f400f81bf005a00ac1608062805701140168043088600ac1f680f480c7156c2b68043060606fc05b856100fe446c15d81e7058607446b2891b0026019caa9402b801a007c00c878f08c201140168063037e02dc3d286bd00ee0514a9b81d106e604e498e8717005501de0df807706e6041203bc00d02c207fa031c00d037e15ac2b085670ab601da02dc045003e06fc07a806300b501de79a83b480c704a415d86b10531016e23082a0808b006405b90b6803f006405b804301ae00347ae90e1003202dc2308043005a1e3c2b6855b0f4a0a8434080451f520b040f382c31d5e053c181801f238e3d8a022c00d1eba43843c787a51c7a04a40bf814e805b0aa42368270803f064c0464019803e016c016845f0bc6198c35a82710032438442b834303de1bd41118f6303d202747cd401980b600b4334801f00ee00fc00c843d0f1e0acc0228273069a018c60d939680c71e9402d802d0bc6198c334801f04e201dc01f8019087a1e3c159804504e60d3439284450d6a06d422f82010d5e11a419880ad06e2018c04a814302a6208414c82d1230203cc017409580ee0acc139804704e20eea00cc01906ea025200cd39700321f9c04ac34301cd015e87085170dae207a016c09521c200b400f805b0996117428b86d708a215bc2f590e10d7601ac32a8857068607a2016c00d012a016c00f87a5005a015c035850705820a82016c00d012a17ac870805b003e1e9431b8857005a0d0c0f787270896148423b85771ec64abc10a4095803e036202dc01f1eba016c22f80d880b7007c7ae805b00ef080406c81b5103d01762a28f1480b7003402d801f1eba01dc01f827110a6178c2b4855f0aca15643d2809704de040c25f843706ea0f7c3428095020a039c02387250042050c301815305a20fd402e849b0971025e01f88530cd21e9415180bf0f1e))) (q (ReplayFast.packedGroup 6 0x1cfc001800d265600fc0428201036a001c3cd8025021e42e4029400b800600349958201036a15ec0144003801a001c240800d006e001c2bd86690006119c236845b0092031c995813302ba159c2b28d211a4a10441cf4007803201bc35a807f0032001c034803e800f01bc2bd81b5040201d4005806f00fe001c00c85d90c9a09c400783d90bfa17dc16883690f360054391831e801f1cfc005806f00fe001c00c85d90c9a003c138879b002a1e1c00b863d00da13147a08333026a4304988836905a1005e3918721040206d42d985fb0bfa17dc3139253039a0b4489a836f238207dc039400b81ea048c006400780de00642ec864d001e01fc13880f50af64cac12a8f5d1faa015c00380090016111c01e83d907e643042fe801b004e049c15e8543002e0c04022879b0c4e00ca022c7af03763b0a013c13505a213241b4801501820d14418400f803201a4037801900fe00fc2bd8201036a001407a87590ebe560c007914500de01fc01f82010af606d43ac9583003217643268271057217f409a806d08a61e0c199400f8b4a06d4138812f013a0a4c21f8099011e02140ae8163001e12ec24e8347122e025200cc0f500c603d4013806f00f600fc100857b036a1d64ac1801902ba03f40428411044a011409a82b901de0382022c0f5024601ec042879b003203f401f807d008a0aec3cc947b006501f6037803f040215ec0da87592b06057407a81c1001e023c01e87990c2a001200cc4c500fa01ec01f81350572006203ec07b0af601bc3ac809101361e6c01f8201036a560c007c03f005e0eb4007407b80de179403d807d001901ee07a802700f61e6c041802e80f7057403785e50fde01ec7b18172811b01a406c406f80fe01ac06c80f50af601bc10e82390ad21ce4421885302d2185c00d84c91ec641dc060406f80d60364154808d0cae01bc9ec8155002901be07a845100de004c8708f5d002a1ba4219809d0b360a2c7cd408d81b215ec23c861700dd01fe03180f480fb0274994407b81324ca203bc57b00eb1d64ac1406f9ec61be4870405380a60012034d32b0019018e094800c804f04bc0134061964a000409f405f8b1a00b202ec14b034e03f202dc1d900cd015eaa29396809b00fc02b80c90099015e03f82cd00ae001401f81bf08ce021414f80fd2626003202bc5b90b7a16c423f81be809b06fc01f8649035a06a4006402b95c200040154045852e05e2021c0d9037e010c0c180b9034606a2021c069001900c604981ce805300fc06c9583018619343ac93f2803b02e400e400d801a00a423680308083018c0008b4e806301040068031037204c40ae863b02590106014803103721ad4006805500620a340dc80290bb2010410081b501ea07a41b54041801a00c40dc88790052176402a828d016a161409881b501ea057425b836b0406041a018c02908ce0032014c031001a00a4020804523c500c6026800d005208040da80310a1a06940ae8043008a029c07a8465095e130c260922d02a6050405b80bb02ce151c00287812a723d540c9404d808611840064031801a00a40208043008a478c230811912b618ec006804308c2060c0228055033e00a408c8f692726052c0e281f9009a057403a8196805306fc00680570576085c021804508c208940cc80b90306029c8c782b9040a067c0268029034a03f412780310f7100a6022800d10f2015c014826d262d00a6021800d008a015c0c181bf0172463c10280a703321184112803d0512052c17c8029101a21541f387170485015e0068043008a06fc23080b9030601540ef805702ba01d40d2918f007a119414a834d21421c74121855480af077c00c863b0079010e0228055014e003414680b5010a48b48f182810306010c0e58225042e0ee415c884d03be4bf40e240498aba1b5c19a4045814e003401380450092016c00281c301d617dc06a80d300be1774aa9846b00ba015c7b481bf00fe045c15f84bf05a603e202bc0a701d6070c2fb86610552092437a880100ae0514042405f804e012402f405b808a00140068027008a04b402480a70552070c07585f700be016c2ee92ef0e2e015c016405b8b12029c01380eb038617dc024815d008a0aa40068085026206d402185dd2aa611ac06992ef02b21c5c8468969027207ec07d405784520182024c027001a011409680a7000a18ec0754045804e004c006812d24b6017a013c1b300190076013858100590036074801d001a4f6402b801d001a029c002866110860054030802d258201143ed805a808b00740538661009205c402b815d001a03641388531008a00045ac81a50486177c43d94b701ba1092022c045023e04dc0e991e902a2090a030c57b0439015e006801d02aa03a2024c00d00ae525400e80e900ae04d403580a70582071a006c0e9001a1314006801d01b23d7403580a701d204d416081c3000a18e40a7400d803a01ac05380e9002600342648005026a0b040e1400d803a03647b185770026438400a90ad01ea003403080c0803b007422f806f02ba01240d2406f803a015e26280e88093012403b803f0e4618ec01e8fbf03f1012600e80e901e201dc00e86b7007e41c42f280491ef20b32024c01d0d6e01dc01f9071009203a43148787059a191c25a86968093007435b8077007e17940da820101d209c412f90331906) (q (ReplayFast.packedGroup 6 0x3fdc00240078d32011a001c01108be006c0f8800d00360044231801704e2000400185e500764b3408982850d72018c02b8053059a0b2c02c80bd041601fc18284b10029000e00d801108a6118c00b8001041a06d4027864d0d7243dc0198003036a1b5c004803904de1e0c19240038dae000c00f831f000e03143c18fa501fd007e36b82eb06861c54392801e8037004400680cd02b60834027864d0d72011487b80a30332063c12382ff0e2a230c01e820505ae05f2008c01701b20034095801102b609647fe81650146052c17e82f10196230c045820480230034095801700060184000801b0052017c025800503ce004c10984790aee004400cc05501e9004606c932b01fa04ac01480a700060184025806b04e200640408021002200c413682850b8e067c67581c480430a9c01085a9010e4ca200cc0d902d64d6444a8243003100a60358271054603d403e805500a24d742be401b800601843d28156802f0034000846702560c1c10682a9002e023c008811d060e000c2ce807100aa064404483b3005a048429740178002023c05c84671c79000607a800100ea0032000c00d002e000400987a5008203f404282250822025c03d8101005d005e0008013005211d43d28041002e02a407e8085044a006c0c54017801a09bc9cb92cd050a005c35782cd00de00ba000c0050082002c06f804900a6178c042802901fa0584112818b0002067a028c3ad03ca1b042594041808201a4027c5d90d6a011402b804c80830234014c00d00da03d200fc869003e020a012c4a500b5007e1a2815a803b0b0412d400180021ed200dc00101a100660008b1e801f127c02040018032006c00087a5000a12ac2c14001801a006c067801900021e942b98093001e00140bb818b094a04740488066803700643d2800500f2006c00e800d00da021424e817f004a019401e401b80b601cc00c8077003a00340368573003651ea00ec01900f205ec00cc00102be003400c801d00ba01ea00cc01f00320014253805101ea003403a80848033014400f80191e4e221c30f801d0a9214b40018061268210f436b8345009e03d404a803d001a06c40db80290876169c9949318812b007400b800c80a3007c028805d80fa03d2014c0292656048402e4029864e010c111864d0099006600c801d812a007200cc01f0002006429e943080330004a1880190006018200cc019027a038c298802925823f6448a4095803e066c028802e80cb019428080d880cb4b3401f864d012a4b3408a8065262200ac0098034803f000400f40418952010204bc5150a4600aa04ac6b5008d009e0138004803712c422487a500362892049c17f001e167a048c4490121006e323801a812306242484031821200c2047c10901ad020e08480a080ff0424083407d8212039a02ac10902810096012805480f706f402a40798992015203bc4bd00a901d6097805480e703dc02a406f81e60152036c12900a9018e001814c80bf1154072401980a2006202bc0032965014e00180788093000c7c54047800640ca022c0030cd900d60018c828067000c3074031881a0292015c43502b900a61f4815c804f18d40ae4025813a0572011c54502b9007646e816e8037000c9f940198036007400c8905000a0094342802300c216342bb80130b4a132c0068027072a08d401480c103fa1abc960885b030100a690b816d03a1009e0eb800121a24c0cad4927b008d009600d801d003224140eb80610002009400d8023000a132c006802705a2048c07a402780264c4c35e92c1006a2452012c3952606025a011c58d01ce015400d8019004a008c2518bc4804b0154012866f000a00340678195023a4862012c0050912008c344820e80470004033401d87de006e001801900361a6402f401b8a760ebc11a818d09e640e40d7815c80331634000815f0055005e04c8054801f13040ae400b81d6029a003c31f1d820c9a001c0070032000c00580d9001e3d742f5800d02561fbc281400f8006002c03580d9001a04ac15480070af6210c23c91ed043a030c7fe85e903aa095401880ad01e9002e00680030256001c134879b0af6000c3c3800d000e002c10e82390e76028c007819d03223be4987810b036e0ba4155832101d9003e3cd87990af6000c005821d003a001c0a08e3c80170034001812b0dde3ff2001c0030016003a001c6690ebe1d640018017010a00fc2f2800d022600ec12a80cd036a0804003857b003614742b784490f36076c04f803280371e6c0018017007e1794006803b04aa09c4003857b003600840ed87ef013e107a00dc003007e1794006803b04aa001c04381da802f000c01f85e5001a044c01d8255019a06d41008271000e005c3ac875f03ee14740108087028e076a00bc759036a080400381f703c6005a005c00d0af61cfc00580cd0dae006c0da90ca8037003400580cd0076000c13885e504aa00c400380198f36076a005c79b0032000c04286690036002c07e81b504021cfc01f810f103e0894208815d0cd6008c3268271001a001c22285450e4e10d4291810b2089006e0038024803306d40038453267e005e3cd80248017000c00680070af64cac0da8201007e193400586b708a6005c1518f35267e0094006800709621e2c97a90c11201005e0068003265600fc007c201036a01da005c6b50016) (ReplayFast.packedGroup 3 0x240058003000a001c0d580f5000207040c3811b0079000600480b100320002005c009000a001c00181a08013000c003800b0012000c000800708da06e401b846f0022068410081b5010a03f414f800f0312004c3bf800c801f001c00180230055003605d808e8013001c001800b000600040068015003a00fa003c001000e02c402e80070012001c00b80b1000600040078084802f001c013400d8002006c2558003030a006c0128000800f001c00b800d2656010a003c00700d206fa003c007001a4cac02640178bb2005a00dc0030109004e34c80aa800b004c00240178d32015a00ac69900a5004634c80348013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38064 : (runProg 6 (evenMask 217) (s38064,get4 s38064 0) p38064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h24 h27 h30 h46 h64 h78 h87 h88 h91 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z751,(R Z4758 u78 78),Z751,Z751⟩,⟨(R u107 Z1818 107),Z5607,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z7238,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z172,Z3741,Z172,Z172⟩,⟨Z1009,Z4933,Z1009,Z1009⟩,⟨Z2017,Z5720,Z2017,Z2017⟩,⟨(R u87 Z2817 87),Z7451,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z344,Z4108,Z344,Z344⟩,⟨Z1335,(R Z5087 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2214 43),(R Z6272 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),(R Z7738 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4474 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,(R (R Z5248 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,Z4798,Z813,Z813⟩,⟨Z1863,Z5645,Z1863,Z1863⟩,⟨(R Z2654 u60 60),(R Z7305 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z188,Z3799,Z188,Z188⟩,⟨(R Z1068 u23 23),(R (R Z4995 u27 27) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2057,Z5759,Z2057,Z2057⟩,⟨Z2852,(R (R (R Z7569 u24 24) u30 30) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z383,(R Z4184 u78 78),Z383,Z383⟩,⟨Z1356,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1356,Z1356⟩,⟨(R u107 Z2238 107),(R (R Z6466 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z4500 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5273,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u49 Z2490 49),(R Z6962 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4854,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R (R Z5668 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u49 Z2687 49),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3855,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1190 87),Z5016,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z2086 102),Z5788,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u49 Z2902 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z429,Z4238,Z429,Z429⟩,⟨Z1453,(R Z5156 u78 78),Z1453,Z1453⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6574 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u109 Z3143 109)⟩,⟨⟨Z608,Z4552,Z608,Z608⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5354 u27 27) u91 91),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7066 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u27 27),(R Z4908 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u102 Z1982 102),(R (R Z5696 u27 27) u91 91),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u22 Z2749 22),(R (R Z7399 u24 24) u88 88),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z315,Z3886,Z315,Z315⟩,⟨(R Z1301 u91 91),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2155,(R Z5966 u16 16),Z2155,Z2155⟩,⟨(R Z2972 u60 60),(R (R Z7674 u24 24) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z477,(R (R Z4423 u27 27) u91 91),Z477,Z477⟩,⟨Z1497,(R Z5186 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2321 109),(R Z6776 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u109 Z657 109),Z4704,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1746,Z5417,Z1746,Z1746⟩,⟨(R u113 Z2553 113),Z7192,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z761,(R Z4767 u78 78),Z761,Z761⟩,⟨(R u107 Z1830 107),Z5612,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z7253,Z2628,Z2628⟩⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,⟨Z1024,Z4942,Z1024,Z1024⟩,⟨Z2022,Z5734,Z2022,Z2022⟩,⟨(R u87 Z2823 87),Z7484,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z353,(R Z4126 u78 78),Z353,Z353⟩,⟨Z1341,(R Z5118 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2224 43),Z6308,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7771 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4488 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1558,(R (R Z5253 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6905 u24 24) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,Z4837,Z823,Z823⟩,⟨Z1869,(R (R Z5653 u27 27) u91 91),Z1869,Z1869⟩,⟨(R u124 Z2663 124),(R Z7316 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨(R u22 Z1101 22),(R (R Z5000 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2067,Z5770,Z2067,Z2067⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7576 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z390,Z4202,Z390,Z390⟩,⟨Z1413,(R Z5138 u78 78),Z1413,Z1413⟩,⟨Z2242,(R (R Z6474 u24 24) u88 88),Z2242,Z2242⟩,Z3105⟩,⟨⟨(R Z591 u16 16),(R (R Z4509 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1606 87),Z5281,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2507 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z4859,Z907,Z907⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5674 u27 27) u91 91),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2712 113),(R Z7351 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z249,Z3873,Z249,Z249⟩,⟨(R (R u87 Z1195 87) u88 88),Z5025,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u102 Z2090 102),Z5813,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u113 Z2937 113),(R (R Z7649 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4266 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u124 Z1457 124),(R Z5161 u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6584 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u109 Z3151 109)⟩,⟨⟨Z612,Z4572,Z612,Z612⟩,⟨(R u128 Z1661 128),(R (R Z5359 u27 27) u91 91),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2524 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3682,Z141,Z141⟩,⟨(R u87 Z981 87),(R Z4914 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u102 Z1986 102),(R (R Z5701 u27 27) u91 91),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u102 Z2774 102),(R (R Z7423 u24 24) u88 88),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4004 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1306 u91 91),(R Z5068 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R Z2178 u46 46),(R (R Z6124 u24 24) u88 88),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2979,(R (R Z7680 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z485,Z4452,Z485,Z485⟩,⟨Z1503,Z5198,Z1503,Z1503⟩,⟨(R u109 Z2325 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u109 Z664 109),Z4716,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u102 Z1768 102),(R (R Z5591 u27 27) u91 91),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2557 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z774,Z4780,Z774,Z774⟩,⟨Z1849,Z5618,Z1849,Z1849⟩,⟨Z2640,(R Z7293 u16 16),Z2640,Z2640⟩⟩,⟨⟨Z180,Z3764,Z180,Z180⟩,⟨Z1031,Z4980,Z1031,Z1031⟩,⟨Z2044,Z5746,Z2044,Z2044⟩,⟨(R u87 Z2831 87),(R (R (R Z7503 u24 24) u30 30) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z366,(R (R (R Z4144 u27 27) u78 78) u91 91),Z366,Z366⟩,⟨Z1345,(R Z5123 u78 78),Z1345,Z1345⟩,⟨(R u107 Z2228 107),(R (R Z6356 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7782 u30 30),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4492 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1570 u78 78) u86 86),Z5259,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6926 u16 16),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z827 u78 78),(R (R Z4842 u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1879,(R (R Z5658 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u124 Z2669 124),(R (R (R Z7332 u16 16) u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z205 1),Z3830,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R u22 Z1117 22) u24 24) u30 30),Z5005,(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R (R u22 Z1117 22) u24 24) u30 30)⟩,⟨(R u102 Z2077 102),Z5775,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u128 Z2871 128),(R (R (R Z7634 u24 24) u30 30) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4207 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1430,(R Z5146 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2247 43),(R (R Z6486 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3115 45)⟩,⟨⟨Z596,Z4514,Z596,Z596⟩,⟨Z1614,Z5305,Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z930 u86 86),Z4866,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u102 Z1970 102),(R (R Z5679 u27 27) u91 91),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2719 113),(R Z7360 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3877,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5040,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2095,Z5852,Z2095,Z2095⟩,⟨Z2953,(R (R (R Z7654 u24 24) u30 30) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z459,Z4294,Z459,Z459⟩,⟨Z1466,(R Z5176 u78 78),Z1466,Z1466⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6715 u16 16),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨Z616,Z4586,Z616,Z616⟩,⟨(R Z1672 u88 88),Z5373,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2528 49),(R Z7178 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3393⟩⟩,⟨⟨⟨Z153,Z3708,Z153,Z153⟩,⟨Z992,(R Z4919 u78 78),Z992,Z992⟩,⟨(R u102 Z1990 102),Z5708,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2789,(R (R Z7429 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨Z333,(R (R Z4073 u27 27) u91 91),Z333,Z333⟩,⟨Z1311,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1311,Z1311⟩,⟨Z2201,(R Z6198 u30 30),Z2201,Z2201⟩,⟨(R u124 Z2986 124),(R Z7688 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z499,Z4466,Z499,Z499⟩,⟨Z1507,Z5236,Z1507,Z1507⟩,⟨(R u109 Z2356 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3211⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4732,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u102 Z1774 102),(R (R Z5596 u27 27) u91 91),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2579 49),(R (R Z7228 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z809,(R (R Z4787 u27 27) u91 91),Z809,Z809⟩,⟨Z1856,Z5633,Z1856,Z1856⟩,⟨(R Z2650 u60 60),(R (R Z7298 u16 16) u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z184,Z3773,Z184,Z184⟩,⟨(R Z1038 u88 88),Z4990,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2049,Z5754,Z2049,Z2049⟩,⟨Z2840,(R (R Z7508 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4166 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1352,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1352,Z1352⟩,⟨(R u107 Z2233 107),(R (R Z6456 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7787 u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4496 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1576,Z5268,Z1576,Z1576⟩,⟨(R u128 Z2477 128),(R Z6937 u30 30),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4847 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,(R (R Z5663 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2673,(R (R (R Z7337 u16 16) u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1186 87),Z5011,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2081,Z5781,Z2081,Z2081⟩,⟨(R u128 Z2880 128),(R (R Z7640 u24 24) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z404 u88 88),Z4220,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1439 u60 60),(R Z5151 u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2270 107),Z6528,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z603,Z4540,Z603,Z603⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z5340 u27 27) u91 91),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2515 113),(R Z7005 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z934 u86 86),Z4896,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u102 Z1976 102),(R (R Z5691 u27 27) u91 91),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2731,(R (R Z7368 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1279,Z5049,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5864,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2965,(R (R (R Z7658 u24 24) u30 30) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z471,Z4310,Z471,Z471⟩,⟨(R Z1491 u30 30),(R Z5181 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z6752 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u45 Z625 45),Z4620,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5385,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7185 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3399⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z999,Z4926,Z999,Z999⟩,⟨(R u102 Z1994 102),Z5713,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2801,(R Z7435 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z340 87),Z4082,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1321,(R Z5082 u78 78),Z1321,Z1321⟩,⟨Z2205,(R Z6236 u16 16),Z2205,Z2205⟩,⟨Z2991,(R Z7703 u30 30),Z2991,Z2991⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4470 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1514,Z5242,Z1514,Z1514⟩,⟨(R u109 Z2361 109),Z6835,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z746 u16 16),Z4747,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1789 43),Z5602,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R Z4761 u78 78),Z752,Z752⟩,⟨(R u107 Z1819 107),Z5608,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7239 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,⟨Z1017,Z4935,Z1017,Z1017⟩,⟨Z2018,Z5721,Z2018,Z2018⟩,⟨Z2819,(R Z7457 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z345 87),Z4116,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1338,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1338,Z1338⟩,⟨(R u43 Z2221 43),(R Z6280 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R Z7739 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z512,(R (R Z4476 u27 27) u91 91),Z512,Z512⟩,⟨Z1546,(R (R Z5249 u27 27) u91 91),Z1546,Z1546⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6851 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨Z820,(R (R Z4826 u27 27) u91 91),Z820,Z820⟩,⟨Z1864,Z5646,Z1864,Z1864⟩,⟨(R u124 Z2659 124),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨(R u87 Z1082 87),(R (R Z4996 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2058,Z5760,Z2058,Z2058⟩,⟨(R Z2861 u64 64),(R (R Z7571 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z384,(R Z4188 u78 78),Z384,Z384⟩,⟨Z1357,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1357,Z1357⟩,⟨(R u107 Z2239 107),(R (R Z6468 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z4505 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5275,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2496 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4855,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1904 45),(R (R Z5670 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2692 49),(R Z7343 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1191 87),Z5017,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u102 Z2087 102),Z5798,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u113 Z2924 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4240,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1454 124),(R Z5158 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u107 Z2275 107),(R Z6576 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z609,Z4556,Z609,Z609⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5356 u27 27) u91 91),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z968 87),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1983 102),(R (R Z5697 u27 27) u91 91),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u102 Z2763 102),(R (R Z7411 u24 24) u88 88),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z3926 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1302 u91 91),(R Z5062 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2175,Z6036,Z2175,Z2175⟩,⟨(R u124 Z2973 124),(R (R Z7675 u24 24) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z478,(R (R Z4424 u27 27) u91 91),Z478,Z478⟩,⟨Z1498,(R Z5188 u78 78),Z1498,Z1498⟩,⟨(R u109 Z2322 109),(R (R Z6781 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u109 Z659 109),Z4706,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1754 u38 38),(R (R Z5587 u27 27) u91 91),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2554 113),(R Z7193 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,(R (R Z4772 u27 27) u91 91),Z764,Z764⟩,⟨Z1833,Z5613,Z1833,Z1833⟩,⟨Z2634,Z7255,Z2634,Z2634⟩⟩,⟨⟨Z177,Z3761,Z177,Z177⟩,⟨Z1025,Z4943,Z1025,Z1025⟩,⟨Z2032,Z5736,Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R (R Z7489 u24 24) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z354,(R (R (R Z4141 u27 27) u78 78) u91 91),Z354,Z354⟩,⟨Z1342,(R Z5120 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2225 43),(R Z6316 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7773 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4489 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1566 u78 78) u86 86),(R (R Z5254 u27 27) u91 91),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6908 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),(R (R Z4838 u27 27) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1873,(R (R Z5654 u27 27) u91 91),Z1873,Z1873⟩,⟨Z2664,(R (R (R Z7320 u16 16) u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1102 22),(R (R Z5001 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2068,Z5772,Z2068,Z2068⟩,⟨(R (R Z2866 u24 24) u64 64),Z7593,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z392,Z4204,Z392,Z392⟩,⟨Z1424,(R Z5142 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2243 43),(R (R Z6476 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z592,(R (R Z4510 u27 27) u91 91),Z592,Z592⟩,⟨Z1608,Z5283,Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨Z923,Z4861,Z923,Z923⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5675 u27 27) u91 91),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2713 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3874,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5028,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u102 Z2091 102),Z5816,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2942,(R (R Z7650 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4268 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1458 124),(R Z5163 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2309 45),(R Z6594 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3153⟩,⟨⟨Z613,Z4574,Z613,Z613⟩,⟨(R u128 Z1664 128),(R (R Z5361 u27 27) u91 91),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2525 49),(R Z7173 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3375⟩⟩,⟨⟨⟨Z146,Z3684,Z146,Z146⟩,⟨(R Z986 u91 91),(R Z4915 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1987 102),(R (R Z5703 u27 27) u91 91),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u102 Z2777 102),(R (R Z7424 u24 24) u88 88),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨Z1307,(R Z5071 u78 78),Z1307,Z1307⟩,⟨(R Z2180 u46 46),(R Z6170 u16 16),(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u124 Z2983 124),(R (R Z7682 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z488,Z4454,Z488,Z488⟩,⟨Z1504,Z5199,Z1504,Z1504⟩,⟨(R u109 Z2326 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3202⟩,⟨⟨(R Z665 u78 78),Z4718,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u102 Z1769 102),(R (R Z5592 u27 27) u91 91),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2558 113),(R Z7218 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z4782,Z775,Z775⟩,⟨Z1850,Z5619,Z1850,Z1850⟩,⟨Z2641,(R (R (R Z7295 u16 16) u24 24) u88 88),Z2641,Z2641⟩⟩,⟨⟨Z181,Z3765,Z181,Z181⟩,⟨Z1035,Z4986,Z1035,Z1035⟩,⟨Z2046,Z5748,Z2046,Z2046⟩,⟨(R u87 Z2832 87),(R (R Z7505 u24 24) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4150 u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1348,(R Z5125 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2229 107),(R (R Z6404 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7783 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4493 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5264,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6928 u16 16),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z829 u78 78),(R (R Z4843 u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1880,(R (R Z5659 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2670,(R (R (R Z7333 u16 16) u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u22 Z1119 22) u24 24) u30 30),Z5007,(R (R (R u22 Z1119 22) u24 24) u30 30),(R (R (R u22 Z1119 22) u24 24) u30 30)⟩,⟨(R u102 Z2078 102),Z5777,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u128 Z2874 128),(R (R Z7636 u24 24) u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z401,(R (R Z4208 u27 27) u91 91),Z401,Z401⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5147 u78 78),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2249 43),(R Z6500 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3117 45)⟩,⟨⟨Z597,Z4516,Z597,Z597⟩,⟨(R u87 Z1618 87),Z5308,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2512 113),(R Z6983 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u86 86),Z4867,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u102 Z1972 102),(R (R Z5687 u27 27) u91 91),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2720 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3878,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1254,Z5041,Z1254,Z1254⟩,⟨Z2100,Z5856,Z2100,Z2100⟩,⟨Z2956,(R (R (R Z7655 u24 24) u30 30) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z465,Z4296,Z465,Z465⟩,⟨Z1477,(R Z5177 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z617,Z4588,Z617,Z617⟩,⟨Z1678,Z5377,Z1678,Z1678⟩,⟨(R u49 Z2529 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3394⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨Z993,(R Z4920 u78 78),Z993,Z993⟩,⟨(R u102 Z1991 102),Z5710,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2792,(R (R Z7430 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4074 u27 27) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1315,(R Z5077 u78 78),Z1315,Z1315⟩,⟨Z2202,Z6218,Z2202,Z2202⟩,⟨(R u124 Z2987 124),Z7693,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z500,Z4467,Z500,Z500⟩,⟨Z1509,Z5237,Z1509,Z1509⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6824 u24 24) u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z4739 u27 27) u91 91),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u102 Z1775 102),(R (R Z5597 u27 27) u91 91),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2586 49),(R (R (R Z7229 u24 24) u30 30) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,Z4789,Z810,Z810⟩,⟨Z1858,Z5634,Z1858,Z1858⟩,⟨Z2651,(R Z7301 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z185,Z3793,Z185,Z185⟩,⟨(R Z1040 u88 88),(R (R Z4991 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2054,Z5755,Z2054,Z2054⟩,⟨Z2841,(R (R Z7510 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4168 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1353,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R (R (R Z6458 u24 24) u30 30) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7788 u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z565,(R (R Z4497 u27 27) u91 91),Z565,Z565⟩,⟨Z1582,Z5270,Z1582,Z1582⟩,⟨(R u128 Z2480 128),(R (R Z6947 u24 24) u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4848 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R (R Z5665 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u124 Z2674 124),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1187 87),Z5012,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2082,Z5782,Z2082,Z2082⟩,⟨(R u128 Z2883 128),(R (R Z7641 u24 24) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z405 u88 88),Z4226,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1450,(R Z5152 u78 78),Z1450,Z1450⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6536 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3137 109)⟩,⟨⟨Z604,Z4546,Z604,Z604⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5342,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7037 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4899,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z1979 102),(R (R Z5692 u27 27) u91 91),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2734,(R Z7379 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z304,Z3882,Z304,Z304⟩,⟨Z1286,Z5050,Z1286,Z1286⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5865,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2966,(R (R Z7669 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z472,Z4312,Z472,Z472⟩,⟨Z1492,(R Z5182 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2317 109),Z6758,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u45 Z627 45),Z4676,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5386,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7186 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3403⟩⟩,⟨⟨⟨Z165,Z3719,Z165,Z165⟩,⟨Z1003,Z4928,Z1003,Z1003⟩,⟨(R u102 Z1995 102),Z5715,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2804,Z7442,Z2804,Z2804⟩⟩,⟨⟨Z341,Z4084,Z341,Z341⟩,⟨Z1322,(R Z5083 u78 78),Z1322,Z1322⟩,⟨Z2206,(R (R (R Z6248 u16 16) u24 24) u88 88),Z2206,Z2206⟩,⟨Z2992,(R Z7733 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4471 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1515,Z5243,Z1515,Z1515⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6839 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3237⟩,⟨⟨(R Z747 u16 16),(R Z4752 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1792 43),Z5603,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z753,(R Z4763 u78 78),Z753,Z753⟩,⟨(R u107 Z1827 107),Z5610,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7246,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨Z1018,Z4936,Z1018,Z1018⟩,⟨Z2020,Z5724,Z2020,Z2020⟩,⟨(R u87 Z2820 87),(R Z7458 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4120,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1339,(R Z5116 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2222 43),(R (R Z6302 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3021 u27 27) u60 60),Z7764,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4480 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1549,(R (R Z5251 u27 27) u91 91),Z1549,Z1549⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,Z4827,Z821,Z821⟩,⟨Z1866,Z5649,Z1866,Z1866⟩,⟨Z2661,(R Z7310 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z190,Z3818,Z190,Z190⟩,⟨(R u87 Z1083 87),(R (R Z4997 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2059,Z5768,Z2059,Z2059⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7573 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z386,Z4190,Z386,Z386⟩,⟨Z1358,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1358,Z1358⟩,⟨(R u107 Z2240 107),(R (R Z6470 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z4506 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1600 87),Z5276,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2505 49),(R (R Z6972 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4857,Z883,Z883⟩,⟨(R u45 Z1905 45),(R (R Z5671 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2700 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R u87 Z1192 87),Z5019,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u102 Z2088 102),Z5801,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u113 Z2928 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4250,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u124 Z1455 124),(R Z5159 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6578 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3147 109)⟩,⟨⟨Z610,Z4566,Z610,Z610⟩,⟨(R u128 Z1655 128),(R (R Z5357 u27 27) u91 91),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2521 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z969 87),(R Z4911 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1984 102),(R (R Z5698 u27 27) u91 91),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u102 Z2768 102),Z7413,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z323 u23 23),Z3976,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1304 u91 91),(R Z5066 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2176 u46 46),Z6044,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u124 Z2975 124),(R (R Z7678 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z479,Z4432,Z479,Z479⟩,⟨Z1500,(R Z5192 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u109 Z660 109),Z4708,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1755,(R (R Z5588 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z7200,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,Z4773,Z772,Z772⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,⟨Z2635,(R Z7263 u30 30),Z2635,Z2635⟩⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,⟨Z1029,Z4951,Z1029,Z1029⟩,⟨Z2041,Z5743,Z2041,Z2041⟩,⟨(R u87 Z2829 87),(R (R Z7501 u24 24) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z357,(R (R (R Z4142 u27 27) u78 78) u91 91),Z357,Z357⟩,⟨Z1343,(R Z5121 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2226 107),Z6336,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R Z7776 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4490 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1568 u78 78),(R (R Z5256 u27 27) u91 91),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨Z2435,(R (R (R Z6920 u16 16) u24 24) u88 88),Z2435,Z2435⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),(R (R Z4839 u27 27) u91 91),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1876,(R (R Z5656 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u124 Z2665 124),(R (R Z7323 u16 16) u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1105 22),Z5002,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2069,Z5773,Z2069,Z2069⟩,⟨Z2867,(R Z7601 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z394,(R (R Z4205 u27 27) u91 91),Z394,Z394⟩,⟨Z1425,(R Z5143 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2244 43),(R (R Z6480 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3111 45)⟩,⟨⟨Z593,(R (R Z4511 u27 27) u91 91),Z593,Z593⟩,⟨(R u87 Z1612 87),Z5284,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,Z4863,Z924,Z924⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z5676 u27 27) u91 91),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2714 113),(R Z7357 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,⟨(R (R u87 Z1197 87) u88 88),Z5037,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2093,Z5845,Z2093,Z2093⟩,⟨Z2946,(R (R (R Z7652 u24 24) u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),Z4270,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 Z1459 124),(R Z5172 u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2310 45),(R Z6596 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3158⟩,⟨⟨Z614,Z4582,Z614,Z614⟩,⟨(R u128 Z1667 128),(R (R Z5362 u27 27) u91 91),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2526 49),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3385⟩⟩,⟨⟨⟨Z150,Z3686,Z150,Z150⟩,⟨Z989,(R Z4916 u78 78),Z989,Z989⟩,⟨(R u102 Z1988 102),(R (R Z5704 u27 27) u91 91),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R Z2782 u86 86),(R (R (R Z7425 u24 24) u30 30) u88 88),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z331,(R Z4052 u78 78),Z331,Z331⟩,⟨Z1309,(R Z5072 u78 78),Z1309,Z1309⟩,⟨Z2196,(R Z6172 u16 16),Z2196,Z2196⟩,⟨(R u124 Z2984 124),(R (R Z7683 u24 24) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z489,Z4464,Z489,Z489⟩,⟨Z1505,Z5203,Z1505,Z1505⟩,⟨(R u109 Z2327 109),(R (R (R Z6820 u24 24) u30 30) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3203⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4720,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u102 Z1770 102),(R (R Z5593 u27 27) u91 91),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2575,Z7223,Z2575,Z2575⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,Z4783,Z776,Z776⟩,⟨Z1852,Z5620,Z1852,Z1852⟩,⟨Z2647,(R Z7296 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z182,Z3769,Z182,Z182⟩,⟨(R Z1036 u88 88),Z4987,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2047,Z5749,Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R (R Z7506 u24 24) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4152 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1350,(R Z5126 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2230 107),Z6444,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7784 u30 30),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4494 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z5266,Z1572,Z1572⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6934 u24 24) u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4844 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,(R (R Z5661 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u124 Z2671 124),(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u22 Z1121 22) u24 24) u30 30),Z5008,(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (R u22 Z1121 22) u24 24) u30 30)⟩,⟨(R u102 Z2079 102),Z5778,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u128 Z2877 128),(R (R Z7638 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z402 u88 88),Z4210,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1436 u27 27) u60 60),(R Z5148 u78 78),(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u43 Z2251 43),Z6518,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3119 45)⟩,⟨⟨Z599,Z4536,Z599,Z599⟩,⟨(R Z1621 u91 91),Z5309,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2513 113),(R Z6992 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z932 u86 86),Z4875,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u102 Z1973 102),(R (R Z5688 u27 27) u91 91),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2725 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3879,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1276 u27 27),Z5042,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5859,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2963,(R (R (R Z7656 u24 24) u30 30) u88 88),Z2963,Z2963⟩⟩,⟨⟨Z466,Z4306,Z466,Z466⟩,⟨(R Z1489 u30 30),(R Z5178 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5378,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7182 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3395⟩⟩,⟨⟨⟨Z159,Z3713,Z159,Z159⟩,⟨Z997,Z4924,Z997,Z997⟩,⟨(R u102 Z1992 102),Z5711,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2793,(R (R Z7432 u24 24) u88 88),Z2793,Z2793⟩⟩,⟨⟨Z335,(R (R Z4075 u27 27) u91 91),Z335,Z335⟩,⟨Z1316,(R Z5079 u78 78),Z1316,Z1316⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨(R u124 Z2988 124),Z7695,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z501,Z4468,Z501,Z501⟩,⟨Z1510,Z5238,Z1510,Z1510⟩,⟨(R u109 Z2358 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z4741,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1781,Z5599,Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R (R Z7231 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4794,Z811,Z811⟩,⟨Z1859,Z5638,Z1859,Z1859⟩,⟨(R Z2652 u60 60),(R Z7302 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z186,Z3794,Z186,Z186⟩,⟨(R Z1041 u88 88),(R (R Z4992 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2055,Z5756,Z2055,Z2055⟩,⟨Z2843,(R (R Z7567 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z380,(R Z4172 u78 78),Z380,Z380⟩,⟨Z1354,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1354,Z1354⟩,⟨(R u107 Z2236 107),(R (R (R Z6460 u24 24) u30 30) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3093 124),(R Z7791 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z573,(R (R Z4498 u27 27) u91 91),Z573,Z573⟩,⟨Z1588,Z5271,Z1588,Z1588⟩,⟨(R u128 Z2481 128),(R (R Z6959 u24 24) u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4850,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R (R Z5666 u27 27) u91 91),Z1888,Z1888⟩,⟨Z2677,(R (R (R Z7339 u16 16) u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z231 65),Z3849,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1188 87),Z5014,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2084,Z5784,Z2084,Z2084⟩,⟨(R Z2889 u88 88),(R (R (R Z7643 u24 24) u30 30) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4232,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,(R Z5153 u78 78),Z1451,Z1451⟩,⟨(R u107 Z2272 107),Z6554,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5352 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4903,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u102 Z1980 102),(R (R Z5693 u27 27) u91 91),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2736,(R Z7388 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z307,Z3884,Z307,Z307⟩,⟨Z1287,Z5053,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5868,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2968 u60 60),(R (R Z7671 u24 24) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z475,(R (R Z4421 u27 27) u91 91),Z475,Z475⟩,⟨Z1493,(R Z5183 u78 78),Z1493,Z1493⟩,⟨(R u109 Z2319 109),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3191⟩,⟨⟨(R u45 Z628 45),Z4680,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5410,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7190 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3412⟩⟩,⟨⟨⟨Z166,Z3733,Z166,Z166⟩,⟨Z1004,Z4930,Z1004,Z1004⟩,⟨Z2006,Z5716,Z2006,Z2006⟩,⟨(R Z2809 u23 23),(R Z7444 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),Z4088,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1323,(R Z5084 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2212 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2997,(R Z7734 u30 30),Z2997,Z2997⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4472 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1516,Z5245,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6848 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z748 u16 16),(R Z4755 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1801 43),Z5604,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R Z4764 u78 78),Z758,Z758⟩,⟨(R u107 Z1828 107),Z5611,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7248 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z175,Z3759,Z175,Z175⟩,⟨Z1019,(R (R Z4940 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2021,Z5733,Z2021,Z2021⟩,⟨(R u87 Z2822 87),(R Z7459 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z348,(R Z4124 u78 78),Z348,Z348⟩,⟨Z1340,(R Z5117 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2223 43),(R (R Z6304 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7770 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4486 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1552,(R (R Z5252 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6889 u24 24) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,Z4828,Z822,Z822⟩,⟨Z1867,Z5652,Z1867,Z1867⟩,⟨(R u124 Z2662 124),(R Z7315 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z191,Z3823,Z191,Z191⟩,⟨(R Z1093 u86 86),(R (R Z4998 u27 27) u91 91),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2066,Z5769,Z2066,Z2066⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7574 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z388,Z4192,Z388,Z388⟩,⟨Z1359,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1359,Z1359⟩,⟨(R u107 Z2241 107),(R (R Z6472 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z4508 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1601,Z5278,Z1601,Z1601⟩,⟨(R u113 Z2506 113),(R (R (R Z6973 u24 24) u30 30) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z894 22),Z4858,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1913 u38 38),(R (R Z5673 u27 27) u91 91),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u113 Z2708 113),(R Z7349 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u87 Z1193 87),Z5020,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u102 Z2089 102),Z5810,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u113 Z2934 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1456,(R Z5160 u78 78),Z1456,Z1456⟩,⟨(R u107 Z2277 107),(R Z6580 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z611,Z4568,Z611,Z611⟩,⟨(R u128 Z1658 128),(R (R Z5358 u27 27) u91 91),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2523 49),(R (R Z7114 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨Z972,(R Z4912 u78 78),Z972,Z972⟩,⟨(R u102 Z1985 102),(R (R Z5700 u27 27) u91 91),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u102 Z2772 102),(R Z7414 u30 30),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z328,(R (R Z4002 u27 27) u91 91),Z328,Z328⟩,⟨Z1305,(R Z5067 u78 78),Z1305,Z1305⟩,⟨(R Z2177 u46 46),(R (R Z6056 u24 24) u88 88),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u124 Z2976 124),(R (R Z7679 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨Z1501,(R (R Z5196 u27 27) u91 91),Z1501,Z1501⟩,⟨(R u109 Z2324 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u109 Z663 109),Z4714,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1756 u38 38),(R (R Z5589 u27 27) u91 91),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2556 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z773,Z4774,Z773,Z773⟩,⟨Z1841,Z5616,Z1841,Z1841⟩,⟨Z2638,Z7280,Z2638,Z2638⟩⟩,⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z1030,(R (R Z4979 u27 27) u91 91),Z1030,Z1030⟩,⟨Z2043,Z5745,Z2043,Z2043⟩,⟨Z2830,(R (R Z7502 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z360,(R (R (R Z4143 u27 27) u78 78) u91 91),Z360,Z360⟩,⟨Z1344,(R Z5122 u78 78),Z1344,Z1344⟩,⟨(R u107 Z2227 107),Z6344,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R Z7777 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4491 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1569 u78 78) u86 86),(R (R Z5257 u27 27) u91 91),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6923 u16 16) u30 30),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),(R (R Z4840 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1877,(R (R Z5657 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u124 Z2668 124),(R Z7328 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1114 22),Z5003,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u102 Z2076 102),Z5774,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u128 Z2868 128),(R (R Z7633 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z397,(R (R Z4206 u27 27) u91 91),Z397,Z397⟩,⟨Z1427,(R Z5144 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2246 43),(R (R Z6484 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3113 45)⟩,⟨⟨Z594,(R (R Z4512 u27 27) u91 91),Z594,Z594⟩,⟨(R u87 Z1613 87),Z5302,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,Z4864,Z929,Z929⟩,⟨(R u109 Z1931 109),(R (R Z5678 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z7358 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3876,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5038,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2094,Z5846,Z2094,Z2094⟩,⟨Z2952,(R (R (R Z7653 u24 24) u30 30) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z455,Z4274,Z455,Z455⟩,⟨(R Z1460 u91 91),(R Z5173 u78 78),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2311 45),Z6696,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z615,Z4584,Z615,Z615⟩,⟨(R u128 Z1670 128),Z5372,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2527 49),(R Z7177 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3392⟩⟩,⟨⟨⟨Z152,Z3688,Z152,Z152⟩,⟨Z991,(R Z4917 u78 78),Z991,Z991⟩,⟨(R u102 Z1989 102),(R (R Z5707 u27 27) u91 91),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2787,(R (R Z7427 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z332 87),Z4054,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1310,(R Z5075 u78 78),Z1310,Z1310⟩,⟨Z2200,(R (R Z6186 u24 24) u88 88),Z2200,Z2200⟩,⟨(R u124 Z2985 124),(R (R Z7685 u24 24) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z495,Z4465,Z495,Z495⟩,⟨Z1506,(R (R Z5235 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u109 Z2328 109),(R (R Z6822 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4730,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1772,(R (R Z5594 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,Z4786,Z808,Z808⟩,⟨Z1853,Z5624,Z1853,Z1853⟩,⟨(R Z2649 u60 60),(R Z7297 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z183,Z3771,Z183,Z183⟩,⟨(R Z1037 u88 88),Z4989,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2048,Z5752,Z2048,Z2048⟩,⟨Z2834,(R (R Z7507 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4156 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1351,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1351,Z1351⟩,⟨(R u107 Z2232 107),(R (R Z6450 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7785 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4495 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z5267,Z1575,Z1575⟩,⟨(R u128 Z2475 128),Z6936,(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4845 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R (R Z5662 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u124 Z2672 124),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1185 87),Z5010,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2080,Z5779,Z2080,Z2080⟩,⟨Z2878,(R (R Z7639 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z403 u88 88),Z4214,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5150 u78 78),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u107 Z2269 107),Z6520,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z602,Z4538,Z602,Z602⟩,⟨Z1625,Z5312,Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z6997,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z933,Z4887,Z933,Z933⟩,⟨(R u102 Z1975 102),(R (R Z5689 u27 27) u91 91),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2726 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3880,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1278 u27 27),Z5047,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5862,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2964,(R (R (R Z7657 u24 24) u30 30) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z470,Z4308,Z470,Z470⟩,⟨(R Z1490 u30 30),(R Z5179 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2315 109),(R Z6748 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3185 128)⟩,⟨⟨(R u45 Z622 45),Z4618,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5380,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7184 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3397⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,⟨Z998,(R (R Z4925 u27 27) u91 91),Z998,Z998⟩,⟨(R u102 Z1993 102),Z5712,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2795,Z7434,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4076 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1317,(R Z5081 u78 78),Z1317,Z1317⟩,⟨Z2204,(R Z6234 u16 16),Z2204,Z2204⟩,⟨Z2990,(R Z7702 u30 30),Z2990,Z2990⟩⟩,⟨⟨Z505,(R (R Z4469 u27 27) u91 91),Z505,Z505⟩,⟨Z1513,Z5240,Z1513,Z1513⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6827 u24 24) u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z724,Z4746,Z724,Z724⟩,⟨Z1784,Z5601,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,Z4797,Z812,Z812⟩,⟨Z1862,Z5641,Z1862,Z1862⟩,⟨(R Z2653 u60 60),(R Z7303 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z187,Z3797,Z187,Z187⟩,⟨Z1042,(R (R Z4993 u27 27) u91 91),Z1042,Z1042⟩,⟨Z2056,Z5757,Z2056,Z2056⟩,⟨Z2846,(R (R Z7568 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z381,(R Z4176 u78 78),Z381,Z381⟩,⟨Z1355,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1355,Z1355⟩,⟨(R u107 Z2237 107),(R (R Z6464 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3094 124),Z7828,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z579,(R (R Z4499 u27 27) u91 91),Z579,Z579⟩,⟨(R (R Z1593 u23 23) u27 27),Z5272,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨Z2483,Z6961,Z2483,Z2483⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4852,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,(R (R Z5667 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1189 87),Z5015,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2085,Z5785,Z2085,Z2085⟩,⟨(R u49 Z2898 49),(R (R Z7644 u24 24) u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4236,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1452 124),(R Z5155 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u107 Z2273 107),Z6556,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3141 109)⟩,⟨⟨Z606,Z4550,Z606,Z606⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5353 u27 27) u91 91),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7061 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u23 23),(R Z4904 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1981 102),(R (R Z5694 u27 27) u91 91),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2745,(R Z7393 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨Z1290,Z5056,Z1290,Z1290⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5871,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2970 u60 60),(R (R Z7673 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z476,(R (R Z4422 u27 27) u91 91),Z476,Z476⟩,⟨Z1494,(R Z5185 u78 78),Z1494,Z1494⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u45 Z634 45),Z4692,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,Z5411,Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z7191,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3413⟩⟩,⟨⟨⟨Z167,Z3735,Z167,Z167⟩,⟨Z1005,Z4932,Z1005,Z1005⟩,⟨Z2008,Z5718,Z2008,Z2008⟩,⟨Z2816,Z7449,Z2816,Z2816⟩⟩,⟨⟨(R u87 Z343 87),Z4104,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1327,(R Z5086 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2213 43),(R Z6270 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R Z7736 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4473 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1517,(R (R Z5247 u27 27) u91 91),Z1517,Z1517⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),Z5606,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38064 ok38064)
