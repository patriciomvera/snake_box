import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s28445 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 1008911880453030032) (lf 711652306692849688) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15638012041) (lf 112162266251316) (lf 15638012041) (lf 15638012041)) (node (lf 7449960491) (lf 76974940848136) (lf 7449960491) (lf 7449960491))) (node (node (lf 40134926082057) (lf 810737553325326360) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 918821190502694940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069697294480) (lf 7600977398250670227520) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7852679219) (lf 96766418878476) (lf 7852679219) (lf 7852679219))) (node (node (lf 927828394321764486) (lf 12080930868) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3557072917) (lf 1144046255204073500) (lf 3557072917) (lf 3557072917)) (node (lf 1007709) (lf 76971384438796) (lf 1007709) (lf 1007709)) (node (lf 140204243271902) (lf 93469226237994) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 188423) (lf 83572547584016) (lf 188423) (lf 188423)) (node (lf 17114341567) (lf 16107044904) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1004407181514620964) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 8707655929791062081578) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 94568200896536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124496039062568972) (lf 123158724870216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177957) (lf 747672308692598792) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 1335324) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 139646432772124) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406036) (lf 8855392028460266979400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114389) (lf 10738581518) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731956873) (lf 15033172035) (lf 9731956873) (lf 9731956873)) (node (lf 4228325399) (lf 8264916051025648255006) (lf 4228325399) (lf 4228325399)) (node (lf 1728715) (lf 950350790370050062) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 129753110380600) (lf 3227913) (lf 3227913))) (node (node (lf 720660063086346376) (lf 6641539514444890226704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 1080977167783411752) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 1062965521677123622) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 127555160834096) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 136349643374616) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339946054) (lf 136353669906516) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192090831) (lf 6051198665889813790732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217707533) (lf 774706001822973982) (lf 42334217707533) (lf 42334217707533)) (node (lf 62126769446929) (lf 864790088797028380) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023635) (lf 1004379691844468744) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 10738630676) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 927847081589628992) (lf 3422773267) (lf 3422773267)) (node (lf 35737953542185) (lf 7822230222052832739358) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 950356288330924052) (lf 794719) (lf 794719)) (node (lf 3473689) (lf 91270471270436) (lf 3473689) (lf 3473689))) (node (node (lf 1269899) (lf 105562780467216) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 7379508371979579588652) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1044957720908464176) (lf 15638257863) (lf 15638257863)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 7600977376260437671960) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16175079631) (lf 7822320306140008218676) (lf 16175079631) (lf 16175079631)) (node (lf 1657386792662171752) (lf 6493992581253686394892) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171471) (lf 116561319460904) (lf 1171471) (lf 1171471)) (node (lf 11289920812058490978322) (lf 1117002666804314140) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510288921) (lf 1044957718224109576) (lf 6510288921) (lf 6510288921)) (node (lf 136905574121688) (lf 130851816718356) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 99516071190675) (lf 954875284275494988) (lf 99516071190675) (lf 99516071190675)) (node (lf 12752076954) (lf 8855392005370522796062) (lf 12752076954) (lf 12752076954)) (node (lf 843877) (lf 127558315409512) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 11006312484) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140077751713934) (lf 9150539902853831098384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 9150503889449974857772) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 679992) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 7379409281792660979736) (lf 417827) (lf 417827)) (node (lf 7181279307) (lf 131953475846196) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 765699906710355976) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122371432583) (lf 918841536568459288) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020201997) (lf 1080950779503951900) (lf 3020201997) (lf 3020201997)) (node (lf 1728707) (lf 9371864829330008408128) (lf 1728707) (lf 1728707)) (node (lf 1108019665060905138) (lf 1062926485121597452) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 26939175854093) (lf 12885450816) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 900806791724859422) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007699) (lf 1004410478438940684) (lf 1007699) (lf 1007699)) (node (lf 3195139) (lf 1098971778305130538) (lf 3195139) (lf 3195139))) (node (node (lf 10671546515) (lf 8855121781696298680336) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 918833285130780712) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1062965521542905892) (lf 7852597349) (lf 7852597349)) (node (lf 3326259) (lf 11408965674) (lf 3326259) (lf 3326259)))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980293) (lf 116561923440716) (lf 13758980293) (lf 13758980293)) (node (lf 132507057627309) (lf 792708304966385672) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403029131) (lf 109964249595932) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907596) (lf 954857684640038940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 729111) (lf 9150593979034708475980) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 107761669537806) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520417976457) (lf 16107044931) (lf 88520417976457) (lf 88520417976457)) (node (lf 11437512781245633052694) (lf 98966650126366) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 6510321749) (lf 116008006647822) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 13154648132) (lf 3162383) (lf 3162383))) (node (node (lf 972865490711134344) (lf 810727101253877776) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1614019) (lf 1117024657037197352) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1004399485335765034) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 11945836594) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 1597475) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 7822230218754297856024) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 139653010145376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773452495) (lf 81373255860236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 13087522846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645356941328) (lf 954862082686615580) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1826967) (lf 950349690455752712) (lf 1826967) (lf 1826967)) (node (lf 66528306077753) (lf 90169885884436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 954870336271843392) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 7600923336363444011038) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 1004410478975811604) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 8707628904894762926116) (lf 3391773) (lf 3391773))) (node (node (lf 10551960965571011592206) (lf 131951059927056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 8264952087519248678956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 14161412144) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 918841536031588368) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 8265096191712208519192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16174915785) (lf 9150503893848021368884) (lf 16174915785) (lf 16174915785)) (node (lf 1657386792527921200) (lf 90169349013516) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9961376916589078724614) (lf 11544059948) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1089970077883973778) (lf 1008918473160097820) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101272277) (lf 1099000913752653832) (lf 15101272277) (lf 15101272277)) (node (lf 16443613405) (lf 801730904363253796) (lf 16443613405) (lf 16443613405))) (node (node (lf 117110136316053) (lf 1117004870861127756) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362510365) (lf 9150593953745941037086) (lf 4362510365) (lf 4362510365)) (node (lf 942183) (lf 1310803) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 130852890460196) (lf 3211559) (lf 3211559))) (node (node (lf 106113677910161) (lf 9372026932528314974224) (lf 106113677910161) (lf 106113677910161)) (node (lf 40136939708425) (lf 8265096202707324796972) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 14966833214) (lf 136905372803301) (lf 136905372803301)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 9150296712871999160344) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 10738532360) (lf 1941613) (lf 1941613))) (node (node (lf 110511187435657) (lf 1080971123154092056) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 98959536488476) (lf 97318390292645) (lf 97318390292645)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 127552744914956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1225005488064806924) (lf 13423370312) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 99517749035156) (lf 1116979577059868702) (lf 99517749035156) (lf 99517749035156)) (node (lf 1007643) (lf 1071979316256817164) (lf 1007643) (lf 1007643)) (node (lf 3285391) (lf 1062946279820984368) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 810727101253779472) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669808) (lf 1144013269854748712) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 14966620196) (lf 7315693637) (lf 7315693637)) (node (lf 3195197) (lf 129753781469226) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 126455045701766) (lf 98966247473176) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906480325) (lf 139651667968076) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 9127264264) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 116561319460892) (lf 13624270987) (lf 13624270987)) (node (lf 35737416605737) (lf 13422362652) (lf 35737416605737) (lf 35737416605737)) (node (lf 974871) (lf 9150666037728258162766) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 765699907515662356) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 17047249022) (lf 10805715085) (lf 10805715085)) (node (lf 3825639449) (lf 113260301500446) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 1044957718626762766) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 1071986464424575084) (lf 3440913) (lf 3440913))) (node (node (lf 1946378259) (lf 1116971880478474256) (lf 1946378259) (lf 1946378259)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1071979318270083114) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 13153894456) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 734173610343907344) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 7600923333064909127704) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 7379562419573154644020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 792721504743063564) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112711552868493) (lf 918841536971112478) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 918839882200645660) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002143725928598) (lf 1004396184519131144) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643491687329514818043960) (lf 96766955749396) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 46731190509587) (lf 1080969474624847936) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023577) (lf 8265042151815214858270) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 1062972117538930708) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 8707655926492527198244) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572064459407374) (lf 9371756716550672252944) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302198343) (lf 7527172396562072010796) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 14161428530) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 1122313) (lf 1116999919636250640) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 9150593950447406153752) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915729) (lf 9371900851529957670964) (lf 16174915729) (lf 16174915729)) (node (lf 132507192074417) (lf 6494019602851450667020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87420906365063) (lf 918841537910636588) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187605) (lf 1008919572671741980) (lf 3557187605) (lf 3557187605)) (node (lf 15101272265) (lf 950340894631034892) (lf 15101272265) (lf 15101272265)) (node (lf 1933532) (lf 11007164452) (lf 1933532) (lf 1933532))) (node (node (lf 954862087250813074) (lf 1117009268907638868) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 173727132581932) (lf 810742494416699432) (lf 173727132581932) (lf 173727132581932)) (node (lf 1990885) (lf 950350791846445092) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 96768163708966) (lf 3162411) (lf 3162411))) (node (node (lf 123705863905425) (lf 10200776728) (lf 123705863905425) (lf 123705863905425)) (node (lf 12101460469257547055112) (lf 8855446056262632734764) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080992019110461640) (lf 1071984269629177960) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 864774695634141208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429720636300764741676) (lf 8560027915313891016712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900803497552822404) (lf 107212987154460) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125925) (lf 116553870016540) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510330671253) (lf 9371954901322555981888) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320629) (lf 8781316789903305113614) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97316511015053) (lf 14228414548) (lf 97316511015053) (lf 97316511015053)) (node (lf 134152566636692) (lf 7379472335485979164702) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810635) (lf 950340894765252622) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 1098976176351641650) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028832560988168) (lf 1116971880478375952) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953567392) (lf 1116998268757737512) (lf 12953567392) (lf 12953567392)) (node (lf 6778560549) (lf 1004407181648838694) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1044931877552980016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3244411) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 113259898847256) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 136353267253326) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 720654015100207116) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 139651063988252) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 15033171996) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777863) (lf 9150666041026793046100) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 882793497827508244) (lf 16712130803) (lf 16712130803))) (node (node (lf 11879456905) (lf 900827140743299136) (lf 11879456905) (lf 11879456905)) (node (lf 8120705081) (lf 136350046027806) (lf 8120705081) (lf 8120705081)) (node (lf 1843421) (lf 14966439950) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 6494001601647080685604) (lf 3277077) (lf 3277077))) (node (node (lf 10671579283) (lf 8855211853688846254096) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 131952938975276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 950357389721616432) (lf 7449927719) (lf 7449927719)) (node (lf 3424585) (lf 107764890763326) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764852231) (lf 878296495001272336) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999369) (lf 9371810764144247308312) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893214353) (lf 8265006135112823734324) (lf 13893214353) (lf 13893214353)) (node (lf 62129856946281) (lf 1098966279404814348) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046280383705464964) (lf 327715) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 918844280247222300) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120901717) (lf 122604673761288) (lf 8120901717) (lf 8120901717)) (node (lf 136905708437736) (lf 1062930883168108564) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 46732801155093) (lf 918844288233209928) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819194011) (lf 8265060166213724373022) (lf 12819194011) (lf 12819194011)) (node (lf 193520556818524) (lf 122607358967856) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522847) (lf 97867541135396) (lf 3522847) (lf 3522847))) (node (node (lf 8191075032088930599054) (lf 7822320286348798918672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 9150485875051465343020) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 127558314950712) (lf 66528037642313) (lf 66528037642313)) (lf 3359063))) (node (node (node (lf 40134925950981) (lf 107212584583192) (lf 40134925950981) (lf 40134925950981)) (node (lf 3020251149) (lf 86864103194652) (lf 3020251149) (lf 3020251149)) (node (lf 16175079569) (lf 9372062981116543303732) (lf 16175079569) (lf 16175079569)) (node (lf 16175177905) (lf 93467883945996) (lf 16175177905) (lf 16175177905))) (node (node (lf 711647915559436422) (lf 1008913530458210348) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825639445) (lf 1080980466318344220) (lf 3825639445) (lf 3825639445)) (node (lf 14564270233) (lf 1004392886252634124) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902398014) (lf 1044926383753330726) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080579607) (lf 1117024662070427760) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 13690830888) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1004399484933111844) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 8560172046994641551398) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837821472912) (lf 927825091356753944) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15638012101) (lf 9372026947921477763116) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 1099008066416705644) (lf 7449976939) (lf 7449976939)) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 303139) (lf 6346391613663047041048) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 113261777895476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 8781289765007005958152) (lf 16040960235) (lf 16040960235))) (node (node (lf 79790579942186610048679940) (lf 864780748853870616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288702989) (lf 927828389891653660) (lf 3288702989) (lf 3288702989)) (node (lf 1080987069563076752) (lf 7822338327135587500096) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 8255332403) (lf 8560090967907697573900) (lf 8255332403) (lf 8255332403))) (node (node (lf 927828394254614662) (lf 13087703092) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171301) (lf 1144050653250650140) (lf 7852171301) (lf 7852171301)) (node (lf 761883) (lf 116007872430092) (lf 761883) (lf 761883)) (node (lf 140204243140798) (lf 882798996190953514) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10268893331) (lf 7526956208386795044880) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 16643981352) (lf 140200686117023) (lf 140200686117023)) (node (lf 8929278100447367282850) (lf 950367284521107492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 96768432144426) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3309941) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049378) (lf 6641602569237720039448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12249124504285601153036) (lf 131954818023496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823917) (lf 8560036922513145774088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 548892) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 11543085084) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 9150539933640156676168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114357) (lf 90169483231246) (lf 16712114357) (lf 16712114357))) (node (node (lf 97317584773263) (lf 15033983072) (lf 97317584773263) (lf 97317584773263)) (node (lf 11437260579666500304918) (lf 8855211861385427648542) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1728667) (lf 1004393985898496014) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 134151156957240) (lf 3293449) (lf 3293449))) (node (node (lf 7969714099905612644488) (lf 8264852992934283558928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 1008922871206674472) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1071979318001647654) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 129754184122416) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 139648178307096) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322848423038629232654) (lf 139652204838996) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140203907735783) (lf 6124985642184786214924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217674757) (lf 878296495940796446) (lf 42334217674757) (lf 42334217674757)) (node (lf 11215908654132547092496) (lf 900818886352863260) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728663) (lf 1004380791356112904) (lf 1728663) (lf 1728663)) (node (lf 1144050661371822310) (lf 6567779561946705330196) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10134659219) (lf 954868679756480547) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 8264952079822667284510) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 116008409301012) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 6494019616045590200356) (lf 3490073) (lf 3490073))) (node (node (lf 1946329101) (lf 112159850332176) (lf 1946329101) (lf 1946329101)) (node (lf 117111747289221) (lf 7527082324569524437036) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1062965522348212272) (lf 15638257831) (lf 15638257831)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 10994736873683535806474) (lf 8265060162915189489688) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101190289) (lf 8855337974269622157364) (lf 15101190289) (lf 15101190289)) (node (lf 13577312605488510992432) (lf 6567779557548658819084) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 17043571204107) (lf 123158389325864) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 1144024264971190300) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 1062965519663857672) (lf 8120901705) (lf 8120901705)) (node (lf 8523833459) (lf 747687708834709540) (lf 8523833459) (lf 8523833459))) (node (node (lf 117108257235091) (lf 1008918479804039244) (lf 117108257235091) (lf 117108257235091)) (node (lf 11946770586) (lf 9150539910550412492830) (lf 11946770586) (lf 11946770586)) (node (lf 876645) (lf 129756533358700) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 8781695104366632828964) (lf 3309861) (lf 3309861))) (node (node (lf 88521357598865) (lf 9150593946049359642640) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486430125394151096454) (lf 9371864818334892130348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 1826872) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 7822131139562495524888) (lf 1351843) (lf 1351843)) (node (lf 5167996939) (lf 136351522422836) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 792721504474628104) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370119) (lf 954870333587488792) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234853) (lf 1116979577059786780) (lf 7315234853) (lf 7315234853)) (node (lf 1990867) (lf 7822347334334842257472) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 9395699724) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 954849988058611742) (lf 134702322573477) (lf 134702322573477)) (node (lf 679963) (lf 1044951121422778380) (lf 679963) (lf 679963)) (node (lf 3227907) (lf 11409817642) (lf 3227907) (lf 3227907))) (node (node (lf 10671546503) (lf 9150269686876188377104) (lf 10671546503) (lf 10671546503)) (node (lf 4362592313) (lf 1008905279020367912) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 104465013653546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 8264916047727113371672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871749) (lf 123158993305676) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 8560081958509419560968) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 112163272884252) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 1116987273641295900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778263) (lf 9371954907919625748556) (lf 778263) (lf 778263)) (node (lf 16443547829) (lf 130851414065166) (lf 16443547829) (lf 16443547829))) (node (node (lf 97316510998665) (lf 16107724912) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512784544570589206) (lf 105563719991326) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6510321741) (lf 122605076414478) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 1062977066146562152) (lf 3211535) (lf 3211535))) (node (node (lf 972865490711117960) (lf 900799095143464976) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1630403) (lf 98967589650476) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 122606955462698) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 134152364916786) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 139651063988259) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 8264952076524132401176) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714383) (lf 136355548954736) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017742) (lf 738678309214519308) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 1080962874132037660) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023623) (lf 1004392885984198664) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164312) (lf 8560036929110215540756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 1008911880586788928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 7822284265248361283614) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 1044951121959649300) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 93469494558756) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777399830) (lf 136349106503696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 8855247897879028072492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 14966718512) (lf 16577781927) (lf 16577781927)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 1008913528579162128) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8855392002071987912728) (lf 1417261) (lf 1417261)) (node (lf 13758963857) (lf 9371864822732938641460) (lf 13758963857) (lf 13758963857)) (node (lf 132507192107241) (lf 6494001588452941152268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593089371192508422) (lf 13087637548) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 1117004865827602460) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 14161084424) (lf 14564368585) (lf 14564368585)) (node (lf 16376496348) (lf 90170691354660) (lf 16376496348) (lf 16376496348))) (node (node (lf 117110136283269) (lf 1144026468625399884) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362444829) (lf 9150666011339979096094) (lf 4362444829) (lf 4362444829)) (node (lf 106994141370981130044981282) (lf 1728672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 134151425392676) (lf 3227943) (lf 3227943))) (node (node (lf 123705863954577) (lf 711652306021744664) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259986953) (lf 8855392013067104190508) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 1062972120760156228) (lf 136905372803273) (lf 136905372803273)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 9371657641756916432920) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 113262583201856) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 6125057697579801018376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 684626317392527492) (lf 1116999920173121560) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 105557411561500) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632900) (lf 9150539929242110165056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724918087124272316468) (lf 129751768203276) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1225005488064806920) (lf 13690830883) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134152566751396) (lf 1144001175226744862) (lf 134152566751396) (lf 134152566751396)) (node (lf 104576584825608356753915930) (lf 1099000914021089292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 1071953479075741744) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 864770297587531792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691323553) (lf 927847081589604392) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 1004399485067329574) (lf 7315693605) (lf 7315693605)) (node (lf 3244349) (lf 130853293113386) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 105563317338136) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 116562057658446) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 123158389325852) (lf 11476885643) (lf 11476885643)) (node (lf 26941055115281) (lf 13690830876) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038938879508502) (lf 9372026966613175435342) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817079) (lf 792721505279934484) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1116991671687872547) (lf 11879456909) (lf 11879456909)) (node (lf 8120639541) (lf 116558836432926) (lf 8120639541) (lf 8120639541)) (node (lf 6241755165) (lf 1062972117136277518) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 15839002732) (lf 3457297) (lf 3457297))) (node (node (lf 1946378251) (lf 94567664025616) (lf 1946378251) (lf 1946378251)) (node (lf 55531042054213) (lf 113261241024556) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 1099000916034355242) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 15570108472) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 878288798419763216) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061833) (lf 7822284261949826400280) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214409) (lf 7527136372163099492404) (lf 13893214409) (lf 13893214409)) (node (lf 1144046262788341966) (lf 87970325921804) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112711552835717) (lf 954870333990141982) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 954868679756480540) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 950356287525617672) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 801722101290909716) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15944596496389) (lf 1080969471201927232) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279021593) (lf 8855337962174994251806) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348696) (lf 14161182740) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 96768029491236) (lf 3440927) (lf 3440927))) (node (node (lf 88521357615247) (lf 7379562399781945344016) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912811079) (lf 7600959372857044434988) (lf 6912811079) (lf 6912811079)) (node (lf 66527500755017) (lf 122608297689144) (lf 66527500755017) (lf 66527500755017)) (lf 3424597))) (node (node (node (lf 13745036271623) (lf 1144021517400522768) (lf 13745036271623) (lf 13745036271623)) (node (lf 3020251173) (lf 9150666008041444212760) (lf 3020251173) (lf 3020251173)) (node (lf 16175079625) (lf 9371954894725486215220) (lf 16175079625) (lf 16175079625)) (node (lf 16175194289) (lf 6567806579146423091212) (lf 16175194289) (lf 16175194289))) (node (node (lf 113810124972175) (lf 954857689941966892) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171315) (lf 1117005965339246620) (lf 7852171315) (lf 7852171315)) (node (lf 16711950553) (lf 1004384090159480844) (lf 16711950553) (lf 16711950553)) (node (lf 16376496348) (lf 765703206855852070) (lf 16376496348) (lf 16376496348))) (node (node (lf 954862087049461892) (lf 1144030866671910996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 173726327210012) (lf 12080021544) (lf 173726327210012) (lf 173726327210012)) (node (lf 1876163) (lf 1004393987374891044) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 8560090982201348735014) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454617) (lf 864774695634042904) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101532535098123534344) (lf 9150593961442522431532) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117020816129425608) (lf 1099005867393450088) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 954846689523728408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551661581) (lf 136352327729216) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177963) (lf 8781388844198808289288) (lf 16175177963) (lf 16175177963))) (node (node (lf 900803498022609030) (lf 13086556188) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125901) (lf 123151745089564) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 9372026958916594040896) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 81373390077966) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956877) (lf 14228676692) (lf 9731956877) (lf 9731956877)) (node (lf 4228325427) (lf 7527046288075924013086) (lf 4228325427) (lf 4228325427)) (node (lf 1810587) (lf 122606285078542) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 11946688562) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560971784) (lf 1143993478645252112) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624206496) (lf 1144019866924613672) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906709733) (lf 1004410480183771174) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 1062946276330897456) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061863) (lf 116558433779736) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629901) (lf 139651802185806) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438324303) (lf 6493893502061884063756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 15944059559941) (lf 107212987236382) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416572945) (lf 16107044892) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023641) (lf 9372062998708729348180) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 1044923084413141012) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879587985) (lf 918841539252813888) (lf 11879587985) (lf 11879587985)) (node (lf 3825541145) (lf 139648580960286) (lf 3825541145) (lf 3825541145)) (node (lf 14832804045) (lf 950349691261059092) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 747687701855387684) (lf 3375385) (lf 3375385))) (node (node (lf 10671579275) (lf 9150359758868735950864) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 136350985551916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 116010288349232) (lf 6912794663) (lf 6912794663)) (node (lf 3457353) (lf 127556503011396) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 8855301945472603127860) (lf 15101190345) (lf 15101190345)) (node (lf 62129856946225) (lf 10738565132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891648401546) (lf 548904) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131954281685136) (lf 927851479636181020) (lf 131954281685136) (lf 131954281685136)) (node (lf 5973385241) (lf 1004407179635572744) (lf 5973385241) (lf 5973385241)) (node (lf 136905708437720) (lf 1098959680723943444) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46731190509573) (lf 954873085252239432) (lf 46731190509573) (lf 46731190509573)) (node (lf 12013887643) (lf 9150503881753393463326) (lf 12013887643) (lf 12013887643)) (node (lf 193520556818520) (lf 14966587448) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178789) (lf 1044925280483213348) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104918) (lf 9150485859658302554128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 9371846803936382615596) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 129756532932664) (lf 66528037642281) (lf 66528037642281)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 10200834072) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315234859) (lf 10603446300) (lf 7315234859) (lf 7315234859)) (node (lf 1080987069697327304) (lf 7527172407557188288576) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175145137) (lf 792710503989641228) (lf 16175145137) (lf 16175145137))) (node (node (lf 7600770206283894702214) (lf 1080971124496269356) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852204085) (lf 1117009263874179100) (lf 7852204085) (lf 7852204085)) (node (lf 16711884953) (lf 1004393985764278284) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544365527102) (lf 11141382182) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 204823) (lf 1144046259834699888) (lf 204823) (lf 204823)) (node (lf 69823350956063) (lf 13825065000) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 116009483042852) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 8707908129171172032550) (lf 3211569) (lf 3211569))) (node (node (lf 1008911880453079192) (lf 954846689523630104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490495625) (lf 9372062976718496792620) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 15973736558) (lf 7315742763) (lf 7315742763)) (lf 3260771))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 319523) (lf 86871619387416) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 116560312827956) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8781316786604770230280) (lf 15906726091) (lf 15906726091))) (node (node (lf 79791760605864921497911300) (lf 878307490654584856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267629) (lf 954849988058529820) (lf 7315267629) (lf 7315267629)) (node (lf 696403) (lf 8265060184905422045248) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 97865930522636) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (node (lf 7852171285) (lf 10603528222) (lf 7852171285) (lf 7852171285)) (node (lf 778315) (lf 122604942196748) (lf 778315) (lf 778315)) (node (lf 140203706269886) (lf 1044928582776586282) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10671562903) (lf 7822104113566684741648) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 17046683688) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1044951123033391140) (lf 1876069) (lf 1876069)) (node (lf 3227955) (lf 97867943788586) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 7379472332187444281368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 136352864600136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 8781397851398063046664) (lf 16175177933) (lf 16175177933))) (node (node (lf 5033271307) (lf 1597468) (lf 5033271307) (lf 5033271307)) (node (lf 792728653582860428) (lf 900814488306286620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 729159) (lf 9372026963314640552008) (lf 729159) (lf 729159)) (node (lf 136905641205941) (lf 96766553096206) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10805715087) (lf 16107044899) (lf 10805715087) (lf 10805715087)) (node (lf 11437512784544570687526) (lf 9150359766565317345310) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 999920077649821850) (lf 1004396184921784334) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3244301) (lf 1310776) (lf 3244301) (lf 3244301))) (node (node (lf 972865490711134356) (lf 8855148803294062952464) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 581699) (lf 1117009263874179112) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 14161330214) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 130853695766576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7084360455804573614104) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 131956428636256) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203907735759) (lf 7231790286609372577804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 42334217805837) (lf 10603487262) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333661736) (lf 918833285130780700) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1827015) (lf 950340894362599432) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 738671706507608084) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 954868685058244672) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 9150395795362336374814) (lf 66524816023605) (lf 66524816023605)) (node (lf 1040479) (lf 950363984912433172) (lf 1040479) (lf 1040479)) (node (lf 3522841) (lf 6567806592340562624548) (lf 3522841) (lf 3522841))) (node (node (lf 10478164980977407000588) (lf 116557896908816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172896167502018) (lf 7600869300864496861228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1062972119417978928) (lf 16577847527) (lf 16577847527)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 8855355973274968883224) (lf 11611234443) (lf 11611234443)) (node (lf 16174932113) (lf 9150485879449511854132) (lf 16174932113) (lf 16174932113)) (node (lf 1657386792662171696) (lf 738667308461096972) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 43431850270731) (lf 136352529055784) (lf 43431850270731) (lf 43431850270731)) (node (lf 16308936883) (lf 927853678659469340) (lf 16308936883) (lf 16308936883)) (node (lf 5973286937) (lf 1062972116733624328) (lf 5973286937) (lf 5973286937)) (node (lf 8523833451) (lf 765702107344224292) (lf 8523833451) (lf 8523833451))) (node (node (lf 99516071190661) (lf 1080976073842098252) (lf 99516071190661) (lf 99516071190661)) (node (lf 104465551409306) (lf 9371900839435329765406) (lf 104465551409306) (lf 104465551409306)) (node (lf 942181) (lf 129757338665068) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 127554355527716) (lf 3326245) (lf 3326245))) (node (node (lf 106113677910169) (lf 9371954874934276915216) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 9150512896649229615148) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 1071979319612260414) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 139650057355316) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 87970057486344) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122371432581) (lf 1080947480969109528) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 1144001175226662940) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 8265069192104676802624) (lf 1728659) (lf 1728659)) (node (lf 66528306159701) (lf 104463000387596) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26939175837705) (lf 13422362659) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 1008893184392364062) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 1044957718492545036) (lf 1007691) (lf 1007691)) (node (lf 3252619) (lf 96767761121328) (lf 3252619) (lf 3252619))) (node (node (lf 711652314142883974) (lf 711647907975233552) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592305) (lf 1080962874132037672) (lf 4362592305) (lf 4362592305)) (node (lf 7047258149) (lf 1071979317867429924) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 107763548586026) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 11208507526) (lf 9150359763266782461976) (lf 11208507526) (lf 11208507526)) (node (lf 130305886871693) (lf 131955086458956) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 96766150443016) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 113254932439068) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 12080021532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 974919) (lf 8855392031758801862734) (lf 974919) (lf 974919)) (node (lf 16443416757) (lf 738678309751390228) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731940489) (lf 16644333688) (lf 9731940489) (lf 9731940489)) (node (lf 4362543157) (lf 109961766567966) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 1004407180038225934) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 1071984265401319528) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 954842291477217296) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1004410480452206634) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 1044939574134423608) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 878285499884830736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 9150395792063801491480) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 139654083887216) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374758) (lf 747685508469276684) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835723) (lf 878300893987373086) (lf 112711552835723) (lf 112711552835723)) (node (lf 132504104607917) (lf 1116991671687872540) (lf 132504104607917) (lf 132504104607917)) (node (lf 1630359) (lf 950350789967396872) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466164280) (lf 91269397528596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 1008913531800387648) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 9371810767442782191646) (lf 35737953443865) (lf 35737953443865)) (node (lf 2089183) (lf 1044957719029415956) (lf 2089183) (lf 2089183)) (node (lf 3522845) (lf 792723698129174564) (lf 3522845) (lf 3522845))) (node (node (lf 10551960982613777399822) (lf 139647641436176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 9150395803058917769260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 116010422566962) (lf 15503777959) (lf 15503777959)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 1080943082922598416) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 9150539907251877609496) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079629) (lf 9150512901047276126260) (lf 16175079629) (lf 16175079629)) (node (lf 16175194349) (lf 8560036924712169029644) (lf 16175194349) (lf 16175194349))) (node (node (lf 9961593097067773902854) (lf 900814494413422636) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825639475) (lf 1144026463994478620) (lf 3825639475) (lf 3825639475)) (node (lf 16711885013) (lf 14966390792) (lf 16711885013) (lf 16711885013)) (node (lf 1999084) (lf 1044925284241702948) (lf 1999084) (lf 1999084))) (node (node (lf 810731505810817156) (lf 1008922877850550356) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557138461) (lf 9372062969021915398174) (lf 3557138461) (lf 3557138461)) (node (lf 1892581) (lf 1310815) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 792724797640802342) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454623) (lf 83565568294936) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 9150539918246993887276) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 1099000917779185732) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 10200875032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634004080183119200394) (lf 116561118134336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144620) (lf 6493992579054663139336) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7379382255801213173892) (lf 1144021517937393688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 109955994943516) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762089264516544363790356) (lf 9371900858127027437632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724918087123332661300) (lf 130851279847436) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1225005488064790536) (lf 13691805772) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134152566751380) (lf 94568603549726) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827037) (lf 14161117196) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 11812470832) (lf 3326211) (lf 3326211))) (node (node (lf 10330573011789929414664) (lf 1008885487810871312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624206496) (lf 1008911876090232872) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852564549) (lf 116009617260582) (lf 7852564549) (lf 7852564549)) (node (lf 3277117) (lf 134151828045866) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 109961363914776) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906480269) (lf 123159127523406) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574823) (lf 8781695088973470040072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13624500363) (lf 131954482479132) (lf 13624500363) (lf 13624500363)) (node (lf 35737416605713) (lf 13825064988) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777875) (lf 9150593983432754987092) (lf 1777875) (lf 1777875)) (node (lf 991351) (lf 801728704534691860) (lf 991351) (lf 991351))) (node (node (lf 97317584773257) (lf 1144021519816441908) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362543145) (lf 123155906297886) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 1071979316391034894) (lf 15101305045) (lf 15101305045)) (node (lf 3490065) (lf 15973220462) (lf 3490065) (lf 3490065))) (node (node (lf 2080595987) (lf 6641602564839673528336) (lf 2080595987) (lf 2080595987)) (node (lf 55531042086981) (lf 116559775957036) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 14161362986) (lf 7047274535) (lf 7047274535)) (node (lf 3375433) (lf 15838576696) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4764803079) (lf 107212047712272) (lf 4764803079) (lf 4764803079)) (node (lf 57728186064937) (lf 8265006119719660945432) (lf 57728186064937) (lf 57728186064937)) (node (lf 15101190349) (lf 7600923348458071916596) (lf 15101190349) (lf 15101190349)) (node (lf 1144045712696983758) (lf 882793497290637324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774698310208405636) (lf 1080971123556745246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131954281685164) (lf 1080969471201902620) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510288981) (lf 1004399483054063624) (lf 6510288981) (lf 6510288981)) (node (lf 13872496542763149099064) (lf 9002812830075578630164) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 29139004497941) (lf 1080971125838446656) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259563) (lf 9150485867354883948574) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457348696) (lf 14966489108) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 801730897383931940) (lf 3473695) (lf 3473695))) (node (node (lf 105014166282391) (lf 7527136352371890192400) (lf 105014166282391) (lf 105014166282391)) (node (lf 5302181895) (lf 8265042159511796252716) (lf 5302181895) (lf 5302181895)) (node (lf 66527500754985) (lf 116011630624824) (lf 66527500754985) (lf 66527500754985)) (lf 3473749))) (node (node (node (lf 40134925950983) (lf 89620398440472) (lf 40134925950983) (lf 40134925950983)) (node (lf 24741897609229) (lf 9372026936926361485336) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141137) (lf 9150666023434607001652) (lf 15101141137) (lf 15101141137)) (node (lf 16175177961) (lf 765688906225369100) (lf 16175177961) (lf 16175177961))) (node (node (lf 113810124955787) (lf 954870334929666092) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 1144027563506122780) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272217) (lf 116009215295500) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 792724804620124198) (lf 2089087) (lf 2089087))) (node (node (lf 954862087250813060) (lf 1080987068958376032) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 12885426216) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1004396186398179364) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 1044926379994841126) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454609) (lf 900803493189877784) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532535098123517960) (lf 9371954890327439704108) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1117024664621465800) (lf 15571083368) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3195253) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 1116976278524985368) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124504285601153092) (lf 139650862661696) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726093) (lf 90169080578056) (lf 15906726093) (lf 15906726093))) (node (node (lf 900803498022609028) (lf 107213926793244) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 131948911853596) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 9372062987713613070400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662517) (lf 1044923084010487822) (lf 16443662517) (lf 16443662517))) (node (node (lf 88520417992841) (lf 15033172003) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825623079) (lf 7600833264370896437278) (lf 3825623079) (lf 3825623079)) (node (lf 1827019) (lf 950349690858405902) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 104464342564920) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 6346391609265000529936) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624206496) (lf 954873077803057192) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443580645) (lf 1044951123167608870) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 11811618864) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 123155503644696) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 123159530176596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 78074720927756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 24740957921293) (lf 774706000279396382) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446953) (lf 16643981340) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777815) (lf 9372063014101892137072) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 1071944682177413140) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 927847081589604387) (lf 3422724115) (lf 3422724115)) (node (lf 8120639529) (lf 7084360459103108497438) (lf 8120639529) (lf 8120639529)) (node (lf 1810645) (lf 950350790772703252) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 8560036937906308562980) (lf 3408153) (lf 3408153))) (node (node (lf 1302683) (lf 9371720687753653223440) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 139649520484396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 122607358115888) (lf 16040927463) (lf 16040927463)) (node (lf 3539273) (lf 130855037943876) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (node (lf 1342096881098178570) (lf 8855337958876459368472) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 16174932169) (lf 9150449850652492824628) (lf 16174932169) (lf 16174932169)) (node (lf 62129856913457) (lf 6125057699778824273932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828891447050372) (lf 1597480) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564863632) (lf 954873077803057180) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510288969) (lf 950367282642059272) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521933528) (lf 9932570644) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46732801187861) (lf 1080973874818842696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752142506) (lf 7822347315643144585246) (lf 12752142506) (lf 12752142506)) (node (lf 15101304993) (lf 122608298491966) (lf 15101304993) (lf 15101304993)) (node (lf 3195173) (lf 1062939679261130788) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104910) (lf 8265060158517142978576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 7600977387255553949740) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 129757338239032) (lf 62129453998121) (lf 62129453998121)) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 810734797835190300) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008919579920498832) (lf 7822320312737077985344) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1085498367919587504) (lf 8560081960708442816524) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927820697673220230) (lf 1116999921515298860) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 1144030862041055260) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 950356287794053132) (lf 761939) (lf 761939)) (node (lf 14093884494345342271550) (lf 792727003643379754) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 188435) (lf 684626310076760080) (lf 188435) (lf 188435)) (node (lf 8523341855) (lf 14227767336) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 122606552809508) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 8781695105466144456742) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880453079184) (lf 1116976278524887064) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 105565196386356) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 720652915320127496) (lf 8255299691) (lf 8255299691)) (lf 3309923))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 6641539518842936737816) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 123157382692916) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 747685508200841224) (lf 15906726059) (lf 15906726059))) (node (node (lf 79791760605869319544422404) (lf 900827138058944536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416781) (lf 1008893184392282140) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 8855355995265201438784) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 1044912086343680012) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 12886237248) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 810734797835272222) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 1004407179904008204) (lf 680011) (lf 680011)) (node (lf 1148553160883421374) (lf 1062942981286101034) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10268893319) (lf 8264825971336519286800) (lf 10268893319) (lf 10268893319)) (node (lf 139650863194270) (lf 900818886352863272) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315726437) (lf 1044957720103157796) (lf 7315726437) (lf 7315726437)) (node (lf 3277107) (lf 1062942977796014122) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 1026919682161262724) (lf 7527046284777389129752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124504285601103884) (lf 113263388508236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177901) (lf 91268592222216) (lf 16175177901) (lf 16175177901))) (node (node (lf 2885804043) (lf 107215269134364) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907620) (lf 918828887084204060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 974937) (lf 9150539935839179931724) (lf 974937) (lf 974937)) (node (lf 136905641074869) (lf 9529917454) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11879456911) (lf 16107462768) (lf 11879456911) (lf 11879456911)) (node (lf 11437512784544570687510) (lf 9371720695450234617886) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810525) (lf 1004399483456716814) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 12751994942) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 9664004112) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 1144037459110920232) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 14966636582) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 134152230699056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061861) (lf 7527082313574408159256) (lf 31339370061861) (lf 31339370061861)) (node (lf 12322920488879339913230) (lf 136354475212896) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203773485263) (lf 8559955859918876213260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 80999653353768227677749252) (lf 10603749406) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914660876304) (lf 927840484519739420) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023647) (lf 1004384089891045384) (lf 2023647) (lf 2023647)) (node (lf 66528440295481) (lf 9002749779680795328532) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 954868679756505152) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 9371756724247253647390) (lf 31339638497305) (lf 31339638497305)) (node (lf 778271) (lf 1004407180440879124) (lf 778271) (lf 778271)) (node (lf 3375389) (lf 765702100364902436) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 7822230229749414133804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 1071979318672736304) (lf 16040911047) (lf 16040911047)) (lf 3440975))) (node (node (node (lf 10134610055) (lf 900827137522073616) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 7822347312344609701912) (lf 15772000427) (lf 15772000427)) (node (lf 15101173961) (lf 9371846808334429126708) (lf 15101173961) (lf 15101173961)) (node (lf 1657386792662138928) (lf 8707601870102859120652) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 43432789811215) (lf 11543085091) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308920467) (lf 954875276826345500) (lf 16308920467) (lf 16308920467)) (node (lf 8120901657) (lf 1071979315988381704) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936633921642) (lf 792723705108496420) (lf 1702429936633921642) (lf 1702429936633921642))) (node (node (lf 117108257235077) (lf 1117004868713644108) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362510381) (lf 8855446048566051340318) (lf 4362510381) (lf 4362510381)) (node (lf 876647) (lf 130856850292846) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 129753378816036) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954585) (lf 9150666003643397701648) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 9371873825534146887724) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 14161526846) (lf 136904835915977) (lf 136904835915977)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 8855148807692109463576) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 109964048269376) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 1044923083607834632) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 110511187370117) (lf 1080947480969371672) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 327708) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 9371873836529263165504) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 107761535320076) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1224988445433233416) (lf 13422362691) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322458773) (lf 1080950779504033822) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 1062965519932293132) (lf 614427) (lf 614427)) (node (lf 3260675) (lf 1044931881311469616) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 9663905808) (lf 1253401) (lf 1253401)) (node (lf 4362543153) (lf 1116991671687872552) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 14161313828) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 127554758180906) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 15436406946) (lf 9371720692151699734552) (lf 15436406946) (lf 15436406946)) (node (lf 14832738501) (lf 136353133035596) (lf 14832738501) (lf 14832738501)) (node (lf 15906480301) (lf 1044909887320424456) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476787339) (lf 116559171977244) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 12885426204) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 9150539936938691559502) (lf 581655) (lf 581655)) (node (lf 9150688575524852891828) (lf 747685509006147604) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 97317584773261) (lf 16644595832) (lf 97317584773261) (lf 97317584773261)) (node (lf 3825639465) (lf 112160789856286) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 1004410478573158414) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 15570567272) (lf 3375377) (lf 3375377))) (node (node (lf 2080612379) (lf 1008885487810969616) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 12751192120) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 107212047613968) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 9371756720948718764056) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 139654620758136) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317913796814) (lf 765699906978791436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95117487743109) (lf 900827138461597726) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833297) (lf 1144013269854748700) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023575) (lf 1004393985495842824) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466033208) (lf 93468420816916) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15944596496403) (lf 1080969471201902627) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023593) (lf 7822320294045380313118) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826975) (lf 1062965520469164052) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 8560081973902582349860) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613777367054) (lf 7084360451406527102992) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1004410480989077554) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 1080971122617221136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703019) (lf 9371900836136794882072) (lf 3288703019) (lf 3288703019)) (node (lf 15101173905) (lf 8855392017465150701620) (lf 15101173905) (lf 15101173905)) (node (lf 132507192107185) (lf 91268860657676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87420906365067) (lf 900827139401121836) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187621) (lf 954876376337989660) (lf 3557187621) (lf 3557187621)) (node (lf 14564368537) (lf 1004380791624548364) (lf 14564368537) (lf 14564368537)) (node (lf 1999068) (lf 1062939682751217700) (lf 1999068) (lf 1999068))) (node (node (lf 954846693886673028) (lf 1080980471888609364) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423172670111186972) (lf 11543085096) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1925349) (lf 1826976) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 8560081975002093977638) (lf 3326247) (lf 3326247))) (node (node (lf 106113677861009) (lf 774702701744455704) (lf 106113677861009) (lf 106113677861009)) (node (lf 12101532535098123534404) (lf 9371900847131911159852) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1117024664621465828) (lf 1062977070374420584) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 810731499300388888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 738665109437841416) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 900799099506311300) (lf 86863767650332) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 112155286634524) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 9150593972437638709312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114419) (lf 134149814779916) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 6641602572536254922782) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 14966423564) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 97867272749106) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560988180) (lf 1080943082922541072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953567408) (lf 1080969471201902632) (lf 12953567408) (lf 12953567408)) (node (lf 7852564517) (lf 122606687027238) (lf 7852564517) (lf 7852564517)) (node (lf 3309885) (lf 855780690384846896) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 112160387203096) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 131955220676686) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856897103) (lf 127552476479496) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7453250302387237781643) (lf 136352529055772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 14227767324) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827033) (lf 9371954912317672259668) (lf 1827033) (lf 1827033)) (node (lf 1040503) (lf 87970862792724) (lf 1040503) (lf 1040503))) (node (node (lf 10805715081) (lf 900825489529700416) (lf 10805715081) (lf 10805715081)) (node (lf 4362543129) (lf 131951999451166) (lf 4362543129) (lf 4362543129)) (node (lf 15101305037) (lf 14161133582) (lf 15101305037) (lf 15101305037)) (node (lf 3522833) (lf 16375873652) (lf 3522833) (lf 3522833))) (node (node (lf 2080595979) (lf 8264916043329066860560) (lf 2080595979) (lf 2080595979)) (node (lf 46734412128261) (lf 123156845821996) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 14966669354) (lf 7449927751) (lf 7449927751)) (node (lf 3408201) (lf 15972810808) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 774708755769425936) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128457) (lf 9150449835259330035736) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174932173) (lf 7822284277342989189172) (lf 16174932173) (lf 16174932173)) (node (lf 1974385) (lf 1044923083876270092) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 1144021518340046878) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131953275011216) (lf 1116998268757737500) (lf 131953275011216) (lf 131953275011216)) (node (lf 5973385289) (lf 116007603994632) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521933528) (lf 97866467393556) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46731190542357) (lf 1144021520621748288) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259547) (lf 7822338308443889827870) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401457348696) (lf 116010289201200) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490079) (lf 9002812838871671652388) (lf 3490079) (lf 3490079))) (node (node (lf 105014166282383) (lf 9150449830861283524624) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217785703672605851654) (lf 8855337969871575646252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 127557509644344) (lf 62129454227529) (lf 62129454227529)) (lf 3539285))) (node (node (node (lf 13745036271621) (lf 107212584484888) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403964965) (lf 9372062965723380514840) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174882961) (lf 9372026952319524274228) (lf 16174882961) (lf 16174882961)) (node (lf 132507057856689) (lf 8707628891700623392780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113810124955783) (lf 1008900885470511148) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639461) (lf 1008922871206674460) (lf 3825639461) (lf 3825639461)) (node (lf 16711885001) (lf 122606285062156) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529118) (lf 91270202982438) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 1144037463741677664) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 13422362664) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 950356289404665892) (lf 1990887) (lf 1990887)) (node (lf 3260715) (lf 11140530214) (lf 3260715) (lf 3260715))) (node (node (lf 864779649745617040) (lf 918817891967795224) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15638012103) (lf 9150666019036560490540) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621449416) (lf 1071986468652433516) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195235)))) (node (node (node (node (lf 1597579) (lf 3228021) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 1143997876691861528) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249052438445024641036) (lf 116561655005256) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726061) (lf 6494001586253917896712) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 286748) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 136347495235612) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117540287063797563540) (lf 8855365006862502707272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 1071944681774759950) (lf 16712114405) (lf 16712114405))) (node (node (lf 97316511015049) (lf 15033720928) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228325415) (lf 7822194193255813709854) (lf 4228325415) (lf 4228325415)) (node (lf 1826971) (lf 1004392886386851854) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 127554087092280) (lf 3211529) (lf 3211529))) (node (node (lf 88520954912905) (lf 86871082516496) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953452704) (lf 1117004865827602472) (lf 12953452704) (lf 12953452704)) (node (lf 15638241477) (lf 1044957720237375526) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 107763951239216) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 131951596797976) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197523471) (lf 131955623329876) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735787) (lf 720657313635139596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42333143965709) (lf 774708756708950046) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695639569) (lf 17046683676) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728711) (lf 950336496316022792) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 1098966279941685268) (lf 17114783987) (lf 17114783987))) (node (node (lf 3422740499) (lf 927847087293972544) (lf 3422740499) (lf 3422740499)) (node (lf 8120639513) (lf 7527082316872943042590) (lf 8120639513) (lf 8120639513)) (node (lf 1810637) (lf 1004396185324437524) (lf 1810637) (lf 1810637)) (node (lf 3424537) (lf 8781397866791225835556) (lf 3424537) (lf 3424537))) (node (node (lf 1269907) (lf 98965710602256) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 7084360466799689891884) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 950367285326413872) (lf 16577798375) (lf 16577798375)) (node (lf 3375437) (lf 129757942218856) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9597689991) (lf 9664225296) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966025822242) (lf 9150485864056349065240) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 13893181585) (lf 9371810779537410097204) (lf 13893181585) (lf 13893181585)) (node (lf 62129722695729) (lf 6272631652368769122316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 918828891648401540) (lf 112163272884264) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 1080973869248479260) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1044951121154342920) (lf 8120967257) (lf 8120967257)) (node (lf 136905708339416) (lf 107762072190996) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 83417800140907063963435012) (lf 1144024269602144328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12752142490) (lf 8265096195010743402526) (lf 12752142490) (lf 12752142490)) (node (lf 1013431976714764448) (lf 122608701145156) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227941) (lf 1098968476816965668) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843072142) (lf 9150503874056812068880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 8265060173910305767468) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 130856849883192) (lf 66527500509225) (lf 66527500509225)) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703013) (lf 900806791724777500) (lf 3288703013) (lf 3288703013)) (node (lf 1080987069697327248) (lf 9150485886046581620800) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8255348851) (lf 8707655913298387664908) (lf 8255348851) (lf 8255348851))) (node (node (lf 927828394321764490) (lf 1144021519279570988) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325255864341) (lf 1117024657037197340) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 1004399483322499084) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 801734202898137130) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 253975) (lf 5829855753602429288464) (lf 253975) (lf 253975)) (node (lf 12953575583) (lf 15033172008) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 950363985986175012) (lf 1925283) (lf 1925283)) (node (lf 3260721) (lf 792726996664057898) (lf 3260721) (lf 3260721))) (node (node (lf 8265006124671624741008) (lf 1143997876691763224) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15638143177) (lf 109963242962996) (lf 15638143177) (lf 15638143177)) (node (lf 7449960523) (lf 6493884492663606050824) (lf 7449960523) (lf 7449960523)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p28445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9140cc51198a7e1bca88bc48721a13f9e2a28fe6a207139c8815115832a444e29980bf0e971cfc3a581c4a22343d4367510f8d161bba886c14d0329436e26f85410a5a155c3f787f110621b3c86d90b0a21714f43795109817e0712883c40d0a4944163a7883d0396144437c5103832e405436751018a62055c87fc17920d93f9e7f381caa1fb13bc0d250fb8a9a1c0a87cc51b06bd43de0e59053a0a60e427fcc0911ff143d67fa8828a1e702340448024a1e30b441cf50ef8d221b3a876c4850762124a875c83f0f1543a61e887d9907e1f6425950e78d7e1b042c150e5a1120e4283cc51120f1128627784a0a1c70bbc77547a58f4e1e92870c8430f93205c3e450df80fa066286ec6ad207d436e0a6868b062943660ab8196a1af02fc72d50d589be14b42ab413f864a0cac09f82e0a1a7153c1c28fd6a1a305a425050cf89c643362ec86d2a197122c29250c98ca2359a861c5e92186160a863c4af0329431603e8194a187186c37550c18b42088a85ec54f217942fe26e8554a17b0dfc7eb504b890e412a85dc53d094142e629680aca12f1e6c3d1883f0fe21d3c3f790970395410e2439042a16f02b40bc87f303961d663d38758a16b0c0c7ac50b3905a1e32858c52d09c202b40cb90af8fd642b6416873ea1571af435c8582a15312cc39d883f0fb1429e3cd87a3107e1fc43a787ef0396140c2ab5051a0a220f240fc825103d42962a683830e05423e847874e8d13122c34447078a9a0e1438350a3890e14ec250449d890e12821dfc3bf0939428616a8f0ca13f121c24e509d8fe21fba7f4c7490e7902767f481968137026c004809ca13714e4377505b8bd2416a7fec5bd0b363ff284cc6330ccd425e2548556a12b1a643528582a1271aec2a686970d3e1c04848c63f0c86160a847c83f0fcd423635886dea11706ec07781d8a0db136c242906ca1131fbc3f887a2a10f1f9c842c83f1079420e08381c4a10314fc31286f0a0ff151435b83790df141f60de854f1fae0d7c0c482e8a0f71f9c7e850798a8a1adc1be86f8a0ef1524830507587ea41ce3e887b790761eda82fc4fb20bd1f4e41687d2a0e314c4837c48509aa125c7fb8fd0a0db125c0cb906b8fa220ec39e50698e9e20fc3f38556a0cf1aec832c54d07021c0a831c7d110761d42830c4f320ad417e0f28185034941762de8700a0b71aec2a685e50b0618fc38050598d2e1a7c2c147578fe21d5a3a4c83b0e91415e29c855ea0ab1fbc3f88830a0a71d3c828c83f0f35413e3a7883f0e8d41360c28fd6a09714f427684a0a09313b436d421980720862823c53b077e127a2e6c35109ce06622e5c5cd0b961342822c60b0c99185e2c98616a02b20c43a1c7f10e852efe05580d481bf166c2f740db81b6002c06f4b71977e0cd45b847738b92182c80a47678c02029a2b3c5c32049158602b82030ece08ac2b08567042e1eb4053476784061d9c3b48835106e1d6c3b982170ac6029a033c0f900ce13423cac80f0f2909862de864c814f029c13050438a6a1282820c0af04d140fe29e86ee8f5b1dc43ad443b8fca1eb2216c42d08761492404c65910110eee1d1849107750976053825ca07b180412f503b8406165c1818216a073028408480c684bb080c136825ca06f13ac2684ffd8cd617c2370c0491ff91b6636c84bb0dc120164128804a06b07040df8024a06714fc377503183862a8a817c109058540b60df835e8e131c240034437886e10ac2924781906a1e023a2c1990e371c6c3a248098bf216c430a856b101220d43fa43cd87520f32815c5bd0bdd40a63d58821901e2082813c2bf16e940960348230901b15ac3b488370fed1c5e38b880c8ed720d43b3470d8416012c2d682268b8f1c343b5444f8ad61c5c3ff406b875601ac22785c707c5408e3028524a0431d9c41a8778a03f082c2d586850452003417447878c0e09a2388c7110f0d40761d4804b0b5a0f2280dc3a9009616b41e54771906a1dc280cc6070c61405e3b48783906e1e0a80ac231002609a2393c7e50e4d1ea641287a8a027082c02585ad04491d7e412875e8ff31c343fc856aa023182c134500f907e1d3a806c5a50dd504062598753105a1f6a07fc0ff00260402805c68506161aba804c0530b6a08aa5aac0b50a492d4e2e486030ca92c4635986d3161f0e44415882d0f3d17de2fb8b0916aa176c5a947bb902e1eea2fbc5f71622176458745f78bba177c5b545f58bee15b42fa5007858228fa802c23f04663862801c54909e6157a800c60b0c9d3ffe0dd80249ffb0ea424d85a90799182630485249ff713e40d34ff989f206a27fbc7e91feb20ec3e84ff38a6212540e28ff18fa61d2e416874a9fdf14b40e285551fdb1d2441d87e88f97101c20f47198e321f2a255c4b109561be2329ce1f1c52090c71546518ca615d43284feb83323fa63a7883f0e753f9e37c81ab8eae1fc442241a1835612f40d04fe5831206e40f04fe38b3a17b27f0c62b0b053f7e1608fdd817e04427edc547035e3f4a7ecc61f0c5a160a7ebc1bd03b53f56273833f0d9d3f4e1bb8fcc9fa3150426a85290aad3f3e7e78337066231727e7ca57065a29327e6c17f03953f2e295841e9f931504270855a9f8f14ac2a9c541015b13842a940a9815202b42924fc58afe15bc023822884bf081c12f4fc3828e0ba27e0c2030431) (ReplayFast.packedGroup 6 0x2eac3c683750e0628bc5fd8bef02f20554298869120d91e3645e8a27035e151c7e9817f0d6a1d3c3a9883f105a1cec3e7878d17d60cac514823d0b991f4647985d5038e14e416e8a2516de2eb445e87d0944f0da45e64a258a92157c4dac47903ed22f61a7834d14591f4647984e909a614e423982dd0baa2eb45b786ef21021a2c3c386b3117a1b3c5128a29144e20a42428531076220ec3e884928f0f28b48808bec8cc714c41a0c15720d90b765d688f30baa2f4416e8b6f06820dd488f8bbc8683152429c913520c207c45b89133136a0d048998539226a15240d7854706d21bc45e78bc11796184435d85dd0e0218cc7e986630f0e1d3a5e1c07f02292dc62a4906103e214e489a846108da449c4da837717850d06233845b17850b765b78bad11e62f442a490610a7244d40f885d5178a0b748998f9d06822dc25e2c37b0a72152483081f1226a11842369127136a2f0e0d78547178620fc3a781cd01ce2eca5e1c72f06d22f145e180e71fb943de2a390f69c77151c1c8879b0f3e20fc416874f1056072c5eec4b10da52f465dd88f309ea152429c855f03e22f4416e8b6f175a44cc1a78f9c97af2f4c5eb85df1f312f4e2ed8fa097a317545d688f30a8e2dbc239846108da2f444dd8bd917ca2f8415d80e707a2101c89d8fdc97a3036c47984730baa2eb40e38b6f13660aec5ee8bd317a2039c05f82d301fe38ea5eec2bb228e2f72895d12b022645663dc882d0e612f7603f87b50e5e44ac08a80bf17b944ee22187c50e5d44262999108a20b20ac868c82d102541a615f8fa097d714c489d48f38baa2dbc8828bad11e62fac515834d02f23f6c3a7883f0e7641a426d8be921771a8481f5069a1b2065c5f4814d20a713b485d4beb91e62eb4882836920d213542708a29144614f489a48f38baa2eb488281af0a8e2dbc27d88f311ee23e41b48bc90d4644745f883351fa60ddc15e905291e7441483484d50baa2eb41b48bc70a5a13ec0d788f321a22fac2a38377212e458a868cbc709f6195c8ac8beba2be434435d8bee91e7441483484d516de17545d68369178e14b427d81af0a8e0dec84b88f322c643445f59161866a45828b1cb6f16e22f2c8b0c2bd072123ce5e384fb207e23d4479911ca2bf13ec36d4bc78d461a845e350698baa41a45d6515d84160c4a8adc6df0b821342834c52d035e41a28accbcb179e153435d8701228a1b5a8abc6bb0db5452e1d883eea0d3151c8348fd2a27b0c4c89e8314a20b452c5db48bd86f61acc1a7854702f2139c45e91048e27001c3f28712a297452c5dd51558a5a06bc85bc547216d454e35690d0a2a30d740e09011841e40428a7c179032d1286243853d094145360e084110a49452e5d685d50a8e43548a4c7e7228f20fc3a78fdaa28b19ac376514382f228828a0c9bd017e2f8a7e6c54706fa3f3289fc2591c3944f60238224a27712140ae8691092d133626681a2a1431eec3a045d58baa428458a51398bea3cba89bc0db017e3a0239bc7a70e6d38961a683411445386e71a8e1b047238924dac36913691f1641f87c4a26b1a8c37750a1975a2dbc19a90a0a2670af415d89b8a1432dbc5d690a103d6449c1698f9ca1432dbc8508479224e0b4c78650a196de412c85051318a7244be2a481e709ea157a3c3c83f1021066e10787868327066c2548192a177121c85d45558a5a15042038fdd0e5e1ccc41f88170f8a1fb422184a50aa944b624284d902ba1a442988496877f121c1df5047890e411a895c5df09c601fc894c3d107e5449e15d89b2902b205c40a5121897a133c36d511b8a7e189437547ef8d7a179436b43e389a21b5c2f583e28e7f05ec85845d58baa1cfc58a478b8a82448239fcbb7175a0e140de835f06c21cfc88f8bba8e7f0b7c893854121aa1fac416873f0fde1fc441887e7107e1e2c5b7834f09be288435a911b0da5449e108854d037a0e140c281e1015e09a43058704a23f153435d87028bab17545de4f978d161a8c3508bcf17de055483645d58baa2eb47cb8b14a23b1bb488e86daa1771a8485d504b857a2ee27cbd11f176e2dbc5dd83352096153c82681e316de0b4c1bc89b305763e5a88fd11f176d44963cd8390a247136c86c511f96de0cd488f50d1890e14f486847ff830a153c0f181d90352069407787fea23f2eec88f904b8a8a28840bd836921622eac0a681570d46412c5da511f8a5a0dd45b791230a8a26cc15d911f0721448e0f18f24a23f1e8c3f887ef0ab1194e7b782590ca54476310861b2155436e29f86f08fff058487945d5977a2eb42ea8b15037a0d7c16f87fe91830da45d547ff86f21ffc5b748bd907e1e6c413873b07221b4c12b81988fff1acc2a28bb7069e137c86a87e70fde20fc3f8878b0f4620c41c886d3047e0c922eac37516de1acc1a7854521b622f44608b2109be43543f387ef107e1fc43c5883d0f4620c437c836907221b3c36986e30dca16242ea823f0f1315ac09f87ff0f321e2286dc37516de0d3c2a281bd223a20fc3c5911f0d660da45db8a21175605ec19382df21b5447e1ba854516de447c0f19122a23f06142a28b6f0a9e076488f9123869e26cc5db82bb2243439486a511f8a8a1acc0788b6f069e23a45db822d09be43543f787f10f4620c41c886d30bbe095c11f8baf0122381a88ec7e721aa2eda88dc17b0652)) (q (ReplayFast.packedGroup 6 0xfcc24890c6a35f05e40738824a35b0e1487d51ab802a05b28d4c7c90ea9469e24b81950d1612bc36c85d107e546961a5819709621b3a8d1c5330e921f040e2850f083d468689686912221467e220919d8a1a1bda8cdc5110df14666807908520f341e47e651978d661bda80ad189202a1e1a8cac1bd03c1464e00d816ca3230fd4839d073092540460579010a31f1d4c3e38824a31b462480a8fd4978f1acc37c46098d162f1a226c609089a10523c3c33f0f0d462e0bd8331033146260bd833f0331461e1e88442a30b17848c1c7dd100546067fb8492a2ff14b42ab81af0fce403c0e4504f838a413c0e4517d8762125420e917b8f861f528bcc4951fea1fa42ab50b98a5e0ec485c84948e331104330871910311ede1f787b7083945de0c48024a2eb06f40ec51738ba21b728b8c5a9079143d687a8492a2df143c221516d8aae3fdc24b516b8312052a8a9c6090c9d4516251901d063144ae30886eca1ab14cc0ab9123076220e2868c7130fbd0fae1f587d8a163167c1e450a78cb211025eed0ad0fb6139c5ee9122a00b41ac0ca4ff3a00a1b2a7f7c7db1fde3fcc1d7868b0945425e02585ad0451402682a82e0a00b12b41f74ff38bb21b527f7cbc50fb617641f784ad0da520fe89587009077101c2204839a0d6125241bc639088120d63858724905b0cec8a2406580ca1342415c7c50f7d20962a19152903b13bc86848178a8242c2407c541214d201e2a090968ffb12147f947fb8a823fba3a7c4d70e9d1fde294906e8433166410c47f58a824352053c205014d1dce10787728fe308f4802455b848a40220e6c54703990b862a0855a84c70824170422b840a08aa103c20704c50ee61d183b8877b0e8c1de42178406085a10dc2030435110e2a18442892f121424b4493890a124a2acc5410ab11be62a286f883a3151c0e841c98a8e07220e7c547039d1bee2a286fa8def151437b46ff8a8a1bfa224c5430891111e2a184468883150c22044458a86111210ac20304291ebe3f887ae8e6b1fc439a470b904a1c2a390c8250e411f7641b87dc8e1320dc38447e5906e20723c8c8370f211d7641b875c8f87205c3e14733902e1cca259c82d09651f6e416882a8f6720ec3d947c190761f023ccc83f0fb51c563cc87148fc71e6440347b18fca1ec2391c7e50e451ce640787388fc320d43f043d7906a0f5a394c8350e511b9e41c86e68ad71fec2b547e18fea15aa3efc7fd0ad51f763fb856a8a271f8c28947db8fbe144a3d9c7e10a2512ce3ed84b28f5f1f7425943d78f5e0f5a3d8c7b107ad1c563d983d6800f1c54003470f8e1e001a385c70b000d42fe2a090bea2d305fc0e5c54703950efe275853b077d1bf62a286fc9fab1ad47ea4fd38a8e3f4a82ec54d20b923ce27c88f2a09b153c82650578a9a415a3b3c2070ecd41061079040a04b0834812500b8b56402a80fc30b203d459e2e490008453082c11442278416089a1e2c3a907890f2e1d483ca829712340a542238416088a112c20b0449088610582208abf15242af4231841a08c2117c20d045d08b6106822c8947121c251449f890e127a20ac3ad08290f1e1d483c687930ea41e44269841e09a2228c54b08a11c062a687008e0b153438242e984220ba27e1c2111f85077e2a781de83b3153c0ec4fd78a9e3f5a0edc54f03b507762a781dca2cb1afc3444567841a159a7f2c54f1fc9430e36d86d90fde1ae486141e18a9e07828b1c37517d5454e0e4850f088545160bd84e1015b15040cc90af01591d162708fd10e8a1fca8a1c4f7227717ac36b5133826e026a82ec6c120b944ae354869b2121449e30d90e6a1a306940d4816321e5422e2a7908a8e7f150419d873e8f7343443dc50d987a21f2c1f887b78f6e1f02860c5a10be142e683983eea0c3150485c5051a1ea1b42077c0ef01e20092516c4e706a602042ef8a2ca097061486945578a82155a71dc33d0d6a1b3a712d0150da52fb62a481e720992fae2a3817903952f5e10590c097a3176c71d4bcba0a20e425e3c14d09392f1641687b89783451436c4b718d461bb2513c621144d1e9e2ea83ee8e9b1e9c3a64a2d97ba0662513c61b0b0523ce0c281e30122068a477c6d3104e20f641f8545107a1be2476c54920ad1e16412878491d7415436948e9817e3802460c6a30db522f635186d88fa301fc895478d867a1e1e35a86d28e9f177c03f83b107e91c0e27791528bab1f143da44d38222094c0874495890a125216ecb6f0baa071c47985490a722eb416e84d320c213cc89a81f7144a11d471287030f0e1d3c1ba911f06d22f3a3a7c179035e151c0e5874f107e1cec1b486ef17822f1c27290d88f0f2eb416e88f309a614e489a836914451c0e5b78e25035e0dec38182bd228643da381c3691795134e2698b6f175a0b7445e85d511e614e40e387030f1a13c42fa878717b22fdc2ee82d51f311e1e26988f30baa071c29c8bad05ba1c0c3c684f105aa1e1a3c6c54916de157c0fb813b026e11d42fa8787145a2f645fb80810bba38aa3c3c5f516de22f45eb4703a0962dba269cb6f175a0b7445e85d511e614e42a481c708e6289425d84d309d21f4438188c10dde1bc4345869d0d561e1c3c687010cd619bc7cc85df11de23b48484703917a1c0c377868b0d3a1aac3c6870111d223ac848478d945e44045f74703917a) (ReplayFast.packedGroup 6 0x471c836873b0e7a1a2c80787490f82483459086ed03d2184431289b717be02fc0e2850f08452c9e0bd925d02ae14c4836868b0db217ac5ea90d522362f7a515c37f072d26f605f87fa9187230c5d648f782ae205a461c8c303d214c44d9921516dd230e0bd8b6f0676448c39d900f241a2c5242cca031771215e5518be914062eb45f888c302ae14c442b88f911ee2fcc5fa817b067e1ad48e3906d0e761a2c87586ed0c42449c87d870106ea424419382df22c9215e593817b0a62055c42b885924b6401242cc8590706498c85687eb1fa12166345885917f60cfc5ed48598e0a0e5c33786ec90af07a442b885902f626f4515906d07062f025edc53122c6448a5e0d0fb0d16449c3764b278a6207e41689083237e2c92461cbad1546280c5f48bf1118623e447b8bc117e9230e5d68aa314062fa45f881570a62230c0f49257137a469c0bd8bdb0bd61b6435191d11f2d230e5d68aa317d2280c5f881f905a2420c45fcb27117e230c5e04bf18a622fc45fc906517ee46fe8e39163a15a1fac2ab5065a23e495c832839316461a2c8b151a780fa469c85f5163835e055c29884970f9e403c8a0d163072d420e920915490031f841f388010bc5280e5018bb4a09f002c04a4be7a21e1d3258bc539221d280e5d68aa3162e280a3a6c179035e136c0ab8531200a125c3e787d7201e1d3484181c897cb1a2c8954be189ae45f258bcb1714412f660ab85311456443c8364b1789b6055c29c853103da195c5ec8be30d6e2c5c592833f17c12c5e0ab85390a6205ec89a86ef162e1a2c9284be389b6055c29c8531241a1d447fa91bf0ddd2f6629c81ed17b222fc4618b2717ca2f8c5924be58a7248ea5eccbd90a722f8e26d81570a620cfc35a8be1a21e47025ecc17909b6055c29c853113762f8c5f08bd900fa443c8024be1835e119c5f0845b017e413c5f24be382f206bc26d81570a6207d49338be722822f8c0e287fd07621d1c5ed900f08b6486c0e45267a23e41941ba868b20c7072c8318496937714e40fa885710b226ec4de923b89e648ea5f3c46717b6115403e8be707a246e2501ca03176949960aa834b102d40660aa8331102d28be02180d4940740645f48aa3140628845d68bb7145e0cfc5dd4a2f9fa21fac85681570a621fa47fa84970d16065c0bb81bd06fe0d840f090410c0e1bb2515c33f1375280e5d681f9140628ac5908bf3238e1cec807908520f2499c5fa4a039fa21f9c842900f175a4994501907924ce28ba932cfd10fd642b45d6817b24ca498c933c38102760e5a932cfd102ae205c3f39085201e0cfc83c8b24a4c7471c5fd52398b361bb28e8c331179d419636c86ed0b361bb435d86ef0e0214fc8e85019975a2a8c5f4853120ca4064515815702f6498c34586a3247241b2931c65724c5406629886571fa21fa47fa9265092e05340ab815d14461a8c18c86ed0b4e4062932c6570d16498e80c86ed24c3166c36c525f8ba20abc33452578706447a80cc1bd06fe1bbc1b086ed0a7e4062832d06514562c840ab8179035e495c3a990ad24ba065a92bcfcd20ce2fd2832d06524ae280a832cfd10fce497c842900f20f2419435d8a2ea4bf055c0bc881724bb0cec5b7525b80f62dba92bc15724ad49663c88370a4af1cfc5b75255a352111a929c15924a30cc4836524fa48a1bb25e0d0930d762f0438051a78fd21fac7fa8bc5215a469a926c331032d492e0558268a4933f44923d1990fcd491633b86d8a4870eb4292524186ea0e5a91fc07f022548f62948556a11f423c7e841ab83561bf291dc6bb0e02455c36f86f10d3e1a5c2de9222a4730cc45e45237899e078291ac07d0bb24052919c5bd0b3a160a832d07920ca28ba918c60d016a09a2917c17902b20cc40cb906d0e76140c8078fcca45b1e3c85987572457210483c5229808608a238ac6b30d9d001e38a800695573f5455552278b461aba912c5a32447180c2c15221a0aa3f528e9c0e723a6111290fc1c703f14876073810ea437039c5f3521981ce072290bc2491f392fa690b8a2909c22fa290bc4db09aa28aa90ac07b10593b467cf84911da1192632486470b05484e24e909f0dd6059c908c5a50791483e2ec84e30d66151420383d10c7211043e387c923f2210c28486f6a41b06bc7e6520b835e072a827c0e7209d4826249917b084d20ae4158422a33f1f1c420919ea3f32f1425983f302ee47e23d7c7af106147668ec81c8a40f3f7432d8422a40b1fe43c952038eb220ca7f6cfed0aad480641891ffa13a155a8fec6250c420f228fdc3330d9d47e603881a8a3ef422c40e51c9a3921fa28fac50d084547ce3ed8bc51fe547c684e8558a24f188489351ef8d721a228f6c3d1107547ae29484d5076245e28f4c5df0f19479e8478556a3cb1aec380509981c2042c84c8450a3c713ec0d351e18b5a0f328efc4cf035147763e487eca3b706140d451d9895e110a8ebc5d10d95475631c8447088a12bc8e9c50f039147463018630a39f02fc1d890d8a39b0ebc345909ea3971d240e251c9817e468a8e3c17b067e448a8e2c3af083d470e3e488430df941d61d8852f20ea12528e0d111092d46fe3458496a37b01141e451bb8882438437b51b982f2039c0ca91b7a15a463a8dac4cf03b546ce1e880e72366463a802d005092d46ce5e283f2a3632f141f850c787ea))) (q (q (ReplayFast.packedGroup 6 0x302c4e592c5188d32a619e8ca9180e4ad461e4ca9a59a08d47b24ca7957a0cf45ea8ab893c31bb434586f10a72149c28d90fb0d7e1ac488f835f1f8639147e08e410bb6278411c8ec91882057455e49e19c862af465389e102ba3b32653c0bf195241bc6534e419576390472ec9c9017e30b2720ce43047239040ae8c3e9c8739741808e429f8330242ed8c0a9c8b39145c489a9171e2a445c58edf817e2f5476cce6f063e3a32722cba3174a05747648e451f821d8c21d8ed91dbe3924241841b07ca0ee276cc2f71db12e9654f92e715352e8e5d28ba325cf0ccc5ea506f82ba41ba935d2e724d54bb629f862b0de14b9e9728f4521f612ec35492e707314a467078ef9046e3bb2935d2e505ae403687d856f0d7e1c1433782cd24d53f8687d92e50d821afc3828fe10de21bb4355900d0526411a7f0c62d1fc239ca7a2d2e521f61b0435f870504d64a447f0912725da39ce09980da9cc7398c13982891ce5398e7a282791cc54bb6948856f0b4e4bb4978d2ef1e960a2473c52ef84f209cc73452ed84d609a405592e905ad4bae0b78318a5d304ec72d82891de14a46135856f21f61afc935c6f10dda1aac823926b25214036099900ca5cb43ec38292e521cd399e733827905123d22733ce7704e6399a973c389059607bc42b52e58c06182c82386f0a5c743ec360822ea5c3411c37752df8016006c0b74bd589be2f527c7cf8f04e63d9296ec66b01bd4b6e87c86f0a5b3169c11252d7852a0e5a722c035007200c472252d5853e0e5a8a8c2df21f24542969c55725a30454967c7370fe54b3626f92010da14b2e05f8114a5930cf495d515185be1bc49648397052a4542964c2df06b94b1e0f988ec844716ac11152c582ba498a961c59d0bdd393e72782731c9545f60218220a2a31c148a8835ea01b43ec26084bb223e153406d853f256645f2354c53d0d52403484f52c19ea639a41438f66a57f396c799827d1e154af61228f38a577137c2ed92b991d6155a95bc01b02e54ad60ae9050a56702a45f180d4a5630cfc1998a30a55f169c11152ad808205ca955c16d004a0ea424f52a989be155a0efc53d03bd4a9e29e86210d521baa952c445254713fc2ab52a18a56155a07ac0f701ea00928c1d1830bc54a7e0e187caa53b011c025849ea53715e42be864ea53315bc3274b2382fe1ad426f837d16464a5e923855683bf1bc40ef86eea19b04c474046098fb642b4304500989be40248665295840a08241945293902a1992948c35d06be0704134528f8eaa1f243a9854701ce0f4425985070885472e8e58750a51b1d4405f853323954a2e2738196a51313a429a855ea46b139c91a460989ce18247ea52878a1a1102304c609032d49be84f926f09394a167ec86f0a50706f40fc5281893a427c0a3926f809205b2823c51b06c106ae1be81ab24193ffe275904697c70104022849e81df49bc07741dfa24e20fa077c0ef03bb49bc0ef81dd03163ffa3efc04317c51ec6283840708121f643ef80550f6149fe2f187e30ec949f60f4927b86fe0e6a93cc37f24ef06f41af5275837a0772939d08f22d141567ea905520c149c60bc88f6a2c749c41789162a4e33ad41808ee8a4df06e40c481daa2db14a48b6516b837245aa936c189217949ae174801b04d13f863018fe0a4d314fc933c62f0de1498e26a8531017e155c3fd87e90a1e1f047fa842317ca125a4ddc17b137549760bd8816a4b700ec06b5257880e1112928c68b2205468626c91a0a49b189c3785227837e0ba28bed0fb0d7e1bbc91386f0a2ef062c8bb4837880e0f4441b50a7880e429c8be523b82ae136c91cc1af0139486e26c84e314b546d61788326a14b46d42af84bb21491ebe3d786d2a36b146c1c191b5214943a62a190e8a0a313648288496a413055c76043418a6205ec1a051d1835e2faa8e7c6270dd944468888492a37f15ec31851b9a4aa07428d3c52f076248228b1c2ef1d5932d61e88cb4a1ff1d7c39250b58c4e0ab2730ce6104fe09cc1448e709cc342d473082791e8542d613782831cbd421e2bb86aea107011c832c5ab04513fde29490fe8b83137c2e04fab8c4e0a9a04ec179013a2faa7cbc049079932d603e91b897f314042ab4bf78dfa421c2ab4bf582fe05ec50845c189b2139c53443ff8a5e125a1fbc3ff07ee13422dfc5c10b7e13425f9c529092d29b653684e119692fc6297842322f6125a2cec59d24712fa6139827f1f052c8659082f321692c865908f6a97cf1adc461c8c30aad2f8e2d382a304512f7e0bd819697b70df46384bd9876212525ead2010d9d2f0627387db215a1b4c2588196964f002c1344b258536066a591c5030a023f9a590c2ef1f552c761338582963713c42af485790ae2ed258cc09b1c0126ee0aa8816937302fc74549b7a1f61c1435f91272122267635586ec917f0554926485794422eb442b8aa3140626dc23984db03da07d4298846d08c222fc4ce8b1916362c7403e91ce917f2f8c239853909b6055c0f681f50a6222fc4dc8b25163205ec19f906d21aa1a2c88d8b1a937305e45f38bd8917f14e40f686c5117e26ec3a6868b0db219d437549b783da07d44dc8b23162e1d3242bc8571441230e41e87e690b33fdc896485797d22a8c42b88c310b105d60ab8edc82e305d400681709187055c2988bad118605ec5938bf3067e) (ReplayFast.packedGroup 6 0x34ca002cd651abe164c1dc400384d6152c2a4854f0006105c06884810cae0b141c481fd1aca17e430b40038a96152423e83fd08f500061758ed30542345c3bc82af1c8a09ac15380010eb61d8c3b587710e46000c0028039004e0c3421a854b0a9211ec2b183fd8cae0414163430d80e2152c2628549096e0f9420184350cea11fc0828131023602140288d1a804f09ac3bc830d07ca0ff4013430d8aca10d4186456584d60b1c08285638a96152421a847c861b152c2a4865708f5009e81e8cd1080236ba002c0270c0236b2001c00105d6011421c85a507920f9400283fd0005000617582150002085a001c5a5008a10e41e4830d0c021d6c3b88002800b0bac1f283fd061a180401580050f5a08521fec58d0cba16c493f8216800b0f94175802b042a1d8c3b287230fc600142c6865d0b62178a002c005061b0fe46d7400587ca0114103809f000a021412fc10501ad009e2a5854f1b5a1d9c1038d2f013e00147898ca71b35000e02284390792097c66883fd1b5d00062cb858d0b3215942b1858505d6009c0008003005600d469f82070eea1e143708d491bda0c341318dce8dc310e41e48cc70dc237cc44d8ce8998f331c1fe8d4c8ef3080c135877d0ef21d7c3b88219042a085c000802b006a16142b1858d0b2e164c69c829b040e34fe6d68d3f1b6610e424d8f969a7335446f742a19b960a841498d168543372c6848de905d63b4c150875b0ee2152c2a6854f1bf20b2c166839301fe43241358db70ece34e26fcc54d0a9e0e1a6f5c11701fd344e03180249a1315342a78cf3960a0df45c242a1840609ac10c8215042e00ac01a858d0b2e164c7aa8d51054234246608cf31ef6344a6a8cce51aa237e46f58f7b8936258a7bcc05704553dce2a5854d0cde19427aacdef054234327a2c0ff1a713cc62e3822a9e2716e41154edf8a96153433586509877152c2a6854f167630ec07389cc9da739146c84ecd80ae16d41154ecb8a96153432ac60b0ca9391672282971a2d3a1e0d7852d038939167228d169d07069c0fd4e6d86160d8a731c5eb08f939161518e449c8f0dd41b04e458a3e14541b18e4386161bca720c54b0a9e2c140738b7a8cab172432a4e1f86120d8a70cc54b0a9a385632b8650995300c410a4ca780d2040a192c3251bb236f41258d7c97eb13d42af4ba589f61b7a192c3251b82093c6bc4325848e09546c34323864a12c41914ba38c0e0a548204b9f80ae16d4163902104552e365c68ed306023d525c6c2f105de3b121a3c155068e205a501c68505d105260a482e885fb3b0477882fd1e4925e6276853d0d42427a4b8c63308a1258e1fe859f007e0f2a47ec4971fe2442247dc4d7234d23d62cd85a30dad239626e82e09013161c40448e389c617648f948e18c72211437b84a7095a155c8ee8440908b210c42287c9213a1104252855691bf18e441b86b72385226e01f859f07fa0f22449c6070b4e0a6431848719e623c4c32f8f2c90ab0a5c02180dc8d530a64957409397121aa400f857d01261bc442a8397059a21c242ad0fb223e024c3768b890d521bc4345853f0a72006436086b10462149c1cb88930596248c497801f0022035c470889b11be3b7c42a48e1a59224aa449c57d003e21c613490468127024c29f8b890d5215cc2be88930c620e5c435c295208d024e87d84bb01264b1c4388b890d52184438286330d82447c1cc839703de0abc33792dd1256007c00880d7125e23ec4b188b311c621ac05f85db067a3a1a049cb890d520044011801f003243ec25d809321ba4aaa049c6ef11261a2c5c486a9223e024c43c897891271c14337839690f3224419f88e48127447c2a68b890d520eb487d84c10a4a06f443886ef0d1600442be857300321b0432b863125aa08c49618893072e0b2c04988790bb622ee45d8f5b1e7a090470c48bb917608d41268e22917738bc11b8f7490f3215447088bb11361d3443c487197121aa42be801f0c5e09a443848e592de22441a088b490e318bc3778871203e0d72438c62f17121aa43088011003e21c41cc80d5025e0e5a438d0810a9a2e2435483ad21f6130429286ef0afa008c8a886c10d7e133c25d8705223e23d47318e6105d20abc1cc90dd061a04ec43884550c9d22de273853102ae125c3eb871b238d1f4607387d09127224c4b888b717ea239419d866290e318cc94181a700e2248c47e887112e222dc29484d5017a4b4a47ec4df11f625bc45a886f247a02f496848fb89be2e3417048f9902a1fb247acb890d5243ec01187050c661afc25d911f071223ec47e835d05d20e641cb90dd055e280c47a889d258e136429888f90aae2e3694987ec879b14f429f83cc9713083c108835c95bf16942d486ec952b2b7c2ed8a94970f2a742ec8a9495232e342ec8b8693c32784125823f04ae384a4f0ca9104a208e470f49b193622782548d2bd1c2927867a982891d0126c613f82831cd11aa635483969353003406b46a9a5c6454487d86c10d7e1ac425d911f25ca16142ce86a91e8a3f8480692ed24d63f6416586f10dda149c29c868b0d5616a42d589e11952329c4d48ba3174a057454889b1173e0ccc82849b1817e26bc97389b095233a0c7e18e4693532e244d48a91017e3a42654cf731cda3cf47bd8f791f86106c76581c306022b12653c5390a4e329c6548c41185e)) (q (ReplayFast.packedGroup 6 0xaa370c26906c51a26108820f06c518660558b248ab708142ad46178aea09a2300cdcb04fe36422fdc04325b117e62b782248b33135494b4585825e07f22b1c5a10ac3010c112451d9b2236dc1368dca898b048c07f43fd8b8608ba192c68104c5086e10d8cff04fe33e210dc289050635e2106c01304d100ee1448d90807300ec6b783890071081e2d0811c82531524264854f096e3a0a08ec03d044903461928d7d19b209446ec40a78aea18c2051c98d1332266c5918994810f021c10d4027867648ea000c001004e0abc0944027804e00042a6854f070e028c05385610716378a053cdd31b0208d4127824d07f9028e051851f05220d82051c0010a3e145418680d10532390c1af40538b9208ba013cdcb00a6047400082eb0a9615341668651014e081c0518ddf1b1a009c6f88259058a339a013c5c3046200642a5854d0ca2083428e821f053e17bc30790950b0a009a051c2eb04d600041c4811d00a6029c10380a3053e0a8628a86f0814735d426280a2840f0bac00080a70a9615341668651071209ac10980a3040e158c127824d0541158e6d584c5898a1d9a103c2071bbd029e2a5854d059a1944165826b05220a5414980a71bbe3634103c24f049a37c412e8ce6814f36442a58549040e37740538d04840f152c2a4824f049a081c03182310b8634340538dee840f152c2a48cc119ca029e01885f90b26086c3b287170c32105c23f40a39a56347c127824d1a6209746614053823a00042a5854d00a60b2c166865101460a442cc85631a56185c69140a385d600042a5854d059a1944165826b014e158c6958d250c02028c691823519de0a7468f40a38712028c26282068ac7152c26385490a9e12dc61d85630c722cc461a88c1164630e2053c38904d634d46d18db10b320a7c6fb85fb098a029a30bc2351a3d16666d18ddf046a3632029c54b0a9a16646e380530ca1166608e8d2700020c341c4826b05d6145426287671b52165e14c86f0898b1ddc3ca8370823b00042a5854f01c203fc1658dbd098a364c120811c8b1b18e455a406980d208b22c2c4c70acb0b9434444c58a96153c2628d2701fe40942e18dc11b7a096408eccd5023a3562262c4c50aca34c42e1823100c634ac1298cc28acb095469544c58a96153c07f90250b86131408e8d6104aa356a262c565098a33822b2c25704a637622b0c54d0a9e158460e45638a96153c4e48b3701ce30da2b0c37d06f22caa262c25504ae33621fec2a11b310c961928259049a361a192cce1049e332a186c325098a0ff46de8235049a0c32262c3251af235f411d82531ae6097466543fd8466091c1248d9704ba3362186c3251b26097466a42c780c608c2162c06304590b0e1c98d6e825304a46d38dcb1bc6094c12a82a199da018c11885c31be9097603182178b8608c2094cdcb0476378a029c51524990006029800102520e2413582170f2a1dfc1618dca842f014c1c4826b05d60dc2094c54b0a9e04147208f4480030004029854b0a9e0b2c1c980ff134e390468d400180a60e24000826b0a3e15342a4854f06be342410b871f054204a412e8ba71626455450f42a18a3e0d7c684836100a60e24000826b05d614541b787930ebe32a46c082991c850a6e5918a7884bb063c2a5854f038635746a381ef0612067c07f8d8119b634b4018810700a2020a10bc2eb0eba1e44654836f1b02070c1848d468253131c2a4854f096e2c145bf8b2311822e0a08dcb0516fe2e145918b8281a3147c1b04039827600e2029c05316e9031e26e8c7c810f43fc06340539ade00e409d803b9bc60e3c6e540398a92153c0fe402b8a3e15342a7838706bd009e11880190b0500160e18a8e8007014c789400184d60a84000800305d63b4c01582150eba1dec00282c71c3237ea002c54b0a9e04140858f448007000415082af1da639141758003054e0a9413580271b62339c002826b007234d42b08da30076021c6f8858d042e1d6c3b8825c810f018c20080968073152c2a78dea804f152c2a78edf004e36bc67080391bd634c201ccedf0a9615342b08b531b3d009e2a5854d0b1a085c3ae877b004e334401c8cc30ac22d4c66740398a96153470a854b0a9e0b1c01ac10501fd009e2a58549086a19b4096847e80070004769826b05d6000c14d8d111dbe34342c682170eb61dac0138ecb19f5009e2a5854f0b6a08ac027805719de02bc081400380020a841578ed31c8a09ac17582ad006a1d743bd826b000604141638e1919ce00160948d66800709ac2a5854900060b1432b8e1919ce37dc32f8df108021202001c38d0a9e0e242a6838f070e374a000c26b1da60a8468b82eb0ef2000414d8003004e04b400240358406086410a8217207600d42c685931a71001613582a105d63b4c68b877900020a6c0018005004f339432d82c5071e3362002c26b1da60a8468b82eb0ef2000414d8027000a0b12013c54b0a92195c32d865d090210046f74005854215242a78389071e07f46ad400385d609ac01582150eca1c5c3b18723087602ac14d877900060f940028027020a046c16380850cb6014469940278a96152423f8657058e042c2a5854f1e890016015826b0a96153c20b80d10866001416380850cb6013c0288026800b00ac2a585490a9e042c00281fd03f20e240c782c5010e196c027802781f6) (ReplayFast.packedGroup 6 0x43da3f0c7e1103517e602180ab052e17e4134501784c6405c1154bc1829a2f0281dc5cd0ea5386e1d88e1b23d940de5f180d6a00f1f9c8038fe6a04b12fc292502188521492806c35114611e3e8d887ea8eaf1ad40bf83270f1e42743ab900ca02b391c4138831201e4274806cfd3200f140c2ab4ff38d6a0ce41bb817f06561b4c1c88b9f039d3fc6803898087df176427187db07de12b48674fe1955a055c5184fc1869e4aea7d8c34f05760e427bdd20f1915386e70d8f7a9a6704f46994f9787623dea7bec3d10f5d3d5629783b10bb23d527bdc4d90a5e124a7a2cf450a493dce1608c4481b30a5c06c4f6385762dfa7aac4e31ea93d7e355869d0b053d5624987d51fea1eec4148ff2961f2c3c3674f4596aa3cfe1b0860d8c1a105276fc4e920853b4e15a8bbc8dab14bc2ec8bd91a0e3fd42568829219d0fbe3ed8bc50daa47341f74ecb8f3e0e425f5c35109ce1acc1bd8bea9d07189c3794e478d6a0ce43674e438b3617b23b2c79f0b9b0d443ed90ad21661e1c7ea87650b9a0c9c1958681027a390a722cc45057a2dfa721c263202e156a3c1c7690f06098a6aad00f210a3552720c6b509ce1e6c3cf90eb0fb642b41938fd505ea065a71ac6f10dde1a6c7ec4e1b8f921f5270cc6cd220a19826fdc081033137e60218d969bef177c78f4df586023d7a6f9c5730af217ba361c5790b021b0c5c34df18ae615e42f64c7d8af20eac2be83ad18f937be26c91c0930b286c03f89849bdb176c7974deba10a1bf26f4c04b23c1379656f83c49bc741749614ddf8ade15d42f74ddd808e089a6ecc5a30ef1374e916837d064d2fae3678827201e42148cd8bea9b9f0bcc7d4406d845a08bc03685ca9b9715c48df4dc784fe3d9a213c20b041e0a92210c42109fe109a6e2c2f11f5137063568d669a1b01ec2ed8d0c9b7b195c2ed8a909b6f0fe48584db386660cfc5274db18b4e089a6d7c2cd073d36b60bc91029b57039c2214da989b2139c5354da78b560a742b04da382f2486225bc4b70a49367e2d185a50945211642286fc9b37169c11440d9815603621cec2d10739366613283609b2f16ac1134d31864e0cac13185bb1a61364e3a9922a9b1b3e0c13f8f4a889b152c1ec844c9a57177c29783b11a55362e1c087049b0f0b341cb4d8187020e626bec4df0aae1fac3ed90ad234935e635a91fa9aeb0ec48c085569ae711441ec848296ab15345aa83609acf359c24e4d6f867e453a6b3c4eb2289359610583109abf17648fc49ab8bb2176c4d54d5d8012002c07c483d86f620f42548b109ab7101c07381c92352110a6acc50123e920f6359837b072243dc3cd8511107935565e3851117d5354627383510da5349e1998d269a9b3d441398f80970f0eac24484d0952b2a542ef8b869a93032c06780249a5713646954d4781be166c053414b85c6052a2f9c56f0aea17ca0a5c183029513362d586ea897312e42664ccb89223ec261bc091199630da69fc4d921dd34e6242852f0f6522be45788b1004934d683983ee9a671a3c34682631a631c442b546cd8d9a129c36a4d2f8d6634b631c86fd21c2495a695d0f50da9349e271852f07621a4488846bf8d7e0ba2692c545210a1f642848bc69a4714bc5ec4b9f847e2e7a68fc52d252d346e35a92c8917f05ec45f4d1189ce4632686c4e72029342626b90749a0f135c85c46d189ce1b423bcc6070ef129b62e08a6c8f0f139c3c34d0589ce46221ebc3a507ad333e2a68cce893716a424d48558156215267fc03d044133ee273921a843313cc8ab42038406086267cc4d50a5245e2670c18519c11806274860099ef13d49634cef83da4292676c30f210533a6172916499cf18e494386fa99cb20543344ce183ca42f266dc6bf21221c12226c487206d02c629280b108991b4635a833f0da133660de854f0a7e149266ac1e3030a06a484590f299a3101c8c34ccf89120eac27d86bb09a1332e2bc85730be611dc2f74cc789d214d484f4869818a21a2661c84f116222ac45480c111f51fc63f88e1b048a094479f4ca789e614dc2af44c9899206a263ec64d08a130ee49589e18c7224c23f8ce351efa08dc7b147b993c21ee43f88f3d0492388a61bc3a907562e9e27c840296a712c40e54b2585960e7a06ec011003e035423880dc9137084c1458e668fc70d6429247858a621e123dcc9e11c563d3c11b8f6e8f5b13b424f4791a11e072a3c2c15d035e418a3bcc2950c611dde0b783148eeb1a8c27d91568ee324ec1d889488ecf25ac4af83b112e51d961a8928a8e471ee4334471787a214cc27283b102ae125485c87cf0f8a429a300c535093d126e24d83ca8a3f13d482b42a18a3e2eca015cd550386345a000c001054200ac5b7451f81ce26ca186c5010a2242da015c02b0c010a86015830c825300ac0008039175a04a410d82a11af209cc1458da90c323712150c02b000200e45d6812904360a8413782851aea18646c542a1800200e413f8bac8253000401c8bad00560a841128043008e00f409482c39ab20a0c67b42a18a2a16ac377403b80e20452015c51f0056391c6f482c31bf100ae000802b0542181c134800b01564b6401d8d811a0e0a247b98de50a9615345d98bbd0c7219e45dc403b85421c5c000860704d2002c96c80ab0076345a38bc0010a9a153c58a837d177900ae6b7839306aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc8f683d10f4d1ffe3ff81b919a90d261a48aa316462ef40d784df1756024c1ba91a521ba28845da833f02ae02721a4d10f06922dba887d1d314422a8c8d28093177a137c29685570fd61f6c3598859176a14f488786cea3a72a8c8e0c17924c946966708b1507022c8c5de519f8a5a155a893c157154512ae1bd9085201e12aa643c7c5201e321a7fbc2bb247d253e3aa894f0f9212942234d278ab20b8427f91268a073fdc3f385029a47135469347b189ae348a282c5050f611fbe27191f887c71fbc1f14609867e1822863c4e5218d23f629888fca323121c959518d89c647ca8c5c4d72321435626d90d4a2df136c917500589b6401283ecb8920f92e361988b8ca1df179c36b507b86f618e437d501782fe405a6d5cff720f5140e07390ef05c2140c27f84a5039a46a46d5512789521f32883c5030ab11f3607387cd08892e768cc8b9c895707340e78511095543be2ac8ff70fcd25061988940a19705643fb4bd98d6e3f3428587d896a71cec8c5482581ce137485f83d10fce2f643e288248df7403c84286fb0dfa14445a94b9d8fce15624d6c9ad00fa2e72858c5e70dbd42be8578194a147123424582e8a04b0cd41c847e18fc21a4a673c6fd095a339a803c07b200d0c36270817906fa1adc94b830d0a063f9a80bc6b71fcd405627690a297e713545f9482d810220b2803c33b033117a62f486d89fef1f1480780e7039e0734257916e9fe705e40e74fef89be43ba7f6c30d02f2137c3598d55200d3df60bb81a681b3010c06c42b1a1620ac22dac0e124ad0ac62da82b09ef7104405b4f318912490a5f9c68b17e537ae6f587e69bef17643304d65842235926afc62f0de51d5e3488d788b6b0ce426f817f06ee203c1c882bd056e0b8435a817f0fce1fac80790eb0fb6073c19586d306e6015c2da8f310f250ac626f901506720ddc3ab868102fe203c170833906ee0e4435a817f0fce1fac80790eb0fb63f4c0e78ff306561b4c0da8057056216d480b4d278a52124a64dc40d204a114264cc03b034d32462438c8f8a96441a1e1c3c3093d323607391d499133ffc1df814d24a12f0626f85d905c21fac5e08fee8997132c0374c8781ce474c257844699070ae43344c8180fa044a5ecc755201e1f243f392a308852e4e865858292a7101c07391d8929f1d5480787c90fce4a924a5c6f10dde1884357494182b23fda41fc36d17591e3e3c790be87a720fc1e990f508e22f6249ec52d1fda3a1a41fd1c108d60f4e8d390f50a8e478441f91f509c60f4c6428c8309ea147c23c84851912321c23186b319020f4431c8d5f233d0f4e8fa883f234e43d48d284f50a3e11e435a846307a6349c64a8f7b19210f4e8d391a509ea47d428f846321ea11e441f83d3129617644a7920f191624f44a091de929f1ad42718547192a323c242817f067a3df21e9d1a5234e118c87a851f08f247d4271883f0a8e324464d8953129e0df40bf83d3172520fe8f091a721ea14f427791e923ea20fc642851f08f20ccc6448c8708c60df41f78c810f8e21041e88ce6907f47d487a91a723c247a441f91a50a3e118c87a83e50d8a17d44a583491bed252e271854702fe2e4a41fd1e123ea138c1f290f5234e47a4277853d08f205fc35a883f19320df44a58827231a35e24a5c4e3191920fe87a91e108f2252c4a691f507ca469c29e883f224e1bc241fc4ef0a7a20fa8fad0f5234a11d460751e989de1c0c62c8c530a3e11e423a8c5f18b63144231920f18a9216642c8fd0a3c315448d2483f907e484a8e1c639238620ea789c5bf0bdd203678985b91019477e1be83d3867a0f4a646cd2507a2119464651cd8976477a8d2d1cd234a138c87a91e10a5a155c839c7eb0fb641cc5ba51e1a34a138c87a8ad125421fac3ed9073152547762e88660a34b469487a91c1182e11dc29691dd1a3643d45ba51dda1ea30623c6c5db0f19473687a8c16a38b443c82a449782ae125a712c00f004205b25cdc4e706a6176c712912297272e6c5cb8b930d6620da8e0d0f5181d336e9538cda97b30f945ec51a7a1ea469a8dfc15723d534e620c8d38a34f469c79251b189661faa41bc8370c72101c1e887c7237614242594cdb99b643ea6bec52902b21a446be51a7867a0cfc50c51a5a1ea2aba8bcc6b5067245e28cdc68b1c8d3f8e0a3804702e5390e82e8e431fc61baa821d0431e29126e024849aa31b1a2c84f849d009246268fe86f2a1df209c8778830a3031f9c47251799fb6480c8675165893e45c424e515187a223948a2c7e70f8a20ea888c3691819442e8ff87a291df1acc47786d30a024802477c6b311dd44160238220a01b0d1480650ffa1ee2ae20b0ce111de208dc77d414b82c2052a87bc369180d43d619c8f24a1df421484e9062907b0af42ed883ca1931ab476f50b98d163b7a85bc1af02aa0272858c34509be0ddc80a82f30ead429e3f58fc6a14b011c6cb508f8d5a442a6e0c53d1b81420e1e883f0a0eb1c0467490909fd716942d1909e9a67428489447cd8f9a1d640e44d2b880e47125ecc6c50bea3cbc2ec85df172d1ebe0bc8feb03910f4e29784d9090a05fc35a85470bbe34ac83987af104e20a41e990eb210a3fd41938bc717b21b94699507389c647a23fec0bf07621ff2837c1af0ff9418e5fc8bc6829706fc0a55043871e3c9281ec37702fe) (ReplayFast.packedGroup 6 0xcbc5dd84f306d22eac0d7833706ee3f4c91d8753176a42b429a86a708ea12745d7814d077b13945ef420382f61a1c4d9832f177613cc3c28baf09ca01f4101846d08c22ec45d98533017e1ac486c8bb5075e25e2101c9b3065e2eec34381d90f0a2ebc03e84e50aba2eb42798bb905b20b042af841708aa2ecc1e887a70e62045405d86b104061ef438d833721bd080e5da83d122520fc42eb85dd075e0ef46638601087633b43b182031ea51ac61e8854309ca12140ab8531200a0654345873b0e821f643dd86b122e644a23d3c4e5178a42b41f88195075e05340ab87ad17691e1623984670abd1a1e0ec81f503da26cc58a8aa302f21e141978bbb0f4e076455181ed162a06bc0bc81f5136613cc272807d0d0e115488a8bb08f4f2a8c0c781d90712215c0a681551dbe1a9c5d54687936601f42728179176648648d9928f0ba24232197c1d9065e07d40f689b3162a2a8c0bc86870f0b2ebc239845b08ce2ee45d98fc517611a1e19781d903ea26cc03e8aa303da2c540d784e7067e1ebc1508461246a2ee22bbcdbd0ae30e140de8360865f07642b881eb13662a8c1978bad06a211b45d880db137115c6197818f136a0762197c32f175a2ee40ec8aa30abe07ac58a917908ea2eba2afcaa317622ee45d689b305b20b0489b432f975a2ee41a8846f13660b641608f9c83b30764510832f08ce14dc5d784e523ea2ee4237855f136613cc22a807d17762ecc2ec83d122521ed480787c5235e2c548fc8bad05b20b0478a432f906e2ec40ec8a21177241dc5dd87a7136614e49448b1b176a2ebc2ec807d224e3422177c0e121c1076629c8bf4823304bc08c81d885cb136c0bc81af02ba027417d878481bf0dd41c980df05ca311c1c0837f18922cd435b817f16fe2ae4906875321660bbc3518c0685df0bac197832705de0bc477590a51d6d0b961728cd4837706ec0ec40df87263c9406f86d905ca311a06fc39301be0b2c5db85711e49037e06f86ed053e19dc16b40df8aee0e4c18c8313029a037c66a8571176e0b345bf8c451bda0b943438c469bdb1b646f68c4699ab0e4c79246878ba2248c48f8b711fb218bc35e85e7185641248af8c21187a28f40408d08860b3b141828df48aef301c1c98577180e3354376829f0d0e2eda66acb21180d15de4ec80df1f8515c62b891ef180d15c61728c4704d62ae41c0837f21ba33543778c49166a30f451e85270a7e06bc0ab8c2b1f9a03148e542e5867a2dfa06fc0df05ca2eda06fc0df188e15dc2b88393059a2dfc62285ef1bd90b961728c070d0f0db455c40df8d0e1a1436c85770ae2037c36d84f70cf617c206fc0df0dd947be1978b7e81270e040494d99804a40d46cc518b8762462a4cec621133946e61e880e7237146f60f1904a9abf14fc6af406b89f61aec0c2854f03ce2fd428b851b09a2479403581d8a053160c2f786998d320b948f744c583ae13127abc6b91f853b5629c91349d870dd45e342b19fa606bc1584ebf8c4e2dc241ec34f10793abe8f487e6832f05ec19f81969ca318946cfc5390de11e3e26e83d10f1d1a96352926081a7033406980248873367c251849d087213ac8de49d993b23adc17d8ebe93b30be41828f22935b16547284985930a26b4040807b13b126164c28a5a9d5b0fe41e2463184d618c2728c491077640a434a40df8cee037a726c0130016025a725ce4b1d663ab41198eae9c9739340e18e4a9c9b070c72882331c99399e733830106060bbc76a4e679cce0bc41828f569ccf3b0c1798ec69cbf399c147827b1cbd2f7e19b8bdea4ff07c45fa50df89ca437a935c37d11bd0e0e1c18092837306e40ec526583e62fd2928c7c5201e06bc4a95243830e078c07881d89ba71adc6e9415f827a057a91fd23f1d920bc47ac523f86020bbc76b523d89ee13cc2415237802a006c07e522f83de0e7a915c5290a5614b4573521b89be4ae2909c1ef1649481e8839201a59e04426dec385037a43ec38284cf20220782631cdb105520882113c03d0b42089a548cdbd1522177c63151ff9f421b247d34ddd861e37728fec00b01f9470e8e192c09e8b0e140de854d1e8902c6058923687e712a425783f2a3f706f4383901106c1445e2779116a3f307b447684bd217947d6236883686932edc5dd8349162947ce26f82e0a3d31f148428444a173053485c45e98d7a1ae42c190590bd1478632291e4a3bf181c1b051d9802608c28eacf4d1eb608fc79d51d383862a9a8e1c27f05160a2473f51a58712467619c8fcea21f1adc19551078a56156240cc81110321f1484e855905c213fc2528440828b05140b650e183ce06148ba444787120f4a222c447088a12b48ce4d278fd61acc0bd83790b99112664387e7220e349a0e6c1cf039a12bc258850f0a22112487086fe9f8b101c0738533017e06bc0e487cd0ea21d543e08733240d3b6e14c8d9a9d8b3b6c1818ec499ab1bbc28d853f0dda13ec36d86d9099e1af42ce8cd503de0e4c06d8fc50cea18c27e2c60706c6398410381a706123f1266ac4cf073e19dc16b8ff90be120de23c89b317622a8c06d90d68f4f2ee43d38bbd176211d45d7910f1442335427186b30a8a0f4441b91c302ee05e41ba8fd71629443e23a8baf09ea483c66ac46317651e9e5dc8bb10a3e415c944847519f612ec5da8baf0e02118c2ec83b10c66)) (q (ReplayFast.packedGroup 6 0x235e97c894f11ae226448b83a9002215f4011857912da25e429f8471226a192c46a88cd02e618e40ae8ee08f5b0ea4008802309da14ec84f92b30f590e2e1c588f68f5b14ec3d652f98afa15e48f284710c9d4bde0ab8bde929f0eb42448cd8839314b40d780e7129e321c0e452f583ea4a22979d1c712c14b66275853d0752004401192d9093d2786313867c92f727844bd52ed98763a7a973c86f08ea25d2972c2c107213fe60f181851ff14b8e4bb84671861435e06b90d6a5b34b6484f52dd875200440118601198e4b66356816c9e5b3cb474e863901ce21ca94dd29b11d94b561d88cd4a53712ec94d8700a5a713d40f888ec9d37055c74d52d18c0233b466352cd82ae246a963c4d51ae9397e94d91e49137226c72f51e7a3ce482a4b6c3a912f2234a459d2c7116614c44b64e3981ce38e2963c52d0a524af2667c185199d075635d81d5170d4b0e236846712b94b061d4897912e525b61d4897912d94af61d480110046007c00c8979115d110e03e8442a5731a2c10c41d5a23e075483b52b5875200440118601198e4ace353816ca557153c0de8f30970f15242798b86a51b15e400c82309ceb07a48cb4e65835e4a3490545158a2a145c2df42779cca39d413b8e88a54f146c37852a581ce1cbc7ee52a38a7a427a824c17920914a7609880daa51f13cc36b528b808e08922ebc6a30bad47f600491fc8bab39ec732826d1ce9110e1e883b1080e420c2ea84428f871f0c20f5287a50e285403e8b76a50f01ec03f8a34a1fb05a487e525f9e0a49561d48978a49f18e479a522186763c9289ed15d2279113e40e8c3c840b08142dc844ea4030d7c134857b05d147d61238f70a32f0dfc1cc501982f64062757c6391d5d437e1bc817b21be349439d5125817e23ea673c2c106f2339c8924765867e05ec35a83790eca0e427dbc1711db91eee31c8fb68e870f4431c9287232d0fce03e85d9219e20bc41887bb0e860fca8f7c2351f3146e624b90150fc316543f043eb82f61ad43c383eb1a09127619c849ca36f05fc916910ea3671a9c76f4ce7a10a1f1431c8ce6a35f0dec0e651a78f7e108a0ecc34503b1073631c844501ce07328c5c37b2475460e347868d2305461e0bc8fc49fd305548848fe9218945e61e8863901ce495490c5173a51e12cc2859218a29f0d0c0ac914e8e8f06bc3a39108a18b13948624f978fb21f3c7cb50e381ce0f440bc91b721bd38e605f8e38a0cb4a74832504989ca01f48d94ee38aa203fa69ac4d707620f4469a4e25866e0d0235cc4010905131e77c824f1dc510ee35e85e50dbd051629e848712f21a8482986d920920ea42cf80491c4a131c35e86b9028a10ec2c15033a066372a861c6a3249d401e8718f169d8b0b447624f058a7a13b435090c29e0307bc8784eff8c7e183a254cf7504963db21cec1ef073907260e487e70952155a77ec4e1117d3bce2708ee582f6401a648c53b1921342604081571a1139ce1d88e329c9b14bc8c54e09a55e088c37649b5835e46e2411c9b525111a56271928e8877408c37543bb84f63c0430891731dca1a541f28e4d1e0616448bc8f0904d64afc0218563050a0bec11282211e0a3bf42b686c907763ac41848eff0d021a4c411843b063a3bcc73983b9005a0b1c7044e738c2209ac95f82851dfa105c73943bb8ac63c1401b83baa2f309ac2d5822500864afa726d1731dca208613590128d2b45cc772861104d61a547828563257d1a568b98ee504d6184434a8ced0dd91a567268e0922e63b9413590131e060fb401691790c223ac495f83bba0263c0c2c880431b4e088478482eb09220eec3d588210d2a1b247804e4d9c9a45e61428efc9c9b45cc772826b007a184495f812b1c9a0352192c13d064945ce13b8f0aa28312447945137807e4842893c27905123b924c1c983018203144be4983930602f44fb511584f23c2a4efc9df017a030457549df93be03144cc50d99cb63c541388f0aa04b09ac06d47c9857640923b2c7c90ec939060f883d287e70fcc86f47c982f63902304c17b0c111d661bd86fa888b1d6442387550f92039c31c84449e273c4c3d850a5840207f40c29194a0c70ddc19b923a9fef45dc26841d182fe1adc1be81d09d5f3abc7e84843a59e3fda27fc4df09fe461c3e287c90fce210c83144ff89be1acc28684ff1185423615d8b72a07b4884954501582ae1252802c1fb234d37ae6f590609e271f3c3e291ec9d9707d48014ec583d20e52752c2cb24f937d61ad8524892f14c424b4ded8a1e2fc26eec0bf24a21cbc90e4dbd8d4e405269fc53102ae071266ac533017e1f2a5e1c53d0a492ee60f8907683b706f40c281e303b52ede0c281e322e92ece27d87fe97631af435c8fd8975f0acc5e14a21899e23020dfc35d06c206fc50149b9a40215623a3d2510e8d20de8568eca8e6b1cd43d147af835e45023d3c5a11e251e162d58ddc8e831acc37e46b1870a447a343ce61054a2eb22ebcb710db20e7c2c9c61124bd157e0a68ede893b06bc81e43f18422083c1b241d1a51e0742150c2c11395080e2ee89da810f0a342c9808683b31acc69f40ff976e080c51081d903e6079c0f88aa3162a26cc1f880ff054212742368bb101b60cba24ecbad13662ee416c82c11d490fc623084550abd0cbe05f8e3c84072edc5518687175a076410181eb162a) (ReplayFast.packedGroup 6 0x24c4984111817a0442443c57d0af2024c32581d11112221c4bb853919ee07d445c86ef25ba2254439868b0e9a25ca444c9750a7233dc0fa86ef25ba224445a886f0d161d344b7488783a2071c48b80110046007c00c8639124633dc0fa92dd01f605bc7558ee101ce21344278157138921de4958c8d10c11f1e591893083a31f1c0e84663867e198a425c4cf23591f1e44e88c883a3074449147578f8e21043a141d1919207446708757232e07a42a883ad0912336423e4771a13e0c3c24f475783921d5c1bf81e924ea42f425e87710d8a15e42b985ef0f9b0b4493e477187520eac09084028eaf0e843b887570022008c00f80190f9a22bc0e484df05c21fac85683a9067e332c0cb47cd8ee21d5c0e490610fd642b43e691c713891f3683087eb215a1fa43e0852d0d1607241d6848919b24bcc48b8407017e44ac21147718eae245c00883ad0912008c00f884d0742222c7e887e919b21f0444480d702de21dc66a80bf0ecf124472447578742072443f875720aa22c23abc52920791b0e0ab916c83a323240e883a18a7a4aaa0e8d2ab12160eb42448cd90d86149c0e881c9122e0e8448a88a5122e072426f92a1075a122466c855106d2349c43f84f9122223fc23e43a1875a122466c84df0742212c4b9896b1172101c95087e70fd21fac3e287c10fb642b435a83391c8e471c369868d112a13e43b3895f083e10748f680c510111b0e0e881c909be153c362894f0eae25cc4b592a10fd642b445c86c3030a471c44a4757929e07440e484df0a9e1b140088023003e00643b887cd115622bc95087eb0fb61b0c0c287571a4e21da3e6c91b0fea1fac856854f0d8a1b0c0c291c710fd1dc626f854f0d8a24ec453894925421fac85686c3030a471c4424581a14a49d20e8d2ab0a4e0e140de81c909be245c8d68705099e18cc0f080e10aae1f9c3e29257075a122466c8385037a46b426781e12556149c0e484df0aae1fac856853d003e00644558961238e22248de80fc83930724464892f0b02245c49a81d10ee2255c35d911f0e0225645c383750c6611cc0bb8479114e24e44da88648ee307442c0892f20ce22e483b8cf70a721bbc96081f5112a1a2c3a688728887039c43041d18b0214e40e889350b02245c3e68949088649fc23c847508de22144aa88a712721c5c49d444383a21f3448b893510ca039c00c81c9003e03ec2c083a9088611b423989390ee23aa23e6d255125d110e37a89170afa15e44aa864b0c723aaa0e8c92f0b02072448b801f00323b2c93280fb256a074445889c5111606bc0bc844308da119c4b7917912b5110e07388b10022007c06b832f12c10746497858124ca3b2c48b81d110ee213c26d80e7110e22ac3e68639116a11cc22188a88f9b245c20381790b021f340d6896c910f213c43b80190392007c07d86f50b02245c008857d0af211b4233864b116a22a404a863900fa380a0e8c581125e0744765886083a300442c0892f24ca008c95a816f0032072400f8ecb01f6245c07381d101ae0cbc0738e9b1111074648b80e7035e1bd42c0857d0af211b4233864b12f6221c26b81d092f7039c26d8157196a3a6431c92c292db15241d684890a7214924acce5f125d24d62c0892f114a14e489a8369120507260e4889d124523c61dd8f10913b14e4955484583d641da2c0c1c9124511ee29b81eb20050726497847b03921ac449841c98392160423d8915122e14ac203889d0d6e211435b889d0a56150c31c893509c205ec2ab88c30fce14243ec83d111e124d647888ff89ba14ac2ab87e70f8a33440708bb710fd22761ba88ff06f2227247fc52b24ea413443f80e109c2155c3f387c523d2334431c88f1926a244244ec1e91215129e29584a7095a45142ab484981c22eda40cc0e123d111ee0e48915125e07242c088491cbe24ac2be85790c9624c448b86390aa2245c1d483ab10323cd47de8137026211ec74a84f7083647742014849919224bc0e485811092479449881c90b0211dc44e89590a562e7244ed24711c9212648a89170c66454423b89108b0307244978581109221842a8891707520eac23e84f70bd6100c03892cd113a23444b6852b09aa22642ab80bf0fe61cdc087489d875225e447f8fd1113a1f9c3f988ab190e1cdc319810f022602f415789e111e123fe95e8ddd12c122766ee8fd10fce1fcc64387370c66487408980c1055e278444e48498aa211fa2c0c92f0b02008c00f8019037a21241bf835f01fa078417484bd1441212648581c90aa211fc49786b1126224bc0e483a912f248ac2ac87e7210a212435b83790df921260e4892f075225e4915891710c215643f987a50fd21f043f390850cae18f431d897b06f241fc3e4850d0dc624541d0884911fd25ee0e48915125e004400f81c901ae21842a88e631d2202fc45248ffa30a162c2c3841c8b3302f472441c9925e16640e48860904b05bc47f41c9922e24bc2cc8551129e4be497d92fd11664bfc45c81c912f611a44af817f10494bfe97e891706fa140a97ec94f11914bee83381fca5f3245c4a792cd0032166400f80fb1d414b3607388c8a56718e435b86f69d7b0dd4905493588ee24aa47fc6391d7a4b3443f48d78bba44a22ccd2f911ae23fc45c85511166166495e48ff91ae4be4959853f226a49a449a836d11fd4ace2a888b31739))) (q (q (ReplayFast.packedGroup 6 0xec43d64695822604d449583a90022008c66386010d5a05b4452809303ce242c34a88c88f5b0ea47dd464d826a044c49580dd0752004400c90770a72415c28f892f08b613a4721887f1222246c23185d90762218404a807d1c6515f62ec8e0e826b0374089845b122221cc4308019002204d443f809500fa037422a891510c2004400f84ab914a035c4744135822621cc06e8455122a218400c801f10ee03e400881e721ae2292089c0dd1246044c09a890b0afa21dc49880e101e6117c4648911095646022bec8a5022604d448589230afa232406e845f12224524472457d9246037422f891108b2245445291bd10fe0e848df891a826b044c06e845f026a2324089892301ba244426e80931262116448a852b252d04d608980dd01e607a41bf92748227229c24187f1115215e42b9857d1256248c453891111ca1fac85687db1166038445a864d022624bc2f685d9026a07947974135922221fc51688dc8227248c430891111ca1fcc39b88a50fd642b45e287e91fea004401180190226338443f80950f5a01f448d816f02ae125c702865d218d044e0898c8100e204d443f41118572044245ac8a907061fc2459c38310ed22a63f8801f003203e445a48a792562184454892310c20374453892f116e038445288b3137202fc2298914916f1fc445ac09310ed229e3f8892310c247cc3f98737114a024c06e887708a603847ee89148fe3248c452852d0fe222dc48847f19256248c430890b116a24bc8f987ed102a229c06e83ad07561764333863308a203843f888dc916f229445a892f114e218449580dd0022007c229891501ae23746f982db017e176c73e48b59246242c495925512363f443f387f3201e1e9445288b511ba3f6c8b088c906f2333c49848b5914e495448d88a50022008c43f816f0402055c16d8eb2915f184437848a9857e2372453c90b12560b044304037806e26b2043c031010d22761c291fa912b139c6b7489189be23ba361c4d50d85065e2738196911714bc69a488989ca32d2443c4db2029221629592c690f31aec947432585ea0c9224bc4db092d21de63e80dc90e7118c06e4871853a158a2fdc2a30bf5183605a860c90df119406e4505895e34c21d3c3a70a090f8e06e83e28dab136436a48698d663492433c54b1935213e0bf8dd2909b07045aa48438a5e2f82412c6bd0b862e9240ecf151e4a08ec77d47f98a5a479a3f8c843217d1ebe5278157159d194e7ad82451e750f0e29d83c289773b447d344a9895212ec329825504a6388a25dc4a91c423db412b8f74895312a425d823d047e38ba25dc4a91c5209147cc44a98476090c1208e2a846f12a411b91d50476090c7a744a9897612a4123824f1edd12ee79d8f3904aa3cf211bc233047247ba0eece31046e3d820e8c20f0016007c05781dc839321c40e4865b0cba3caa0e4cf110cb23c3a09ac4fb03ca476a081c173004a061c40e40fb89b212142a183d11f2d037606e892303920744081890b01261f1a06ec13508f207440e3813508863b8c239846d0a72040c0e48917003e006407d80dd114e33dc37786f125ba1a2c3088cc281bb110c06e8ee308da12ec3d780e71c791ebe29c886519ee1bbc96e884d0d1622dc4e2464b8886111a25dc0bd10d1110e29c924c8207040c09a8539122e0744221924d088f0dac771444388e611b445588a9088611e4427444387a225b40d6817f1ab5040e00f81d1038e006408189170886248c08281d103920ac626f82e10fce403c15844438712071c0fe8442826b12ec0498447026a07440e4891707a6192c4a688a710ca137c073817f22fd192e25d8093088e074409a81c907a6245c430892306ee140a221c4431d4112ee49589170392074409a84470afa15e432588a51262248c31c86c50022008c26f919f08921f9c3e290850e8621844888c3725b22092223c1350392245c2be85790976192c22387af0fe2493c45c47f183a2071c0e48917003e00643f88cf712ae18e41e980fb10ca039c74f47f1a5ba14e4377868b249e22544b9833f22011ebe29c895519ee1bbc944868b10f1111e0e881c9122e111c1c488b511720f4c8d7884e888f15f42bc864b03a2071c0e48917003e00643d7844701f621bc07392ec8f5f07441c4857d0af2192c2a881c70392245c008801f00320f4c07d87af08ce035c3f888731c724b8a3f8d1af10c11ebe1c483d30d8a37c479685d912be46bc43344bb826a4a6a197c4bb0e0104d60e481d10f5e04d4491896d035a1ad41bb8fd306721d4c80787db0f360cbc45a92e5219e213c23a88a8865f07240e881350f5e248c34a896d035a3f4c3a987db065e2574271919b21351a561bb83390d6a05fc4b681ad1fa61d4c807879b0a724b941b485cd10fe49fc430432f916a25d40e881c7122e004400f801908ce11d4973896501ae03ec073832e826b1ebc09a81d10392245c4a688a712da06b44aa85430d6a05fc34a886525a611d496e88851272252467d83d1090a42a48e34695a4323f1449d84670d2a24e2373c7f90dcd1ebe09a855103a2071c0e481fd020a137c17087e7201e0ac4485413583a2072448b857d0af2024c325888709be222409a82e10fce403c3e28876826b22940f780930d8a00442bc85730f5e0b2c9468135044a17bc61d87f111b91ebe26f919f0fce403c3d7887e9113) (ReplayFast.packedGroup 6 0x3c8a194cf1705f23ad2192c4df1af1014635a9055067e1e1c0a78d0500a21c3c38987110eda0c942ad83288d0f483c598464d86d2302a2f7c1572226448a2f0c33f1bc20faa2e3c0bd175d03b607687090e550dbe849836e8b830de45f345af834e06840c281fc8b2f05347be459184d248c40e085248b0f3e641c68fac8acf0cd4140448984ee09f41468f468883213413440b1898202c21b7c4f70d7644ea18fc38524ed0b261858d968067164401983b885030a0450c833914390a0619b833f1731029e2b680a684b716842f7424b938a48d45a7424994da170426a84db14e108de00491aa842b05740aa8a52840f002c8c9413d8756037443780190c8a1142084cc630d0d03a60ac8ad280c726fc1608c0880af43cc0d1405388ea07da027c2fb05f21fda018c3791899001600282eb009e014c018805700c6130438082150ec61c9c3b087951aa6070c81c8d3706de0e241c68d6b1bce075c1c340838b3e3ab2031c0531b1d015e02982811b1d014e141851704b636d4027859716dd013e002825b1b6a12fc260804f00a608f402b808300c60a642e7820719d5020e02982331b1d015e1418053047a08cc15780b90a42121c28b80831a76015c6648d8912c610f46c1841b055a474a041c053047e08ec05c85210a2e350c6ed8dd70386020c21e813d1ba9014e6d2804f809e014c2e180e91b0a09546bd40e9848e092c6eb4053809e0b1c0298cc904a635ea029c2470492335a027c25b1b6a014c031804f041e02e42908517038603a48ec810919c6335c12a8cdf010610f466e813d88362aca084c489091a00f468940e980c6094c12b80af03860a0c017830b1b9a375c104813d0ace020c6948dd50142014481c83a3106902be28b86f28107121c1fc901a80c7083c24584890c0e169c2c140538b86014c12982571bad014e2e1805319be095466b405384b636d42b6803d044a1224246820f00c60994012404f809e170c6a582551a85013e1638cc504a6350a002cd5304b636d4107804f000a404415780b9055a014c32681c31b4a2a3c02bc2330eb1014e2e487ad063100160e18053000a013c12d8db5055e02e402b82ad046d015e107864d06321eb42e48d7104963672002c283009e00c400282eb1a5240e4392875f195235ea029c25b1b6a013c0188283041e182c02982831a3a40e439285c700ae361402fc23f1d99015e28b864d10fe1bca029c63305d608cc10a875b0ec61d743b587290e4e1dec69b80a10212015c7bc9039019240bc07480eb0b763f6c20391a90881013e12d8db5041e182c02780051bae350c24584890506070c551821f0b0617244308d94800b0a0c002404f891612242de85a10b050016029831f04b636d4305820f091612240028583043e168434a8b6e800b0c7c12d8db5041e0bac244848d0b7a1a540028d3d1b3a229c1c781c3005e1e5c3ca87270efe40e469080af20220a6410e8da1004a197c02f82c9021a3332002c5bd0d2a16bc18f8b6f0d2a096c6da820f0912123414c821d04ca0094027800500be2a3c0e18d4b1a9e33141c7865f0b0e043401482c90efa201439085e1067e020a002c0051a32352c3b98d4e8d2b08ec12a8d9c863f096c6da820f055e02e411b826b06320ab43d685c90622096c6da82eb06aa229434a8d71063e35fa452c7610f2a229c18f88a51a89229e69e88a5871e070c1b747738212197c5cf423784b636d4305820f055e0c643b9887f050608da43fc48b091248ca3f8c1c31aa508de11b8b6e84b7354c3e382af0172096c15287f08f8f1f1c18588738a2e1bba018c031005e34ea3e3c7c71ba1218611f8a8e8fe309c481847c78a46096c16f83628f5b122c24492248eb308fc6c246958062091c10a466d8dbe1aba326c5bd091612242cd92228bdb180c32745d59a82064466944b7896a12da2bcc579051e09ec73845799cfe09e47c040198032007c07c44c5898a075c091839303fa118416d457389ae43b22a5c54b0dbd0c1618282f905ee0bec763454b8d760e1a255c14702dd07567b989c6835b17540d68f4d04e23d1a0d6c28104ea3dfa0bbc64923c904d61c68f9c812b05dc08980dd08ca218422b891500220eb41d5801f114a035c05f809512621914382845103ae396a04ac0dd0226115c48a846510c2229405f845d122204d44918095121623943f487c10fce42140bb83a112360ec47e5850d20fd025608980dd08ca218404a817782ee24bc09a892301ba044c23283ad0756007c00c88c901f2114432287c682ef04d449180dd0226115c48a846508ba24441d483ad0756007c00c897912360ec467c817701f211443368b71120605744524177826a248c1d489791236044c06e845d1222115c48a83b1035a242c67c814d20be05da0d6c0dd02264784498845d1222115c48a83a912f2246c1d88465026a248c4728f290fce42140d688c901ba0ea41d683ab0d6e0de47dc86fd03ae25c204ac45d1222115c48a8011003e0064670887f012a01f425541ad81ba0eb41d5801f0032071c3ac80f912e105de43f8157114904d606e846102270374089813508aa245209ac135022603742a583a90a723cc40d685730d7607544bc911f170e116c464891b06ea05dc488852f09ae072c1d887511fea4ae424945738c9a24bc34a891b022624ac06e85790ae6116c48885ed0bb2)) (q (ReplayFast.packedGroup 6 0x24c378853d0ef5016602c8e7b050a3a2202cc28f05063e6a015d0f105a20e5c0fa800701f60164243853d21ba00aa02cc2d10c3203ec1c488570c3609a400586210f9900ae378861b06aa18641349231106a002c061820717923b6c5c6400781f60b441c4802b0a7a06d4003839f10ae04c470491c2800f024c2a8802b0a7a06d45b882490dda1a2c02c852d000e03ec168838921e2215c098855723861fac43f87db148619f435b91d7148106d607d802b0a7a0e2487888570c420b4430c81b5036e08a44d841b7836a00ac374861b0a7a03ec168839704d20d5400d8776836b186c07d8b2680571bc430c86f101f6186c02c800705a248c4134800b0036030c86e816f036a00ac2c841b58fe23452061c0b3096e007c00d800b0de2186c31086ef041e081c1148a030186086c41a8b93090e122c21d894a818748fc5114059800e420416889f700b2186c305867d08ee11942e889f513f21bb4378868b0a7a222c4fd4059a1e2030c00380fb012627fc84089f713de083c0f489eb02fe2c8c4fe925f13f6135402c40c3800e03ec4f782d1249621848e14007841e13842f090f103d205ec29386250c42186c04983590d16001c45586d115d642ac8a1880508ca2b92003c0fb0bc243c40f4852706b21a2c30d80930c4218440bd83890a16215c1d38abf0c2213841be86b71646030c0038afa818714ac30d862109c2083c02c88b12156450c45340598d6e0df43088007890a14ac2a085570f221f9c3f4850f0a2206d40db900f210a1f643e08423039e1bfc1d2841d018601642db843f076211944568006874f14ac3458093041e22645468a85074e2a2c855914314fe20b453c43a7890a1adc44b852b09c21504347833f25521a343a287e70fd21fac3ec87c10fb642b43c383eb032e16cc1d384910839142e1ac868b207d0d6629380930c4a43c42f081e906b2142c368ca8116462bb2285c52b20790d6629380930c4a184487885e103d205ec27085410da211dc1ac8a8b15c22bac581852b0d6e155c3f387e9201e1f047e6850b0a1e1f641f3841c86b3149c36885d10c361884312820f05a2119406e860d06b120162a088428da3149c04986250bc205ec2708541041e11dc23286d1100a210e5758ad915da497c1e886b724562b9c2ab84852361201610784e10bc243c4293862508ee1194368860d0cea186c04981e902f6150495087e7108622941e88805201e2a145ec8afc914b2b8492f8adc9087432c4458ae1117a2b0a368caf315ca2b6c92f852b1aea2bba293d0f10bc2138407d820f05a21bb4345847108ee11940988843238621fc33e85d10de2149c29e85570fd21fac7fa87db0da2229c8658d2311520ec44528ada91532b145b88aea914f2b744168a98914b432c4458ae116e22b0a43fc60b10c31bb42d5884d84d2002c112484389c22a9455392a1110a1fac55487db24be2aaa3e6c225136117863e6861b0c42189410782d108ca19d406e860d0bc20d6685583970dbe1b641ac86e9096d17863e686250c3611dc232860d100a138429685570fd642b43ed87e91fea1f9c73a80fb05a2210c80784e10a820e5c1ba826906aa4744005801b02de0c543458497169e17845b1484387120e7c134861910ae002c6cd89b0900b03ec29e90dd100a09a241ac269001616446cd821a8f9b03ec16887cd0f9e1bb41c4915506ea4b6c1cd901f0262470c42b47cd8f9e1f32402c00b0166081c25b91648f9f14f437847cd8dda14b427082d10d161f3c305867d0ba2155c3f487eb1fea1f6c85684970f9a22fc3688b4116e22d8a3e7c20f0efe14b4168927d210220123bfc68b0d8503ee10782d10c4e1bb4345927d2102110c04986f104ce149c29e877b0efe03ec3e786c3100b1a2c1688b5711a640f45b187210cfa11dc2328633169e45445ae47cf8c4e1bb434582d10f2a310c3d6c37d22a91e560bc84970f9e0e5c8078ebc81f7189c376877f02f61a2c3ca8afd151a2bb44a08acf16e22c0c35a847708ca2b8c07d8af48f2b189c0bd86ed0d1640f43ca8a8b150a3afc9298a7c8f2b1bb40bd837d0d1640f435b84e10a820b44232855701ba1f9c80790851f9a3fcc28585110fb21bfc319843f0cfa1c84579477f93e228ec5218a050efb05fc0d7837d0f211dee6248a3d0d161dec5af8a8706820cc419f8b4316e22da23bdc68b157248343a88ff5092e30f22b9c52f0ae51dce27390b68d3714f434d86ee809b3794026476d801e00840b78d648ed709e4740476384de0a0c73c45798af209bc14282831ced1d865c88a1717162c1c7f68b8e8ebf121c5e1475d801e00840b945e989f610ec82c85e922bd1d6e00a800902e51d6685586da87770eec783472b9fc23012394c53d212e419495144a38a7a128a130c6030cd6098206ac01b001a03521a3c179068d1c9600592b68e43179482c47138b5648a2387c40710850e562be8394898f1c3c2638ef68e1f1c3c78f82351dd91c3e11c82431dd50cbe19788ec8e130d4c91d457d87320e042be469580fa2c222bec39906ea0b2c4d38b8506fe2c148cc87e70afa2dfc47291070a062ddc5bc845316f515f616582cd134e33dc83b8b83170215f427888ec8afb026c2fa8b77250e15f22adc01b13510ca60bf815d1cc90bc617882ed06520bdc17d8ee90f0a3c62178cf17200e0bc41798eb70f0a) (ReplayFast.packedGroup 6 0x11547ef8c28905b104c0038527073a1ddc27a8b3303ce415a177c4630eee20b42378c29188630cc599837905de34ba416d1bd16651dde72089c505821272352c3850b01149e2938c3e80a7014c58d45279476310420986a50ec61dc435a817b18860de43b283690b9a0b0442089c50e82118c2934771837a14e42a4838521f602c438284c10d8211548a9476396661cc60d786b502f60da47e9837720751a9661f8c41073b210c299839d1879183e0f585b68827001c60a43d38826183a003c007156d092e5b886751179001e1e9824b000e33845998c29035e024c88387e7201e1cc48b445f183de13ec5b888c1164a22f405386a50be247321e9c3d3000d1cc61be8c4281df025407745d7902a175a1e9ccf71879001e55b83d30e62092c61484730886001c77180db018a261458c47318e6247e41e947318e6228ea3a2c0bf0a66101c92891a68e6330fc599824b18520f4c39889c5035e05e47e28c3308b6307c3a28ed51fd230123a2c745183d1cc604981f508c61cc23a2c9c5246a3102398c6511e6a149e6218c330c7230fa1e9c3d3156d111605f920687a728ec222852707a630f2293c44506fe06f41b08c3d187e41843f590ad0eee092c29385e196e20e5c35287788a4f092c614853318821ad419f92bb16f911fe6b9847e888b30f4049877118850ae628c86ee84970ae4125884b0a6e47e42378a850de249a44e2843510c22c7a15cc84b049611b42338ca70a6e071c67b846f0de249a44e28455086a3b8c72d80bd15f220d457d424ba102212c0fa89c503da07cc29b841700a20e24233926910ae092c22282b90a4e2be465085e1111111165b1913510590ae6125884b08ce024c0fa89c503e614dc15c89fb15f62bf456e913509ca01f48cc8b5315910ae61258389109607cc934885708ce07d44e28537035e0ae43a284551f9a111453342b9817a0ae4049876310fe05e403e81150e5e1cc480790ad241643140aa8bda8ec744d43b18ca300fa46643978114911331bc22a8155111232b2416c82d06da2d0243fc36d18c1092e425846703ea07b40f9841700a221fc362824b16c121fe0f981f5138a14dc377868b08ce21fc2938ca100fa344243fc38903e649a442b85370de2184423381f5138a21fc3a28a5b233217644088c8290ff07d44e28467246a307a430c0bd1cb520d656e85d910c1092e41a824b16c521864fd8a8515ba4124577484b882e210e0288c3c906b29a40f68a0a905b2bdc0f68a84900b03cc06e47f1843a42d23e6c52d0ab11eb60b2821d063115fe2bf80248be302442f8405180a22ada3c8c36916811dae29f913480a301443b58c288f0747c43d1477b8b4216ac36e476b982a49a41b58bb488a326c4224c61903690e0622880dc80a330a4028876b0ef61e0c3b5852d18860e044e284491882137c3fa87eb0fb630fc3c68b7c8893362c3198645089230ca1c0c381188230fc1cecd1b16f90e061c0839c8ef733843bd8b328f073384599477ba10214b435b9297164606ac26e8cb90c72328c2298cae8ed714fc9349135176a0db4602462b813638c230ec369180914063458d5e888310cc15643d3a0c21fac856837f1d8a27147798b7c80a330a43b5877b00a22ada0a9c379066e138428040518f220bac3c1805102a60dac1e98c4120aa1a2c6af8bb487a71ac43518d5f17dd054e83087e7201e3f6c599405185d61e0c29f89451292325402886b1070a15c464990550d161bcc6af862b0c3a439c44e844101c7130c8ca4051928e250c0bd90610fd642b43ed87e721d613842a881fb169645548bf8375223e324c44a83d302a6271407180508f0705ec83087f30f4a1fac85687e7210a43ac27086b7182a0cdc5ef837920fe37ac0cc910f029e0c9c1c880038dc608f43c180028f2327ec529853f06d6499c514477b956e28ec83087eb215a1dde77e8c048ed730a43b58a3b156e30a429f9135238a31023b8c30d16651dae04987710ed60dfc0de835f2146336420783610a7e49a43778a0320823f923b8c74515fa4064638476b94761dac27090610fd642b43d688bf16811dae1868a848ec744d40498cba8e8b024c53745e1a26a32e2293d08114d5140629383910a02442a2dbc84b21a512262848488816306f42a78385235a02c43824527a0fe0cdc5e5423984723882285c60d0fc5141e80e87708913141c8dd443f89ca020446b43a789ea079c0c281a283ff07fc78a43078c4e288a10acac1148a314c62c8c51237e315a074c21501d227ca164d0590dd909de2448f8704ee09d47ae42478d6a486a015cf01000f00ac16880070c4e0aa406786ed254e3eac1648362836f0bb417c8ed681f73cdc1838ec080570b4407d802b000e0b441238e6105a20e7c5b78477226606dc7b28e1d04ae3d4a1acd03506c509768ff8f9c848f38244ce8225001208b4168802b1c122674112803d048e12a45b7424785a2001c119c7630ed63e0a114c51b06c5086e5b7821b036e09741148f9d04663dda114c23523e9086e7b08f5304a608ec70e825d1e81073e0db8f611ea6094c70e41b7836e38c41238e2c836f093490b41b59b1a2fa41378f5280570b4401580fb82620e7a061c0c301f609bc1428f4881f73d4413d8f42818709fc1458d4c80570b441cf82d10cea001c2bc83890f9e215a003c007005643c40fa81e90dda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31320d8d2971651045608a8021222243dc1bc8fd10fe61e941b4916116e504560d88021022a3f443f3900f038a3f443f987a509aa14c41bc929722c22c120e2cfdb167506ce0e28bb6836306f434481b3030a04547e887f30e6e1e9435184fb0042044c5d985bb036205348f1807106f21ff48b089a6836306147e887e91fea13541758531092a0e8c2ff8d5f06f218d426a85311fa21fa47fa849507461f9c842907f036214444de89128c6b13547e887e91fea12541d187e7210a216c35b907f17ee1b9437186350f5d17fe0c2836b1366239c0d845bb9fa21fcc39b87a50d460e244e6836b177a357c6188fdf01c216041ba87c9170907164028bb2822b008408a81c483571adc0d541c598922cd41bd91990f3645845bf411583660084624891f02262ecc4e381d5030a1a8c1bc836b01fe357c61580bf022a05340e2879d0b7504568f1807116fe045439a87c8838b1d2405f83790a620714288907f108e1e942ddc7c916fd144e1b48b28836700840d9851306f228f47e887f30f4a458450a451382ae0cdc0bd88171242247412441b39486055c19b817b102e31220a0c5bb028106c61b48fd10fe61cdc26a82c10a621adc1bc85c117ee1b9437186350f5e05340e18c9881db143c28881b303622384076426389ae01fc2ee83b1259645641fa41418d02136c2a28531090a46e434986e510361bfc3c085ff04c6050428942498a8a12140bd84db0d6e199439d87d906f20cdc875910f0b76389419386810e7a3fd4842853106d2092483f483786f2199419b88368ffb0b043f0c1c302291ebe7e887e91fea13543fb87e109291d560ae87ae82031adc2a2920d02fe0402332c4db25ed092637291b880430da41248021181509264308021088e09242218c4a8493218401082490a3e13d40f381f1088e49a429c86f10c22426c35589cb05821ff459c8fdb02fe0ddc3aa8e650e6620540a692cb0cca01c431981a7099e1c023fec61116b6259c4b48fdb092e1d5431992928ec7135c3fe44258922109210dc1e7209504f634e813d249a189c4ce8519043642443b187008d3b1a746744861804221842988c4709aa155c3f3900f10f33f6c59c48618aee21841248185004246f41c29195171203841fb82a109aa14c42ab87f30e6e1fa47fa89cb18963f7c4dc8c2f03862fcc6af43f7936e0fdc38242a18542312a430c021188d20b61e88d0684930084124882d149a05748d2848f1f6d20b60108249234a123c0bac17102e909260108a41049200848318b38849320b41248461070a03740de83f1136d20b63b882488f4346b43d083e28493008452081570042123c1248531188e21842ab47d78a62448c83588868f431b04800467182ae2932091c5b70402048c1b2466b840216da0c6c18d0e0d152e2de92992055125e380861f21cd0f8e1c2870486cb46b40c6c385099e4652035c385037a0d92010c06b031a0082183c36b05b9086e9538688831b479431f86450d762e943358671031a03742f441ff854e37e4154418d8416083c15380c30435008603581ff00420634183432d891e21fa0c6c15709b6086434584970fae1c6c5ef4021a3c2037427986bb071247948d6863f0c86289428b851b00421a2484a40218d7646b48f080dd09e6153443c8ce920b6005c010818d07c507fe0358389091e07fc0b8832d038e07ec9048307a3ca191406e836b06d20c1c44090930dd90cb60ff86b1091e05c41c481fb0a96281c0ae832d1d6d152e0ab83371d6d07fe0ff806a827b0eb409e43f78c8a03720ffd1e50c8a037435d86a3226a267428d868920e901ae0ff806b0eea222a035c1ff0a960fdc35d877500d613ec10c86df20ba14e434b836b1dc60da437888cb119a3f621fbc6bb0eea1c0431984fb0dbe17445dc88950cce451c408406b89f61aec2a6818500d644bc28b83f68a971e842a586b11111152e3d084d5105a07fc27d83890a62155c3f688150d621dd444b82c1223e479431986670ba2152a44bc4d50a62155c3f3900f1fb60da44d0489586d2018a01dc14d038600ec8f1488b86d23022444c4d50a62155c3f3900f1fb62cda416c1ff0f421aec8de877509aa14c42ab87e7201e13ec36d868b0fee05747ed8b288f4343fc3ba81ff8f4207fc27983890d6207dc82b43f787ee1b7a0ffc1ff0d6220b20ffc7a103fe212e0ab84db112907fe0ea86b107120b6c0ff47a18d621e84425846f106a22241b48b3e9113418c1b48a469097447c1ba88891116212c507488b871207ec24784db02ae3b040b8888b112b2184830488b8ed62d62444d11f06ea06bc831888b0ed649cc444488ba4e6298a416c82d140922261b48a4a905b06bc1bb882c90ff057439548618fd642b45ef438b82f20e2c8aa48358d4608623d0c7a1106a2812425c531141a13542ab87f30f4a45845004835906a3b54421c369146120d60d7911f06ea20b69398a3c8f43055c831817b066e205c86a8b3508ea2cb22dacc410b6a28ea3b1d0e704ce3bfa2dac4130b6a1d8a3bbc4431dc516d66208a3b0eee0e1429384130c9630f402887f50fce1f1438291ad0c6619142678c330b6a46523bbc5270826192c6218c3d0fea1fac85684e7117e349a293c2ef187d0e7635b8d2c85df3104293800708260e743bb82ef138a20b459990e101c2310c1bc833925ca339c3d08c330e66) (ReplayFast.packedGroup 6 0x141e3c580208067106c01945058a62221a256c00715a50cae277832a893b1fd401040318d8a00c223dd1e50c7e190c8f080dd20b110ae2568504882b05ec2e643eb89ce0faa1e9d0330dd90f0e24e8020875b0b0459b43ab815240da04ec02109ce06bc5f5837b0d16157c04e439d89ce437a1c0c6490e0d09de84b92d080430e0401041ad835a19e413b438180624374326436fa2d6015a1aec1e3030a47da0e2c64104ce0f4a0d8c1bd070a0fc41d08cda80af06140f1908b00ad00860188021188105ae1d583ad0701058e7ec908e828b1a848c48978822b0b044e6403182c600c4350905312f21b640b381b11b6d00c60b1814502c6045401886a71dbe05ac663853509e60e24944805303ee11bc098813b0a0e4844156844682c700840b18115a1760d740108031038a0f0c08a879106de0da42968b9d18e10dbe27d86bb23ca478431f864301ba246482c836f0dae3ff43764115822a0ddc1ce43c3838a43fa1d3c36b17550d76018802121760d741e183a70f210f0e1ae90fe873b45541b48a4886bb0d741ce84150786414c0a68703085611362968b9c885706bc29683770282201c50f916114e90f0e829814d0e0610ac226852d02820f0c500442b8e06414c0a68379085511360a08a0e885705045094415873a0d7429683a716c22d94585837907871e0c8b043a78a5a45242ac439da1ba1dd488f837506ba14b41ce81af0a5a45544038a6b22c2286a1cecb611616282c8b090890aa50d7686e8c3c866f04340c9432b82ce0f0a150c35d244e0d8208acb41022a282a018c0210062058c0ccc539033106ce108915c836310c43764199a0a625e402486a1033236dc36c419992f21a8421886ea82c73b5430e4153a46e3f920a1c1e7251100c60a18031004242ec4e28c3d00a202fc88387e70fd242143e0907f06d235643088b711809050e018854f004206f40d884870d6214f4350905312f208f4292814d075e0da43798c7313a210ac2968c6b23921562018c845006103c61bc88de806300c401081b301e2050c8298979009206f41d0818503c6490c0b1908b0d1200920a1c23d1085000e83087eb215a1f9c84290eb09c21adc1bc833702f6054c0a0910f20fe37ac1938199029e000a078c18f004200c40d984ed090e153c0de83a10a7a1a84829897901e21a2493792810de601240a1835f06c63fac21b90232422142c855844c847b0e84078c6a7037a121c2a782a10a7a03c20d9c61d037a1a240d98a3b02f60cdc1bc86b7187a054c27090610fce1fac87590ad0656066411e8b7c806300c41ce81eb25110e7601081b18d62310a018c03100421ac49608c491886121c29e905312f201240d88163030a078c845854f037a044c92185250afe10520d8d053029a06c2150c1bd0d12153c29e81bd090e414c4bc80490d4213b434c86f32422408c7f590ab21de160a018c47b006106c65218141866e4972018c0210a7e105c2a786b1037a00c424386a101e325e421b86f28063014465b40218b7606c422380310886312c0a081b101e200842238031054246bc61c839d1706098c22d8c24873b00c40d8844724d230ba0a0c031167206c489881408543041422182a081e303c401889ca81e303c401081b1006214c41d3846f073a0da42238c69088631d423a8c6508c60ec4636907b0c721efc94f8f12873b06c40f8846f004200c41b4844718d22d142218463176e413463a8c6d01c20dd41ce43a781e200840d88031091e0e240b883a706d229343388b45233a462a338cfcf0e690e9e0ae867081e300c44e581b125a603c40188a41004200c48c5834d170503c60d8803102822ce40a58bb7037a03c434481f1030a422c23180dd074d1cd60f58eb6874f43cc0128165074d06c60d885bb80621932124c3b10b75073628d86ee836305040e6802103623f443f987a50fce403c0188879125a24bc1bc824900e2272c3e48b82849300840d88fd106f200c43f987a5189645845c1414180420bac0188141148107361b58031177506c60188c4680e3052c16781e3037a061484592431a921fc401240218062008462740318062192c124803100e207340d846ff835e49ca0d8d0ff0a620e2426a836b05ba473c345907102ba06c2124c0310042092c888412187220da48464071806209240e284fb024206141c486ff1fa21fcc39b836b05ba473c34587f7029a05740d38071211a1f8237fd13121ed17fe15d8b848243071409085fe8c6b03144ee45ff86d226fa090cbb703c613ec09091da8b7702fc7e54343812a0092183ced313990926018864b049105062a284db090a38940bd8665066e1adc1bc87d70e761cf485687d90746165487590851fea443c94a8141064d09260188249147a071419690710d16473c1b4836b1445092642590f7039b00c40e2c3891d7e0c1a08ac343137500c601881151daa222a08ac031004204541248ed5038a2ee41b48539165226fc1bd81cd088e300c93486f108b6300430886ef17fe02fc34588fa84933b5488841c5a0ee0e240fb84630ca23b54888848f02e20cb4770863906d2300a08ac03100420454898884522220da45188063106d045676a8030822703cc5db4031822a31144458021189a3f443f987a509aa14c40189297166d00c608989270042071451f8bb3139200c43e48b80838b249449480210492)) (q (ReplayFast.packedGroup 6 0x357c8c1824916f101761bc850680b7017402d88688243008419c8120843b02fc6ac41218042137c359849d0fd61f6c36987f30f4a04840f181db176e0dd4034836907223bdc11f8b7282430de41b489bf093a1fcc3d28120827f0dac026813f00bd059606e80f310de21da09fc39d027e00840c28053037a052c04a80ff123e271c0f1908b02262edc9218c35004a35245bf806902ca08744798e4b18420abc167806318890e7609f80210d6606140298339012a247c60389c72342078c845844e827f0c1c381802106f20ce41c482dd00a6041409f83910f3e1f6c01080531242247461e84d9084a0e7438a404d86d601321d6c0bd0c69050e06d853b232101360a1805f009a46f41d683c300420fc629689c91a36269a1e1c389237a014c35280e107120b74010849d0fd61f6c26f8e470d16357c1e182c105762e021e1c021093a1fcc39b852d0786346c7ef8b78878730b472e9206875b06f41c283f1237a1c141fb8645235a0c7c0a986be809b06f402f8185071244440a587030d120eb44e681e30226490c84580dd004a43cc0b288f305ba49a46a4821d00990eb602f8143177a17fc24e87f30f4a1fac3ed802109be06145c28e3b1f621a2c1ba8d5f232a30c40708444873b1a2c6af8c2a8287017c0298143237a31220eac64502a6280a0a1c02106720da40a181d504550c1e1b48053180d07561c480530d4a03841c28b890ae206f402f81d5004200c416d8c07188a025407f89c716fe099c2ed87030a4e13643c6882f0e663f7c6158d5f0a7e1aac8738dbb0b0e1c1c647854a8457014c624414380a60da4624891f040a301a09fcf63138d048e51a84eb2501017e01081230d66017c0a1852d1f82285202fc22b028612743f587db0fce4214875802109be048c359837906d22f1c3a086e50dc628fc43d887d0672391c28386d30b621624232856b0fba11dc51c87110ed228d427f805f027d08ae0a1849d0fe61e94091837913021f2450a41359a362852091c05300420e2409181fb21e9048e029802107120ce45218385024604d47d7414380a628f2080c48506f600840d783390356213c80b83c30bfa1a0c08041158a6214cc614409d869e2f42029c0210672027402980210062192c29384d90d6a3f6c3a987db162e1b3a04ec14300420d3c04e81151609050e11584f50042050c04e8115060e11d423781f108c62cb43438b2e860f02740a18657022a0e244cf83ad05b63e72115c09d022a08ac50242ef80421acc332817b0e761f5c87583a3252a1052115c1430cae00c402982ef013a04541b488c7118a10520a1c64b013a2cdc08ad131028611d4115811500a600c42da8369121e243420a414380a600c42da822b02860da4183885f10b61052183c2c1106d08ae08a822b08ea28d2115c0210672050c08a8a351302339c22d8a388287050c02980310b6a192c1b4839c8287192c08a8a5d08ea26240108053006216d426c8379088e09ac7f881430a0208aa08ac053006216d401083071c4a1a2c1a88157022a118c3258369073a176436a836b17ba3b8c3ab8d5f184d0e76492892908290c1e08a84630c96008451f83390d66433c3ed8566822b0c1c08a8053006216d4325844700423894345835102ae357c4e486d513850c1e02980310b6a008408a835102ae1acc03e81930e7a1c6c7fa88330a0a35441f3839c80c7176403141158c96008402980310b6a136408a89890bb20ce41bc8ff1162104563258053006216d408a8447004213641358ff106f2050c2ec83391621050e010888f111a299419c8424822b192c02980310b6a008426c84471abe3fc41bc846c813b14e404e927f028502761b484b1060e110c04e811504360eb44cf43079dc60c1c15a82b7133e21744df89c9040b0e141fb409d89620274298802108863fc419c8204822b045462644b1888e050c04e853906d2008422184b106ea2fb45c48b291676426c87d87050de249a434586c10c063d7c327845b11aa23447aa88ce8963008404e84d9213611b6345822b8d6a0ce45874143888e02740108443067208ac01081570a62050a115ca430ee22812102c15702872c5c0a1409d80a600c404e85b4820306ac2af85b91b261f6c35984d90d9e1b4c080868f047e0e9402e82050ede08aa212c0bf06f214c401084d90d662c3c58883910d1a1e6c3ce90850e921f0483f87410a221434404842522111056010815706a214c40a184d90d660de441b91c702f6105439d871b10d21f5c42090eb106641fc3a0910f0da61b9432e85b1047e0f9c8c14143a0da12c46f7409d80a644c459940638c72199c40887c5210a1d0a029c0210712014c04e8e410286195c381836900c60f0a04ec09d00a61c0c28943f39a5618020a1c64b00a61c0c445409d8286014e86e83890a6a02740298369013a11b4421857f004211d42dd89bf05821d920d6cb1d06c102761f9802106d2210c1a881ad013a2ca20d6c02106d2210c1a881ad0a6a00c46068e4315223eca1f9c57f06d2210c23680210b761acc1f9846318062ffc0788c0087e72ffc010835107e626fa2ddc535016230322bfc1ad1115159e3ab8a3888db49a422341ad88da008480681ac88db1ab48e78446835b0e24274853508c223b4411846d090e15240de90dd0886149494e8ee30e5218340d6455f86fa46da285c3890acd) (ReplayFast.packedGroup 6 0x1a400190bb000e05c41b0869502ba0db43fb8ec10d160c0c42b8d5f0dda3b248e788928d3301a4026469580d228c211ec23d20c21fac85684e11cea01a400188bf17f908f60018e751465062e2ec921a826b48041b04069826a41843f590ad00d208f486e818b0b6908f609a8069047a000c60a81570e7e2dd2347c16510c9062e00191c7183504d6010806986fe01a46c3813480d3000c03490dd10ae465a034c37f037a04d451582d100d226740c590dd227a0d8437682e30336127400592ea80d30dfc034908101b6260c76c8e8a8d1b3a4474586c91d2d16ee7e392cf2595135e1bf8d8681db14b4076442b8cae16ea196c48f06590e9626b914a82db0e942154103820605b2131c2bf04c5190e35e915a828b14f40a245f1805617c22c9c0030c85062e34586ad0d0504d609a85931cea41843f590ad09c2062a2c9ca3f026b04d473a859320c21fac85690dd238e001a2c9c37f20c21fb440a868d117a2dc42c98396826b1a3c29681348d1f0dfc52088bd16e21f341cb85d10c221fb41578ce48d1b14b44e5921517051a1e3bf8006845b48c43af8006831727247728b8080d301a4116818b23291a0e36180068ce317ac45e43e9890a055c28287d907d20652333c053183a30547578c128ccb139c1a98dfa8c9f2a340018b4c818f1354063406b8422083c035464d838e4012325c25504763be201cc6b5007119262b690868c870cd419c8a9e8c831f5428787c28c7f058c5d640e9829a414c074452f89ca14ba31ac003182114be2978159076220e48a7461d89ce185e0aa834b247117fe76091411e6d064e6638edf075e05340c990828b9b000c4e04193a142064a2a1c3d10a86139c0bc80e721c641248c786c722e5171626d8157032916f60018aac8b77040460e45b980062aca2c6c8130cd1161e0018aba8aff000c53d456b80062afa2b3c3e70fb1157e19e82808a9b000c55e454b86f629ea256c5b50959144e289807b00fe297a289c9db0102262a286c003151d141e0018ab089970a5410687790a7e125a258c29f05ad127630382990b4e2132115c22b18ad0cb6395832d02b227c20dcd0590eb106260c481b8892f181c2c844898026413a241c607109911b62cd8607041e179485586a90b0642542b2421581d208521e9c69707a5113e2d19260888f18b424b420d8ada15bc1068230884b09ac134441d86fe267a20ac4cf09950f260558297145d0f0e1f2848280cb2704001898e80a7014c55d406180c201921d5c03d1b2d0e9e38686ad1bd10e765cb800315390e3660b836b80062ae2033c36b00cd0e2e117822d0ada00241124387845a08bc00986168133004c0058098870316f42e286de86d7153c7fb4369960a269c5bf8b7b1b562df21a8c3e507910c9e149924a860f19d435c42ff8b4e0a7c08e42f587ca11f2177c58d157d0b7e16f8a0900fe280216fc07b0d290b7657683b115c50b6667b8ab8857738fc72a84911cb1092613582d8844333fc1108047034108ae62983b118a1058e00180bd018a27520a0c2f505fe0c9a09fc37d202d04f624383aa8243000c6094101983218e4609409d8006305202fc6b30c72017c1e8848880bf1acc2a285d90eae0f443f7405380063062026c00317f900e619991a08063000c60e40219466000e1c480310042014c026818f06a2017c00181c702f207ec1b4836b027a0e2c40b85b5029a070c29e8bab0202423c21c8e528007000c02f809c8007048409e836b037a12743f590ad0072017c026818f0062000c33285b50ae248c43af400385d6017c0268003177904f61b5805f01fd048602f8369074d0406026818f00621a2c35686c30b69017e02f8101093a1fac856804d0042063c018814120aa19940a6868b0b6a357c6e0410180be0404090804d0042063c0298031123e311435a817b0e622cd409e85b517362dfa09ec3a10d3a121c356853d211e058c6af862d0d820e047a24121809a063c01891cf21ba1a2c71285b48203017c090849d0fd642b4026818f00621994080412185d601340108351031e014c0188c4905de040686e85b480bf01340c7805300420da402f854d180e14b424e814120aa1cc43f4814d0e561a2c59487c10946121c29e8d5f037a0ebc29286f318021014308841c80bf0da402683070006303202ec6b506721b4a026c05d093a1f9c8078fdb00be0174010852d009a2cdc68d8b04813b0dac58a405f80be1bd402e849d0fe61e943f587db0fce43ac01084df009a0e241bc8339070e0e4438a889106d61a2c16e86270de643e416f8b05047e0c8a02fc04d1676017c026838906d604f416e405f80ba12743f3900f1fb60da40268b2880bb027402e805f060e1c0c029810118790276115805d06d60da4026805f00a60e2416e8c070e0604f4029802106ee06bc018852709b239145bf809d188901c632c86d280bb014c59a804d80be013409f802106720de4124805d024206f4010849d0fd61f6c26f87150d661b4c2c487e7210a43ac1c48741178e0dac32e85b10dca1b8c344809502960bac16e82bb134e01c45c042bb812a061412b823f0576078c8458bb721e601a470342bb90be216c3c4424980ba0e3402e82c1056a0aec010849d0fd61f6c26f87150d661b4c09087e7210a1d045e385b10a1a1b94381868b093a1fa43e0802107120b745be88d911b6))) (q (q (ReplayFast.packedGroup 6 0x1d7c2028469018e441c05f87e70fd2047c3a487c10d42107c1d7849f029a4424288845d210a183460d8ec306c1031e04e805708d2037202bc03b037a153c028875f080a015c29e852d220e02fc3f487c1115e108a02bc021013a00ec27c818500d2000c60881bd0a9e1d7c37a80031ffe0efc648840f082249a4676865102022eb41348f691f2609d41368e951f4a04640a140518076008403480030742241c1d4403b80d2000c60a809d018e11747e887eb0fb613540348003183200ec60d878d16e900ee06380690006306402b8051017e3f443f688150fe61cdc3f48ff50f821f9c84284d5013a0f64296803b17fa05741ff89bd0d16143c28884230d6e184437b86f30cb2196c28c844521324b2a01dc021018e01a40018c19012a015c02880bf1fa21fcc39b87e90f821f9c84284d5030a1adc072919506ea1be437e85111ab226f432d803a81cb008403480e101ea0442028c05101bb01a431a40c780d2000c60a80c700ae3f443f487c10fce42143f584d5090a0144010818500d215040018c13182224144848c1b19aa1acc1da83b701ba0384072919506ea2f1c37e85110dc626f40a8810881bb01a43f98737021d031e02b8051013a01a40638671000630449628bfc818f014402b810500d214b40018c131822040460c84a707a5014604e845300ae105c0288fd10fd61f6c26a810500d214b40018c13018e306c35983d31832446c3458e3b16e9031e03480031826105c02880570a7e041404e852d0d6e0f4c60c8671249a20fc5fe40578dea01a4001890700ad027606e8113018e045c09084dd0a5a15643f587db0fd200840348003182202fc04e87030d161a845fe8d7918350486296800300d215643f587db0fd2008463d80bf013a1c0c34586a118a20c9463f4117890e103466c40c7800601a406e8117024214b406385570fd62f14101812300d2000c60a8c1b18221d3c5ba412380d2092c0018c151822048c5fe4121822e037403480030242303a091c15d23d504860348003182a3064608826316e903d60de86890d46052c3d680f4822f044c22b800300d2037408980210a7e06f429680c7030a045c43391950c660dd435b8bf6822f14b42ab87f30e6e01a407092690223000c5d681111831044e08980dd020a154423e411380d2000c08b80210e06044c29685590fd61f6c1958145181e2ff460d84dd06da35e42808bac822f01a400180c70a5a03742ac87e90f82305408b81210006303c96a8c10822f121408980dd00d2000c29685590fd61f6c3f48ff50fce045c60d86b3024224144848c0f21d2446c345818102fa1fdc38a84930d96056c19083b30ba613fc5fb88c301ca18ec37190d0822f189403480030496446434581230fed044e2a880dd020a120206ec1bd0dea0084034852d0006045c06e81130d1e218c4e9805719221374782870313aa275c4e785570fd21fac3ed8d790d16047e29e8003013a3a0c31f40dd80d2000c48380dd0dea01a401080030752015a08bc0690042000c1d186f5004201a42968003022e24fc49b886312a242fc5db842b10321f9a08bc1170042154406e835d0901045e37a80690042000c02b893f128a218c4a888491d5d042631e83d4813b13bc25092a3029a0ebc8d140578042059402b810902260272084c0690006042204ec0211ff201a4001809d0213275c4e28859139d0276034802100062edc0ed80e106ea027460d822d09fe00e4628405780d2008400183a302e6015c010806900062edc070809d18263abc23b8c1880af01a400189c102ca015c0a6802100d2000c5db80e1013a303c8f58c11000611c4333405781ba01a40108003138213ec0c281e3176e076c1b7805703460d54006811f022e04220b2c02102ca01a42698ff900c9134e001852d00d2306c6079073217d0f4e26a85511d5e18e40708bf706ea1602087c52d0006304c6088b75017e155408784d304ae486a1d4c35d13810276034809c824301a409043a382262702018c06900610596010806900ca13ec0b287fe863b11ec8ab423d8d164472116c00300723152101c00300d2303a0b9c0690b99048e0ae8bfc821b008c1d4897902e5040e7928f1b063a3bea076c5f509f21e9a06ac9ab040501ce0048015020501a6670802180e64064034802080ef384478a810d1cb501ce34c80698706048c27090610fd642b445f806906fe06f41af90a306c2048c11e854f00e6420434180db00ee14f424b86f080ef000c003817102ae3b047048e4910ae0a247644073824641843f590ad0fb60dfc0de836100d201cc03b8c0b238e1e1c003853d0c1213ac5484077a5ae42ec34340738d2a048c1bf81bd06c208f4034854f038e0354116817b20c21fcc39b87eb215a1fa47fa84e102ae14148e38195074631d463c8933179a01dc03980bd022203b43fd40d586fe06f41af800321760f4c003817120fa0ba40ab885701aa166234ec04f1db91a1e34386ec8d07473c926868b0a7a1a0a34ac23d00d226fa091c383037a01a42a786950246293c53b803909be1fd400387eb0ebe1f6c6bc868b0571048e34a837f037a0d7c1b080690a9e048c52087f50fd23fd4518912d000e14f43af9231249a28fa091c6b70f9a1fa43f58ff50fb62904518912d000e14f426f92b11af24024345812287ab18ec868818107aa12ca34ac37f037a) (ReplayFast.packedGroup 6 0xafc7868f0f07fa17d477a82410802382a013cdaf046a33dc29c928916360e7c0168399000e17d404d83750de20a7c0ca80d5132e009c4c442358126271c4e58b23139908b60c7802d067601ec31542059eee389c1268f408407197478641b79456080a0d6c1b71b8a3b72012c01f206a00941af82e70359080e0fc839e83b71af427b90b0834708d470e41959eca3ecc1268e36830305e43a990ad0b8905f6624837d166905ce5918abe82cb38ec901916882b7090c77a41458a562f52091c2df1c6d04865328a6b14ba01fc2ef8e72823f15f493d4119a21217bc0a690c9000d045e85d800681af137c2ed88eb05c1007623d86ec801f0074007820b041e109c06b8629054d044e0b885fe821f043c03541118022271a087c01116fd0436377886b0dd901ae54f806b153504262898e10820310c422040f9a1ce43ea072ca1313762d1a06ecaa113da0c3453c406b85362a8200fc01f0026002c00d806a81b7008406d87f520c2284206dc0210fd642b4063cefd140902ee940902d24dd02b600c8876810b2a445c78c750bba3192035cb891b31015e2708179015901562708179215e154a01dc12510ed00b62be839e8023001c028803b035e00440428d868023015c016809300a242040088105177a036c05e80551709015e00384d50a5a155c3f39199007701448408011000e1354296802d0aae1fac3ed80210076473c3458e3b160900ee59780bf020a036c02a8b04802300440498c4f000e135429685570fce466401d40518126001c26a852d00a2015c00384d50a5a155c028801101261fac3ed809d252e1e345c24055867a3a2a028c021166e008400384d50a5a155c00887eb0fb6014459c403b807600460038055049601ac27d80bb02ba004205dc0550042092c00380bb1b0e0dd437f8b288177015403584fb087600841259081012600b4082800709aa14b406d822f1c122ca408480bd1362396c7458e6f1cd20e4c11a8cf31d1901ae2a8802100aa092c0168105000e037402a802d020a092c04980070042154406381570202281a008c69d0fee1d7411e8011021901560728007005a01ac1758093020a008402a87250eb61d7407c8877017503d68af8bb10dd902ee0ae82eb0fee044c3458fc30af602ea02ac00700aa01aa072c007005a03d403540bba2be1b642ce90aa80d70444049800701ca01ac89a853f000e00b40a692630222041426a852d0aa2000c2ab87f7127a1fa405e80bb1fea0dc424a87930b2a1ea41e183b880d7043c0888093005a041400384d50aa20464035410f8aa2008401681050222001c08b9263018e1544010802d020a07e404980070d4622f45b89135073e043c15c81cd0b3a098429f83990ef20dd41b18dab22aa12ac5308d5d1ae5045e2a88021005a04140fc8007029a043c1964111804200b40828111000e15445949135023214fc08b411989f61a8c45e8b71226a448429f8307034d04460168105000e00842a881f9022244d429f810f022f05349318b2e822705743fb804f1b9d03d60ae82eb020a03d2088c0210aa2281c0ab80c6821f1a8c5b8831909620e7a084d297179d01463c68b04805b001c0168051021e21644e54051821200b40288007004214b42a8811102ba1fdc027868b05e6031c8af8edd1eae3ea2088d06709aa4a5c4e8410f805a01444df4109800e0144010802d13420574428885301ea13ec20e87f70d161bb40e686db23be113c85540f580421544063402d805600b400384d50a5a03d4084885906da013c9388093021e4a5c9098bfa821f4a5c53b4109821201440038fd10fd61f6c26a8c090f1a2dca084c05101ea302a080c4d51a3e1d5207ac051000e03d40ae87f7009e0c0c1798fb703de3c5c7758fe31d6d03d68338007005a0144072c4d500d7347c606402d80a200b4035800702ba00843fb8691167100b60158051004200b49098b2906da2c52016d0670d8a0144003802101ca00b45a340e580a205c4003805582ba1a72016c021005a281a028c093000e0154028877d1399014602880558056015204ecd1f189d015602a809d07e1015602a89cb013b039402a810103de001c07a8fd10fce403c0d7809d22d1040602a80e5000e03d47e887eb215a04240bf8101238e024c53a4101975204045394109800e3f443f590ad0a5a042468d91c71429042607a800702fe29045c18101867623da07ac021166e0084296803b0126346c58940e581ca1df400340e580aa00842968b3716722c1435b92c880ab001c072802b000e0154072d067139a1df4028405580aa001c0d7927306ea1a8c89a81cd06c214fc2f0408586ea49ca02bd2971899015602b90670d8a0bac0038021140a2cec016d0610fd23fd428287eb215a055c26a817b032a00b439f86c30b2a1f9c84284850042150435b83e90fb20154042871d0e3e1f9434985690cfe0f5c9598b3681bb0574063c17103f23b0204ec375073101ae0108b2880af1dac2f840518042267a01dcb390043015c01081b10061008602b802100d600ec0de8577070a46f41f191cf03aa0d7a01dc06b00a200ec0348003193a325442c8c5e80d7015c018806b0409015e03480310aa200848de86a500ae112c1f140578f4215c2018c03b0061014601d806900061ac460e403b804201a42a7852d000606f404e84f90076015c02881050a7a)) (q (ReplayFast.packedGroup 6 0x1fac856819681af137c68f40ad815a00e406a80c709be347c59440d58126008c01c80110a7a02b43fa87eb01aa1ab46af8d67029a1fd43f590ad032e290a06acdb3149e31dc5e0860909d6319a01cc0d5018e008c01c40d581262afa063cea5001d02b601180ad0022003c16590bb072e0dd406d80c722aa2902063c0ad0fea1fac85680d50046008459180c681ab008c05680112176024c01082eb01aa313c8e08a4281ab2db46d980e4815b0bac01180ad022e42ec0b8800f164a07a429484d50d3a05644f58093252e27fa056c0ad0046003c06a89fd061a39d454540d5801e3a9405680d516462a2206ac4df015a1acc37a8023001e0b2c06e83330bb61b4c9208fee815b003c75280930046003c4ff8b03015a35f40bd83310d6a001c644853d09d62bb430490a6815b2c045468b0315c605fc35a84df0666062c86784fd0a56209c57690e908b22bd2034cff50e9234fc69c850480cf06bc8e591d0809f17746844027801e009c0fa8ab8807327c41868a7a805b06048e84027964a003a012c00f03ea2c92011d213001d007e4cc801113c5006629e8e34801f00b48339269217600940138007001e152467b853909e63b540f6844302e21bc437780ad0c221a2c34b80df0726006400f8023140a055c6a98b29035a08440a486431fb1008e3ca8118803f290c6068331007100660f68abf14f627c48b78aac801f00b485d800720ce49a4012801f059a3afc26b8d87001e06dc1ba8023157200643198b350356013a00cc6270cfa17ac23e81c50bd200640b5404f99560ca46394023800e00447e887e714f642148079079157d007e0169067004e007c35181b3004607e40db837f0219008e016802703ca02b407a401f805a49a4013804f250607e40db868906fe49e400f810d037e428c34f82670045013e01690bb20ce49a4012802703ca02b4027837500ce047c59a4067800e019c55c8c07065230aa033c01124562e7455f404f89f60e5c5c4810d037e1a7c1338295215606e437892db0dbe14540c18a02804b00b4013804f004a14e476a81ed0de21bbc3458697005a42ec4e29067004e037c1c98067131a2684198834080cf1e544cd916f13210096013804f031e4a0c344802d24d207e40db84d706fe49e400f810d06c21a7c3518267052a1bc428b80238a9e280c00a800d0046054c7f2802521560f7c91e8066809f009c02781c703da079406b404f809e00b403489a30212035a034c02d2176419c4e280d5022249244ca404f99ee260201cc175000d00b60498039005a009c02781ed1672009c0f68539249a01a44cf8b3703da2cec19f9235165a116c32887bb166101a601381ed1409013e016802703f2013c62380691579013e013802d03f2048c19f804f027a042c6228d0d16fd04f60278123067e009c01681f9027a042e16686271b0e3e7437681d70d163a9c0858d10827b048c013802d03f201a40278abb00d23434547404f804e00b40fc804f138d048e013802d03f228f403489f081af25fc4c3806912f900e601c802d004e024c06b85490a7249a437886ef0c221a2c4e58123189e364c8568abd0e9a001c274869b21ba04f460580df066205541c98f9d066e3a2a091ca7702331adc0914039805a024c35a817f0072035c29c92690de21bbc308868b02460cfc7ea8dad104e20a48cc8749157e30c40d7815502323032091c17f13e206bc521837d23323f9c3df821d146d035e0e381f9004d00e6013921f0a721bbc34589811faa209c8cc89cc805b00b401c802703ca035a090c4d90d22057447e4039805a33dc6238027024206bc04981e5005a33dc0be817f03961d4c859812300721c0c93486b502fe301c6158333236a399201cc027024206bc04981e5005a33dc0be817f03961d4c35a8007090a151c26c84b3007214c43ed87511fea09ac1c481730cae473c345849302ca1b2c1f385b30b16178c92c880282e7009c00381e519ee05f462284d9035e05fc0e587530fb61e345bf4123805a33dc4e3412185b200b601381e5005a04840088703002214f459c8b290dde1f3434587eb0fb60c92090c027005a079453d402d805a004438180110d3614f40d786f101be0dd43e687e7201e45a206fc397052a0a82016c09302e62af2013c02d073e41dc1cc80df232e00b401390bb023f004453d410990a621444c680f50d420042016d1970212009c6d7811f005a14e458d809b0bea17dc091402d805a009c59a411f805a009c06bccf7166900b66d7802d00d22aec0168069157a0484016811f0d660cf406b4121805a01a41c18abe805b009c6d78b37005a009c59c802709be1acc53d80110a5a346c1ca857d06ea2fdc0908333067e2ca43818a048243080c123402d804e36bc59b80271672009c6d78b3b005a176c6f18f2e8213042467b802d24422602084c9c7004e267c027c069131d009e049802707320e7c85d9077009e037c9248006809f0e641cf90bb20ee36bc06f800700223c947e88b01009e1fb42eb8ace81ab266c00889e4804f36bc01380d519ee14e49448b1b073e00b42fa809b24d21bc46f2829f032a0424116812114e504262ed810881ab024c6d780d5189636bc6228b231899035601680270126035455e823506fa313a11ac1af22d2403c3f387cd188d03566d780d5038e1ad419e80d701be05f478e40d58bb6) (ReplayFast.packedGroup 6 0x124c36585b30b162002095c74d06820cfc5b540959812018c43689e919ee3b548fc898913ce02544d2411b83760d0a087cdb504de09cc6bb40a38a721bca00fc059003e003c09585ab0446158435686a3201603d405182791e163e247c2839306363e2a051ce5b1d163a141c9831b1d190166007812b04461ab4351900b0b56007c112800b0ac2066c00780f525b60e4c72d828f1e65007e1cb800f025616ac112800b023a088c35686a32016024c1bf838b029e4a9c378816d0a72007c6ef84a9021d007e007812b0b5604740a786f10a72158408682250016088c35686a320164a9c0b6860b0a7e03d402c839707160dfc0498375005619f42f9845d003e0714159811a803f007c0518011067a26ba0e2c1c513be030405e86d115d107166ff8e6b04820da20a7c00f025616ac112800b0ac203d40cd82328257053c00790130dda169c11280470946002c2fd80f5000e066c095414f801e404c37685a7044a011c25185fb01ea001c0e2814f07264b820e2c00f0dda169c241416d801e1b820a7c2bb04f23c0c75884911e1102560d7817909ce1acc2a2833f06fa04fc8cc8d93245a48e428486e50dc6209c0a784b30d9e1b4c2c4816c8033025400c41b9812a4a1206bc09501ad034e04a80d281f3025407c41b7812a11b20d9c095088d06ae04a82c8834702543904195812a17a20c5c095215505de04a817683030254513417d812a077a0bac09522ed05ce04a8b9282d7025481a4167812a42520a9c09520b1034604a90e6810b02542c1406383ea41dc03192f5000e005c02882d108c6021451f815708ea14c40688c9f196632c45d085df0a720d4c35986ef0d164142068c06325ea001c00b805105a2021451f815708ea308c6258b810bbe11bc4168c2c810b11d402882d125ea07d483b846f027238446f291391e520fb45bb85db1849018e2318475010a014416882af03ea41dc5588abd156a018c55d408588ea4bd4003801713fe136c02882d116022a84157800f01ea2b8c04085dd08de2bb416e86130e460fd2028c1f5073d005e0428cf716fe3c0400b805101a1005e381801701a2003c1b680f48207003c22880f481a32a3c042c00f02d602140f784fb034247340b380a58ef64a2a042c1ef001e02140b5816703420c241c58102810b48bc099815302e605ac9178f0103de003c07a80a5001e03d4809910509722e9c04240a581a2029497780c3051238746c78f4b048a132c7a041539e02003c07a8bd70bea054c061846b1a8d054e7808ddf245e003c5eb80f502a60c9c06f4173a45e003c07a817302ea45f47b2417584260a2c7c78fbf0c0e0c9a0b9c00f01ea3a4414782891f7e4abc7b2416b827248ba0b3c11f07fa05660ca8159049e09447184159a27e3d82042c08506da2a5457f85dd15c1054e21a8d468293003c4d880f4825712ec0958271027b3a5c3b38e8e82573e5476784911f19048e6e482711a29047e10281dd0482068a08cc00f01b603d2061c0c31cd20a3c7b340c38516030a06dcef104e63c2a061c2891d2502467c48fb504fa3a2a046c62701e90136026808980062282026c04d120d01ce33c80fe809f0a9c06180f4809b2404107820b0422046417b82ed1eb100960268aac802f48bc00780f501b6013c0f78221002e00944808072804b04ac0124073812a068455680110d36059c7e18358802f005c04480730341013e06d802b03de047c0488089011a02540079231041e40d4556801121761d7c2fa804e823f036c0f7811f155a1f3c008411f801e48c40cd80b303421c9427784c90ebd036e6038cf7177213d40f8851f08de11e423a846301b6000c5678acd15862b1c562920f159504260bf837709aa0422039c095002601ca08cc00f01ea3d841398f88822f3afc07a411185163d4a086c579055203d2072c0e51f0609ec7d140ff8556226c07ac0ff1546000c5d680f52176004207acaa301ea2a8c771800306922eb2085cf71048238b2084c80f22c103d601080fe81cb09bc1428f9081bf037c7b3827b1e95037e139828b1f210376642800315d1036e6288c5b18be315402f8c5c81af083c58e40d5871a03260108aac818f14345ba40ad86aa1472052ce011cd20944748409d851209e47a5406991e209bc1dd406780ce09fc1458f1080cf3b9c1428eee809f02146b0403b850600e61478fa2805b3c3412b8e0c8053470c5df80c2804f003c16b4025a24e393a011cef11e660a3472d400f804600ac0074023801e008c59281e92426009c0128039012600ec85d9269000e045404e82eb16e222f43b6862d0c3e40a40ed8c490a8a28f40148b67161a2d640278b508053009c0ab8485001e0b2c011839706ea1b14082826b071206bc8e88795005a1d441b880671fea1e4c3cb80290a0a207c39385950d2619fc03487b3014a032204ec0270046003c59281e905960e5c85d800706ea484c0128039147a2cd4172923b06762e2a011c0250072311c04e90dd0072009401380c70046001c05680c70126009401c817c815b2cd451e870916fd02760128039188e00e401280c7166a00e40128023180e00e40498025018e009c199817d0ee628f2013c0270073031c01c80112176008c0568093013a29042708d1f167102765b68a7709c20272056c0ad007200443568d5f0a7a359c0a680d5018e008c06b8a0520c2)))) (q (q (q (ReplayFast.packedGroup 6 0xf46d880ae80a3014425a84bf049a100a028c4b5097e100c2d0820b0916121c28b80510d5e179c09540518a2e1bcc10e8523091612341748362804f2aec15e8aae802f005c234846b0a42145c013843d00a2007c12440518b4e048c6da860704e5009e21a8017004e17e413740278a2e075a00bc5210a2e005c09f843c802f082c24684c301a6005c0458ffb0442148c243848d1c3e4ab200bc00f08ce11ac1008d6a800f001c529800313f500462de8a448003000408c800f003e4bc2000c01106fe0e5c0008027039a00441bf81e50a9e003c5d181e10986005c007805903364b7c130402780220dfc2a7800f0dd2009c5d180e304fd009e5158010802f14f413f4011802e004200dcd1504fd005e02880731125004602c801b000200440fc8607041e046400780270cde19dc1c9824b03361c140598195002e3a447468e691d16093c679401793be005c37482890057363c6c88524804f04640a4401b802204644498149001e024c0538ba304f6411423f40178d1a0a247b08f6b0d923d92008c6070022003c0158630802300042d3811902760522000c00f04ee181c00086310b4600442d28893048e046400d839b00d614f40038027002e044a035c2770002003c30386310b461bba00dc5a30286006c17486ef0a7a1c94733909b0126166c1bf800f041a0dd40a481dd002e113c26387608023003c13b8607000218c42d1889307320d54189400184ee181c15680b3016a00ac0498119001e0e7c1cc80590cee06fc1aa827d06fe131c17880250002430c18990dd00d61ba400883ad19ea149213bc00f023206d688a8e5a823317ec30c800f036a003c812812f0231098618c8305004907d6189802483a3092c09a826082eb3f5c0e88174813b3c841478e5280c7169c02381ee80a3003c031809d00a2409204ec14900c702740fa8d8100c502760078277204a01cc04e8dd92135027604e800e84f7181415c85a30c6109de153800e83e709cc95f4073803e07cc728800f08f2409413b807302c909de47684610a72394430686f1028602cc25b41f3837e09dc1cb81f51ca2003c81281f30aba11cc2308233204a1524306819b09121f8c24392df1a2a0a0c4c185d51b7509de2ae86f083db09ec749409d813a4bbc73c409d813a003a0dfc5390cf21bc20c0c5bd1581050e30382ac812b02540da41358336002c76d403980723a02073c67b0cea071204ac09501c902f62ba80bc81930de41c8879b0f46421484e8bf920fd0316799828b1de102f62bd8180804b02f44df80c51462005c01240c5817a26fc0c782bb180e16f45fe800f25ea018c6028cef09b62ca423a846f17fe30041d88aad0e56031483740bd852e050c55680e7004a032460385370a9202f40828cf70de2119c518819b0c3209fc5ff807d091232fa073c13501ce00940648c070a72426c37885a30c0e18c2073c0250192301c5948aad1ca2118460080e71805050e09a8b2902fe00940648c07028606fc84d4143804a03246038549155a02f409a8b29035e04141ba920b0ea21d2467b8a311a7e3014274928904ee050c1c98164826b06f4556802500420dfc60381ed24da04d215dc02501930aec0648b28826b04d40e8836085770aec6059067181a113455642bb81262c8c60642b3a3ca455c1c0864702a50ab6212800e842308443428084832713940c942a985de00c20b2c23302c906060c086f0838b470c0e242818abe142c154828084df36d4137827b1b850aae08291fc85530cec52b42a7a04a030a152c0030a962afa151c021152505ae0b5836285432b5c0108c96853f32fc6608524850f396c79982871e290a763c283ab034d0a6e068870081f703ec7784299800627fa130c26108790a5e0078024852b0dcc0018370852706f45018362852334541418dc8851b19a447c82e084d714fc26681ee83af369c37940f58b4e07bc0eb40958fbe08ca018cabb00a602540188b3700a6003c1b68c09012a00443818053012a004407a830d164642ec53940f580a60254007836d181214b4008854114ea154c29e90bb0d5a1bcc3f387eb197a1f6c856833f0c12065c275814d0386329421c8d0107d5029613580a48033006407a40d781ae03d2014c26b0051034e06980f48203040407a400f801e03d209ac26b02690836135820c84ff09ac24b427d84d60e1a0a1c26b028509de135827684eb3a0c07a41b3836603d20cdc26b033509ce135884c83ff07fc07a40a784d6029a138c26b25a109b6135871284d309ac2c8426784d63822132c26b0aed0476135811c84c309ac84b4257a4d203d2126c26b17ad092e1359230848f09ac6e54245a39e03d2120c26b0ac508f61358cec846b09ac89e422d8c3e03d2112c2a301e9088e14f80f484430a5c07a421f853a03d210ec29901e9084e14880f4840b0a4c07a420384ce03d2066c0cd01e907be135822483d309ac16941df84d60b520eec26b05ad076e16780f483af18a407a41c5855a03d20ddc62d01e906e631180f482db087c07a4165854a03d2065c0cb01e9033e06780f4829f099407a413f8c5e03d2095c1b901e9039e928874501ce1cbc1428fdc812b2aec00780f5188a0db467b809518123b5486e91f9213616d434584850a6204ac447888d14ea283c53986b70a8a06bc09f817f06fa364c6d486e50dc605943ed87d30966) (ReplayFast.packedGroup 6 0x1c12106c5b90301026e1f281050135081e2ef80c6800300042c2405980020162100c001204d024e000809283fb000414041fb8002193a0fcc0010c9907de000842a8253000409441f5800207f20f6c001121107a6000890483cb000448341e1800207a20efc00105b5075e00081fa83ab00040fb41b18002220a0d6c001191506ae0008a50832300045a44183800229620c0c0011821058e0008c1682c30004519415780022d2a0a3c0011655050e0008c1c822f1ee406340df9de238440b08251042e3cba06bc0011825001624380052035005e00080df022e009400b87770402050a00bc08d0dda045c0ed81c5075602340ed810d022e0134376869f0d2e031c00b85e501ad005e00b867d095217240d540df81be055c04681170dda0eac0a380fe82af000427d808d0dda1a8408b843b018e367c2d787850eb608c408f40df89f602343768697022e00940ed81c50f0a0a7406f81ac828f13ec04686ed0d3e1a5c21d80d681d30004074820102e238fa06ac70f1e26196441640119e4a004477882f70049004600882f900490046000804d1d8205c411b8207008e4a241a181471e360bb406a85bd0302004462c8b3d063645520a1cf2505ee0bec17c8ef11e6e1e14760407788ba01da092c54d024904be23381108257494495241238d5a331a08cc1190276433208ccf150266396a06ec00106720cfc09540b180a2031a03bc001022201dc0018119070a02c409181b121021c1413282450c6619143bb868b15e22bdc70d80dc82471dc4000838d0163048c0978385171202c2097c11100ee046447287eb0fb6138c2c385d900b901de00080771382183c081412382460d9203bc11100ee086c08140b1863e0e141fb82650e0a075412240778002041403b866b1ca214e4058407780020e1409780770ee2447c150412f80021dc40954077a46a1dc403b41258002306a091c1250b6d009e000802682331ac42a6406580020192051c68b014504462838001181d043e000820081c7055c07140c78002031a081c001024501de0008162803b0004082820100ed006e026831d0036009402683670039006e35884f709f613b4019804d08f642046f2801a803b023400e40f98002077a06fc18305d1030e000838c81670004018856b107a031a014c0291361014e0008aae805300040148129046600e4303853f052209a2014c1190129007e1f1838501f215c200dc00102e207ec10a89d904563ae2007c0530003007c0078029000200ac30c801a805300a40598133018502ce0818041001d02b62288041808202cc6e3404181663e8a014c0df001e077400f800f072e00a4056835506ae043c0278165085a0002014c0af025e06440e280410051037e0a1801f001e420415340b3850a0442015c257005610d4978402b81be095a00dd2f1033602cc125853f00560a2468b801a83a33a3c13c8f8c80b3164c150833d00b107361f2849a837f09fc1194191847a26c411e844880c3061c03081a6825f2c840fa40c5825e03120bbc1771f220a3c73c417784f207b2028c051117605dc11c8e1682ef09443294027804e2a3a0b1cc4500422b5208cc53f03a103e630580f8802f005c08640c38186003a042c565010900e608c803882bf0b8c1a1414999ea0a0c6ab40519176093c02841438c4a0002095c9f300422952091cc1700422aba08cc283050a3a4a089c4070c7220ac41d40e3817e14cc3b187b10762190206cd17b0a09034e105820f009d034679f85248183180c06840b58a6602fc3a39251029a1efc1f9409382c6024a057d23f06220092049c99301822b42035cfb5051e3a2a021c04304d501661518b9480a3090c12c8e12807b04cc81240339b3e00cc27986bb11ea086401e869702ed00ce27986bb0dbe00cc8f2905d0bd900f641a804c806713cc76a804d063900be108923e802f182c33e4005890e00146f4843121b50016291803d000a0c2400b830f0a2e024c3794017807a0014184830f097e12d400b803308060bfc01740338b4208d2017c03d000a0c3c0574017802e0014031802f1a1e0a1467e402f85060a3c6e14017802e12fc25a802f006609bc06c812d0482100a019c017097e12d44388403025a4092017c063000b00f429188730616016401984b5097e00bc2018005002e014467e8123051e36d40398dc280a300cc439802f096a12fc20185ab002e19ec0358249027633d414780511ac501ae25a84bf005e100c33d8033002e0774000813b1ac60a3c67a4033807a21cc18585230066016602c83628067130c0178ffb000a005c0358213043a36ec6a08dbf1b8633f42ea841b038627da017c03d10e60c2c291802f0066024e10e8362806721cc2d5811c805f21cc2d5811d000a00f4439830b05d6005c1f2800f012636d410980591b7635046df8db91b8633f40e1802f083600cc54b8ad10f560d3439c815e81271f1c01e4005807a21cc185852306c6024c01e800510e616ac02c8d03016a343c08e821c816b0a14007838f0802342c32f8255073a2a4c23b8473172a33d401081fc812700f400280170a46148425f84c30a2e12d42018ffb00d601646818cf1053e094c1c7819100e6343c142800f143101ce33a889280d7148c01e8e6d10e5016600b885480a31de411182791b6900f602882270916121c26084b5007a16ac336403d80a2)) (q (ReplayFast.packedGroup 6 0x35a055c0ab04bd00b640e83fd0059016602c8146805b056c0168f0f1e1a09641628e0a82b7056c3258f1f047e3bda0adcf0f02b63c32016c1b104aa00b411f82c51ded06c678f82530476383c1628ef881f3003c2ee80f90136383a0d5cdbd024902a6054825e834705dc6db41a18312003a082c5a9022102f605e84d0812f041404b419b820a0bd207ec10501f9065e08281f4832b04140ef410f820a043a06dc10503a9019606d806481b303640324189843601920bec47100c905de237806482eb1194032416f88c60192098c13100c904ee09d8064824f049c0324133826601920b6c47900c904de09b8064827304e4032416783d60192079c0f300c9032e0658064819f033c032414983c60192011c02300c9006e299801a827f083c0ba40938042024a09ec02904e9023604686ec826b00a43bb412d805208b208ec029027d0236014808c823700a40dd409787ca025a08cc3e5078904461f283ca820f0f941e340f987ca17d2077c45d022103a61fc811081cb0fec08840db88d6044206cc45f0221034e2f38110818b1004088408b81160442047c08f022102f61ee811081730f6c08840ad8356000c4fc40a78532060a052c1e90006227a051c1b1000621d2044c08903c902760f680031145026601481b30de1024e00181e5028e024c01290bb024a137c3fa86b516460ccc3f581430fb605f43698069001d024e00181470e0605841869155012602561088142812715440fc40738006051a034c5db018d019e088847500c9018e35983d10bb2138c3ab87190fb6028a023c4730221010e09280411faa42e40cb4041831e000c09291c7095900f60bd818f0006426c019868b024a198c256403b8052095a01cc4fb056500660148018806f0e9c02585ad079a1bba018c1f7006100ae01f802b07f645c2015c6ed07f644da014c02b0de200a401b8435204900a60148039136100a601b803d079200f401d802b0052224c3784029807200a201ec039046617ec020403b8076027401c803d026a025201ec625006e40940948062806f00ec01c803d006e02b201ec1310079010601c80e4807b00e401e8069007a011c020803910aa019a020c03d007201040218046807b011c01e80470bf6036a023c039050e00e4015804721b2052413f4063807200ac14881be808f00e4161403d8156066a01dc02b0de100de24e8232805700ec015813b03c100ae015828f006e3cca01dc02b007600de01580b9007a00dc02385a70239011e4d886790272077201ec02b017214f429f8de915be26c497886790ef100de0158289017200dc4d892f11c3a2e8c751810725d2019201bc02b04f20a0c37480b90a7e011c01e867500e6029c7ca825b2182093436283e500c60bac01b8ece808f07447cf8679112500f601582830dd202e429c853f007a08cc449800104ba049201ec5a7005602e429f86790ef2078409d81b48073078401180f8805700ac01c853f015a21542fd80e4807314fc01e402b8a7200e401581f51cb500ae0158539020500e602385390a7e00e411989b10dd201cc44980010d1a0492015c53f0056019481282b51d020784015c02b012614fc01180ad0132215437480e48133008c05685fb0dd900ae04980990046000c29e853f08ee04442dc8ab723d622140a6868b0055026629c836a8127003c15b8118808f0abc08c402b8a7a14fc4d88de90279006e05f80d90f95005e22d8110802307c403240018002026404980470022005c351801b03fd00460008099002e024c02386a3002214fc0ff8df9018e02ac92d81ce8023011c351804d017a065408780108003026400b80470d4600943508023040a087c015855b255a000417e40998126011c3518099015a09b401c4093808e1a8c04680a5012602b409a82328127029402386250c3602343518025009a1a84011819506ce024c07440a5811a17ec04ec4510133008c0f040478dda02343128099204a1bb492286ed011a011c05640998dda023401180ad0bf6011e11981350dda186c310820b031606dc36b84fb2286011a00dc02301a611945b8801b0dda42041018855034619f40968655022d011e310861b011a09cc0cd8047013209f408b409180fe177c3a78e4d0f7a1a2c39b85c7048902160b681c480d713e408840478b3617940b3818b0109008e02381db08f204141b380250046030c86182b10249008e011857f008f008c0a381db08f2014c1b68025008e01ac861812480d705fc0f280c307ee137c1ba87f8808f011c02cc37d0285011e0bf81db08f2014c1b68025035e072c80787e7218604943fa80c2804704ec33c81db008e008c06281da808f04cc0ed8267024e19e402381db00b215bc08e81a10cf645d425e84cf0dbe07f404e405983b601642d581f280b3011c10581db062a02440f785a100b201aa048c1db0016109495f406b81de046c10e84bd099e1b741aa81fd0121016603581da808f076c031804703de15bc093805900d7004c212817680b3062402380631042082c08d821d097a133c0b780a504e2016403540d7956a000c06b41f78552000c0fb422388060442110c469022108061608200800300042ad8292843b061408d421b88ee044208dc189023508668728fc881471b2c30880a2842b13c408841918322000c541421186ea447c09240c19b3e426c2d190fb0182) (ReplayFast.packedGroup 6 0x3c23088ed008205b200bc021008e05bc05f8047004200bc00d804d03320494034853509d2121c2a488ed00e6005c00c868b09c61ad436588290de21f0403c861108423a441d785bf033a1802023c02f0042011c02b804183ce010203cc021005e14d427484870a922f8c0544073a136008202bc02f25120082023c021005e14d403140418042000c06b80b5028d00be00d80250006104c01781c30086000c02080bf03010106010800f0006019c0b780d701aa0602017c0212136000c20980210a7200a400d8057008204b408d8225008e018c0b880730c9200ba039c13120ed011e34580410c220574021800f022a00840018181224a005c02380d7024a101c0198bf102861294089405780ae057401085390036018c0b88e4880c700445fa40578006060434580210a72006c02686f10c2204b408d9125042a011c09281530316034c36f404782ba13646f68120808704d4010402d811e01e200dc021003600b4097401b803600b402380208037003c0218057005a031c15f801b024a176c0318fa1018e031412d81ce80c7003c02b80c700860afc0168063018a170c0858f9c80c7031c0078057003604942ed90690085006e0108043018e0afc03d8057005a08547ce801b0172034c35e88250702173a00dc043018e0afc02b801b1f4209641218e2d058e3dc200dc02100f600b400b8215018a010c00d8003028e060406b87470b2e3f1202bc05700fa00840018e510301015e00d8003028e015c010846100f9015e15780430256035a016c04300e6006c0638057005a1c0c06d405780e6018c001805702d2058202bc2af018e010c02b8073004246cc09287d102b601f60ca804280e7006c0018147007601cc09280430042000c063807f041a377403e8461012206b203ec00f04c6149a03dc063011501ce76a802080c7010c0c78063082e01cc04a80030036051c039804300c602fc2998021035e05e403d91b3029a1d2c862407b8086006c0c780db00c601cc071807d00f6020407c80c6810300840018461251206b203dc043003600840018ddd2512055a039c0210086006c03180170006011c0078147230e035a031c0210006018c03981250086015c2a180210006035c22a818080e70084021801b031e036c83b4063825e0602021c02100ce008406380430bba05b400740438086018c06380210022000c0b0801b028e05e401d818100e6049404084e51a1244a420987bd23661c6c8864073810213942ef8d330cc901c61a980c680c700840b780d680af006c0394043804205bc06b80210006015c021851f02c1010e02b802100ce0f44021840702da003c83b81250bb2138c00d800300c607ec0c187030a4e12141d287b50d6a05fc87440638c72018a02bc02100ce010c0b6800f20ee05bc0c787170b6a13a482b803c808700840bb820c8037006c020cd9f004100f606b8407001e00840018143006241dc03181248037008400d816720ee006c0108067024a138c0b6800f0bb205bc0bb86110006060406b8533080e0f443db83af0762048c209401b8076000c0c0801b0042000c01e814d00ad00f603d801b004200f41d781230036024a01ec003082602fc01091a310521cf40cc80210006010c0b0401b80760834298848f0036008400180bf011a136c0bd803d028601042f7833f1daa0492020c6b70042143c2888ed5024a010419f873b0e7a1c6c84287c110661bdc0388422807b123c01e8020812b000c0b0841301c60602049c0030825023603d808b8006058203dc02103ce006c32b80c7032a00b203cc08b0685006e00d91310041006e007801b00f21ab40464079824a000c2da8161067e0d04345808c8037003c06380790d4e006a03cc02108c2000c06b8161003601ec19d8193008d006e01084610006035c72881610302104c00d83b1008d01d632b819480af43242094055830e02f2010c003004200ec0c04021818e0154010800302c614b40818147035e07a404e80930826135402b8189001e347c9398d1b0129015e26a80290a5a15643f58bc50fd23fd43e0807900ea47ac1d885730386054421087cb083e163c204840b0e16202c396861501d617748bf84af07490156010800302c614b408185590fce1f148078147035e065c4a9807f005a035c07781948043000c0b1852d020615643f987370042065c96582af0059008600181630a5a0084007818902ea035c3c783b1036500860018163020600840b0814701260154209852d0ab21fa43a48e8702ba009426a80031a36347c09287750285015629685590fda20543f48ff50fce1f140d78541000607a404e81c300aa04dc0498413090a13543fb849523d60ed41d78419083601ac06c879901ae19fc02b8661107617441e7822280af17f431c86370dcd015601681391c210086001818f01860084296906103ae1f9c80780c7005a051c0da8195027204cc02b8055038637f202bc18f018600840eb90610fce403c0638003028e06d4007802d032a015c0c08179035e0abc3f688150fd23fd43a481ab0826141469f88f70836096433441ab8126030a02bc0570102019202bc0030042051c1a3802502f241843f590ad0a5a015402b85c5029a0d4c0d58412836b000c0108147035e00b4157802300f6368c2dd80d708ae06020d9c093082501661528058836310c41a8415b88c2))) (q (q (ReplayFast.packedGroup 6 0x1260848000808f017c000403f81e2000201dc43f000100d6935800080631d5c000402da2c20002015d07b0001009e6fb800080470fbc000401f9eaa000200ece19000100660118000802b385400040138bb60002006c2c10001002615e8001802e00c42a8800900020492004c009069e031a004c00910624274005d1070089002626f86b50d9e1b4c2c480090d020824022852b0052002c006809d06f217045fb86e5052a16c4902400980120114295800b0d6a486c2c48019008a441c3f987a50fce4214875852b09be027405283790b820c8c7d8805b0dfa1b94371880c801b1a2c0ec802d0041002626f80090e2a00ba005c02f001300ec0098089001200641b2831f0ae20e141f1801f04ca43ec0a7800d01fa0aac00a825f00161afa009c00900260f8a004c01b007600ac00b80090032065c01480051e5235b46b4817f0186140c06b801d004e13740928035220e083201ac6b50fce1fac3ed856700b9006600b80350032410a016c53d005900d600b8035029200c401f81250562006a01ac03b041a011c018855103ae068447287e70f8a00d466891ed01c218cc0c6802e806b00c42a8804703ae00bc01a80d6808f00c42a881d7007e049406e81a10d6601140a288e50fd642b43f390eb0d6601041de817b06f2050469340458076083201fc0310aa20002018c02b0185002e0058084801f195c01840018002003a01bc657016500d603b800e8007195c001402d827a003a015c135001d009e8f0800e8047195c6f140138ce6003a006c645001d002e0dc800e80130ddc00d4005801203a40728005005900260028009001604c409d81c50056012408085a50232003434d90dd004a0ba491f400b800a002c01180130222167c0164013800a0124022800b004e00240878197030a0ebc01a800f23c6049413085d9002500d6073802d82b2031a011c00b004e00240878197030a13bc0118049034d008e00580270012043c0cb81850046066c1a8805107c215b407b822f00dd008e015800b0012009c0028433085e10a41e080ff090e043c0cb81850046153c3f191948047083c08784ef090e065c0c2854f03a6080c0b985cb0b7e02c2005c03f000a009c004810f033e09842d48351000a00fc015843301fe10a421780270012043c0cf81970a9e09840578105090e37d2004c0050016049401180090866039c0164009800a00d401f800901be031a01ac00b024a36dc016c0c70bbe3cba011c00b024a003c2ec8037004e00141d7826100271a2c8c687eb11ca030a005c00b000a004c011802b009e03fc099843304bd008e01b8013000a011407f85a50862008a009c027000200dc00280130012011401f802d0862040400780c7032a177409380531d3a011c0508e56805b004c01f8009001e001406385dd005a020c08c856d04624a42016c03720a5008e82981188027001401b80130046012c0124023a47e0bac50180fa8027004c0118355223e01647934023a2c6009401a8316802704fc1aa916a801700dc00280130016027c0158023001e00b406581c50272031c2ee804700a7085c08f404b806a0c62023ce571dda3cac75d8301008d00b6011800b0056065401640238016004c002802302fa031c04b80de806f012c01b4023802600ac00280510196008c0e2405186a215b46db8005018e025c1188050809701242178499020d00de024802b039a1bca016c005020200da015c5a50361009e0028777001e012c080802b005a00dc0e2804f02de033c0d18131004d00b6002804b02021ddc00785390a920ebc30885a506a2046400580450092121c82981651dbe4324092868b004a48fc016835b06aa0344100816e80971ddc00783af055e367c30885a5023a0d4408c804920a63b7c092868b005900de0e2804f008a02aa01ac6a7020900b62ec88e30b19009e08b916703910016002870c803b03bc0074005800a00da00cc023001d001602585ad000a082c029801d0032015410f821300ae146428d82290a76411c1848111032a052c094806d006a02dc013802d082a018201ac4c5034a0614077803480af0154109801d029616b4025801900a604a4002820b229a0d0c032818700ae39440cb81bd06c60c2c1849117034e0444016405780aa06540294055803a082c025814b000a04a40358343030e16b400c8053018e015c00782bf086601cc101806900aa062c09280ed17a501ce218810c80d70704066814f086e043202bc01d0296012c07a805700ca03340a7810c80cb16b4025801904160d0c0c381a9005a43f408840579ca2014c0948005032e06f42179020803b019402b805300d210cc097801c80d3012c2d681110862423a032c05700a6065472880c7021e088403f8e1080af014c04d80e480a7012c2d6843100ca423c088402782d63dec0af40038006009a023c003010d010e0018aee8083000c4f8403d80062bf2017c003157d00860018ab68037000c53d401980d613bc088401780a6000e01d80030302006c0128021005e006c0268199024a000c00b8019007a059c02080c106ea019c0b0814709c6185a020c021005e006c0cc81250a6a13a40018161028e050c0aa834b02f21874359910306ea1a2c05d403d8032010c010802f09d2415c033816f0079006603c80bf002e00840178199024a022c1a58e8a802f008401784e9002e) (ReplayFast.packedGroup 4 0x13c017800d000605bc033803f01ad001e29c8003818e0004001800900ae030c017800109c2017a001c0010006049403880c70032004c7d94003a23e0dd400080c70006015c00b80c280030104003801b001a05240c29175209603cc00080151e69001e00380110186002c09280c70006004c02a800e8017008400587e7038e00bc02c80010df5008688f837500161fcc3d2802d018d00460038041005200140088037024a25e406180210092031a008c011024a1dd402680388023030c006805c800f003400384f502de008a003c01f000e00340b780230022014406b8047005d008e00f8007014e00d4056401f801a019a003c00d00ce003429c80630146367c096811b053618cc3088033024a426c345801f004e001c40984e90d5a008c01240178432005a01bc037002d017e06480168093012400b4045802e14bc022403f808a00fc00b405d8562005a01ac035008900b60168016805700ac00b401f803e011202dcd51002d015e1a6801680ab0d3c00b40098012005a029c37b002d008e00b83450045014683b8124809f367c84d832f0c221a2c319801c801b003400b404b9daa0092006c00d0096013c7ce404b866a031a007d1f30fd61f6c26f804b17ca1b32000c00f0001013e03a8000806f00dc000400380060002025c28d0001)) (q (ReplayFast.packedGroup 2 0x642002c029001600040018125000a25e4007800d0085003e000800700561ed401d80c6800f000c00080090052001c0928033000a07ec4bc803d001b01140254007840e001c017400b801a05bc00140078002000c00380712136367c3458611003a022431980988013000c006800100ce059c0288071040e) (ReplayFast.packedGroup 1 0x400f80028003002c0048001000e001410386b300b6209c3ed80310322014c6aa4005801600240038005007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28445 : (runProg 6 (evenMask 217) (s28445,get4 s28445 0) p28445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h64 h78 h84 h87 h92 h93 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28445 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z829 u78 78),(R Z4921 u84 84),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u104 Z1882 104),(R (R Z5513 u23 23) u87 87),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u49 Z2694 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z161,Z4070,Z161,Z161⟩,⟨Z1107,(R Z5065 u78 78),Z1107,Z1107⟩,⟨(R u104 Z2100 104),Z5761,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R u49 Z2902 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4370 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1324 30),(R Z5189 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2300 45),(R Z6061 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7322 u16 16) u92 92),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4737 u23 23) u87 87),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1602 93),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2518 113),Z6320,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3553,Z7574,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),(R (R Z4952 u23 23) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1966 u40 40),(R (R Z5554 u23 23) u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u126 Z2771 126),(R Z6796 u92 92),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R (R Z5087 u78 78) u84 84),Z1137,Z1137⟩,⟨Z2204,Z5803,Z2204,Z2204⟩,⟨(R u126 Z2984 126),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4403 u23 23) u87 87),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u27 Z1366 27),Z5217,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R (R Z7358 u16 16) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R Z612 u92 92),Z4771,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1678,(R Z5399 u84 84),Z1678,Z1678⟩,⟨(R u113 Z2552 113),Z6386,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,(R (R Z7681 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R (R Z4976 u23 23) u87 87),Z997,Z997⟩,⟨(R Z2017 u40 40),(R (R Z5574 u23 23) u87 87),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2816,Z6902,Z2816,Z2816⟩⟩,⟨⟨Z263,Z4195,Z263,Z263⟩,⟨Z1221,(R Z5117 u78 78),Z1221,Z1221⟩,⟨(R u107 Z2233 107),Z5956,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z423 1),Z4563,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1424,Z5241,Z1424,Z1424⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6186,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3436,(R (R Z7410 u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4816 u23 23) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1774,Z5434,Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z6476,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3996 u23 23) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1065 u23 23),Z5029,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u104 Z2083 104),Z5619,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6934,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z300,(R Z4292 u84 84),Z300,Z300⟩,⟨(R Z1279 u29 29),(R Z5162 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2249 43),Z6012,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7291 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z488,Z4628,Z488,Z488⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),Z5299,(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨(R u49 Z2490 49),(R Z6276 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z776,Z4891,Z776,Z776⟩,⟨(R u107 Z1828 107),Z5485,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,(R (R (R Z6565 u64 64) u92 92) u128 128),Z2650,Z2650⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4928,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1898 45),(R (R Z5517 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),(R Z6766 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z172,Z4092,Z172,Z172⟩,⟨(R u30 Z1112 30),(R Z5069 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5767,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2942 u125 125),(R Z6997 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z356,(R (R Z4383 u23 23) u87 87),Z356,Z356⟩,⟨Z1341,(R Z5199 u84 84),Z1341,Z1341⟩,⟨(R u45 Z2307 45),Z6076,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3319,(R Z7330 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z551 107),Z4747,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1625,(R Z5344 u84 84),Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6334,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z4960,Z934,Z934⟩,⟨(R u104 Z1970 104),(R (R Z5560 u23 23) u87 87),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2776,(R Z6819 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z225 65),(R Z4156 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u94 94),(R Z5096 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u43 Z2214 43),Z5829,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2989 126),(R (R Z7157 u64 64) u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z390,(R (R Z4407 u23 23) u87 87),Z390,Z390⟩,⟨(R u27 Z1384 27),(R (R Z5222 u23 23) u87 87),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2330 45),(R Z6130 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z616 u92 92),(R Z4786 u84 84),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5412 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),Z6404,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3918 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,Z4985,Z1001,Z1001⟩,⟨Z2022,(R (R Z5580 u23 23) u87 87),Z2022,Z2022⟩,⟨Z2830,(R (R Z6916 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z270,(R (R Z4200 u23 23) u87 87),Z270,Z270⟩,⟨Z1227,(R Z5121 u78 78),Z1227,Z1227⟩,⟨(R u107 Z2237 107),Z5970,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3067,(R (R Z7201 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,Z5270,Z1428,Z1428⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6208,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3452,Z7419,Z3452,Z3452⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4822 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,Z5438,Z1780,Z1780⟩,⟨(R u113 Z2614 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),Z5042,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z2087 104),Z5629,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6945 u64 64) u128 128),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4314 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1304 u91 91),(R Z5167 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2269 107),Z6024,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3201 126),(R Z7296 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z501,Z4640,Z501,Z501⟩,⟨(R u30 Z1531 30),Z5304,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u49 Z2496 49),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3500,(R (R Z7487 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z811,Z4900,Z811,Z811⟩,⟨Z1841,Z5494,Z1841,Z1841⟩,⟨Z2665,(R (R Z6628 u64 64) u128 128),Z2665,Z2665⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4934,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z5543 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z185,Z4108,Z185,Z185⟩,⟨Z1122,(R (R Z5075 u78 78) u84 84),Z1122,Z1122⟩,⟨Z2175,Z5775,Z2175,Z2175⟩,⟨Z2962,(R (R Z7030 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4388 u23 23) u87 87),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5205 u84 84),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2311 45),Z6092,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3324,(R Z7339 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z579,(R Z4755 u78 78),Z579,Z579⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5351 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3599,(R (R Z7629 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4966 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u104 Z1981 104),(R (R Z5565 u23 23) u87 87),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2783,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),(R Z4168 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1212,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1212,Z1212⟩,⟨(R u43 Z2224 43),Z5847,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R Z7175 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4420 u23 23) u87 87),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u27 Z1416 27),(R (R Z5228 u23 23) u87 87),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2336 45),Z6152,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3394,(R Z7392 u16 16),Z3394,Z3394⟩⟩,⟨⟨(R u45 Z625 45),(R Z4796 u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1742,(R (R Z5423 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3982,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,Z5014,Z1005,Z1005⟩,⟨Z2048,Z5608,Z2048,Z2048⟩,⟨(R Z2837 u87 87),(R Z6920 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z289,Z4224,Z289,Z289⟩,⟨Z1247,(R Z5149 u78 78),Z1247,Z1247⟩,⟨(R u107 Z2241 107),Z5980,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3076,(R (R Z7237 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z466,Z4574,Z466,Z466⟩,⟨Z1432,Z5280,Z1432,Z1432⟩,⟨Z2435,Z6220,Z2435,Z2435⟩,⟨Z3462,Z7430,Z3462,Z3462⟩⟩,⟨⟨Z750,Z4837,Z750,Z750⟩,⟨(R u43 Z1789 43),Z5473,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R (R Z6530 u64 64) u128 128),Z2628,Z2628⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨Z1098,Z5048,Z1098,Z1098⟩,⟨(R u104 Z2091 104),Z5642,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2873,Z6959,Z2873,Z2873⟩⟩,⟨⟨Z331,Z4340,Z331,Z331⟩,⟨(R u30 Z1313 30),(R Z5173 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2273 107),Z6034,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),Z4684,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),(R Z5314 u84 84),(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,⟨(R u113 Z2508 113),Z6294,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,(R (R Z7511 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z821,(R (R (R Z4907 u23 23) u78 78) u87 87),Z821,Z821⟩,⟨(R Z1859 u40 40),Z5499,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2677 u84 84),Z6680,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z4942 u84 84),Z906,Z906⟩,⟨Z1950,(R (R Z5547 u23 23) u87 87),Z1950,Z1950⟩,⟨(R Z2759 u62 62),Z6788,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4124 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R (R Z5082 u78 78) u84 84),Z1128,Z1128⟩,⟨Z2199,Z5782,Z2199,Z2199⟩,⟨Z2976,Z7050,Z2976,Z2976⟩⟩,⟨⟨Z382,(R (R Z4398 u23 23) u87 87),Z382,Z382⟩,⟨(R (R Z1359 u92 92) u94 94),Z5213,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R Z7351 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z590 u16 16),(R Z4765 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5379 u84 84),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2532 49),Z6372,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R Z7647 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3869,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R (R Z4972 u23 23) u87 87),Z993,Z993⟩,⟨Z1988,(R (R Z5569 u23 23) u87 87),Z1988,Z1988⟩,⟨Z2795,(R Z6885 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z247,(R Z4188 u78 78),Z247,Z247⟩,⟨Z1217,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1217,Z1217⟩,⟨(R u107 Z2228 107),Z5857,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),(R Z7181 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u104 Z398 104),Z4556,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u27 Z1420 27),(R (R Z5232 u23 23) u87 87),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6168 u64 64) u128 128),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3417,Z7399,Z3417,Z3417⟩⟩,⟨⟨(R u109 Z657 109),Z4809,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R (R Z5427 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6450,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3654,(R (R Z7802 u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3992,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1009,Z5020,Z1009,Z1009⟩,⟨(R u104 Z2079 104),Z5612,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2841,(R Z6930 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z296,(R (R (R Z4257 u23 23) u84 84) u87 87),Z296,Z296⟩,⟨(R Z1251 u87 87),(R Z5157 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2245 43),(R Z5992 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7253 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z475,Z4592,Z475,Z475⟩,⟨(R u93 Z1506 93),Z5287,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6248 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3467,(R (R Z7443 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z772,Z4870,Z772,Z772⟩,⟨(R u107 Z1815 107),Z5478,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R Z6552 u92 92),Z2645,Z2645⟩,Z3716⟩⟩,⟨⟨⟨Z157,(R Z4060 u84 84),Z157,Z157⟩,⟨(R u30 Z1103 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u104 Z2095 104),Z5651,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R u104 Z2882 104),(R (R Z6970 u64 64) u128 128),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z347 u87 87),Z4352,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1319 30),(R Z5179 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2277 107),Z6044,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3234 u64 64),(R Z7315 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4712,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1579 27),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2513 113),Z6304,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,Z7547,Z3545,Z3545⟩⟩,⟨⟨(R Z825 u78 78),(R Z4914 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u104 Z1875 104),Z5505,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2682 49),Z6696,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4922,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,(R (R Z5514 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z6745,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z162,Z4082,Z162,Z162⟩,⟨(R u30 Z1109 30),(R Z5066 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u104 Z2101 104),Z5762,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u49 Z2911 49),Z6987,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4372 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1325 30),(R Z5191 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2301 45),(R Z6062 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7325 u16 16),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4743,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1608,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1608,Z1608⟩,⟨(R u113 Z2521 113),Z6322,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3555,(R (R Z7577 u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z4953,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1967 u40 40),(R (R Z5555 u23 23) u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2773,Z6801,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1140,Z1140⟩,⟨Z2206,Z5804,Z2206,Z2206⟩,⟨(R u126 Z2985 126),(R (R Z7081 u64 64) u128 128),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z387,(R (R Z4404 u23 23) u87 87),Z387,Z387⟩,⟨(R u27 Z1381 27),Z5218,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2324 109),Z6116,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,(R (R Z7360 u16 16) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z613,Z4779,Z613,Z613⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,(R (R Z7684 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R Z4978 u23 23) u87 87),Z998,Z998⟩,⟨(R Z2018 u40 40),(R (R Z5576 u23 23) u87 87),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2818,Z6903,Z2818,Z2818⟩⟩,⟨⟨Z266,Z4196,Z266,Z266⟩,⟨(R Z1222 u23 23),(R Z5118 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2234 107),Z5960,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3047 u91 91),Z7191,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u65 Z434 65),Z4565,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,Z5242,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6194 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3437,Z7411,Z3437,Z3437⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4818 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1775,Z5435,Z1775,Z1775⟩,⟨(R u113 Z2605 113),Z6478,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1067 u29 29),Z5031,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z2084 104),Z5621,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R Z2863 u40 40),Z6935,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z302,(R Z4296 u84 84),Z302,Z302⟩,⟨(R u93 Z1286 93),(R Z5164 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2250 43),Z6014,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3117 45),(R Z7293 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z489,Z4632,Z489,Z489⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),Z5300,(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨(R u49 Z2491 49),(R Z6278 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3495,Z7480,Z3495,Z3495⟩⟩,⟨⟨Z808,Z4895,Z808,Z808⟩,⟨Z1833,Z5487,Z1833,Z1833⟩,⟨Z2651,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2651,Z2651⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1899 45),(R (R Z5518 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),(R Z6767 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z176,Z4100,Z176,Z176⟩,⟨(R u30 Z1113 30),(R Z5070 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5768,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z359,(R (R Z4384 u23 23) u87 87),Z359,Z359⟩,⟨Z1342,(R Z5202 u84 84),Z1342,Z1342⟩,⟨(R u45 Z2308 45),Z6082,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3321,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z556 107),Z4748,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1626 30),(R Z5347 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2525 49),Z6336,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,(R (R Z7611 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z959 u23 23),Z4961,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1975,(R (R Z5561 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u126 Z2777 126),Z6824,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4160 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),(R Z5099 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2221 43),Z5831,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2990 126),(R (R Z7171 u64 64) u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z391,(R (R Z4408 u23 23) u87 87),Z391,Z391⟩,⟨(R u27 Z1385 27),(R (R Z5225 u23 23) u87 87),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2331 45),(R Z6132 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3384,(R Z7388 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R Z617 u92 92),(R Z4790 u84 84),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5418 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6412 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R (R Z7732 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,Z4986,Z1002,Z1002⟩,⟨(R u104 Z2032 104),(R (R Z5581 u23 23) u87 87),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2834,(R Z6917 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z276,Z4202,Z276,Z276⟩,⟨Z1241,(R Z5123 u78 78),Z1241,Z1241⟩,⟨(R u107 Z2238 107),Z5972,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3073 u64 64),Z7210,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z455,Z4570,Z455,Z455⟩,⟨Z1429,Z5271,Z1429,Z1429⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6214,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3454,(R (R Z7422 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4823 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,Z5439,Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5043,Z1095,Z1095⟩,⟨(R u104 Z2088 104),Z5631,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2867,Z6947,Z2867,Z2867⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4316 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1307,(R Z5169 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2270 107),(R (R Z6026 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7297 u16 16) u92 92),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z505,Z4648,Z505,Z505⟩,⟨(R u30 Z1533 30),Z5307,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u49 Z2505 49),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R (R Z7488 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z812,(R Z4904 u78 78),Z812,Z812⟩,⟨Z1847,Z5495,Z1847,Z1847⟩,⟨Z2671,Z6640,Z2671,Z2671⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z4936,Z883,Z883⟩,⟨(R u109 Z1930 109),(R (R Z5544 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z6779,Z2750,Z2750⟩⟩,⟨⟨(R Z188 u84 84),Z4112,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1124,(R (R Z5078 u78 78) u84 84),Z1124,Z1124⟩,⟨Z2176,Z5776,Z2176,Z2176⟩,⟨(R Z2968 u62 62),(R (R Z7033 u64 64) u128 128),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4389 u23 23) u87 87),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5207 u84 84),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,(R Z7340 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z586 u16 16),(R Z4758 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1659,(R Z5375 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6356,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3601,(R (R Z7631 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R (R Z4969 u23 23) u87 87),Z990,Z990⟩,⟨(R u104 Z1982 104),(R (R Z5566 u23 23) u87 87),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2787,Z6864,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),(R Z4172 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1213,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1213,Z1213⟩,⟨(R u43 Z2225 43),Z5849,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3005 43),(R Z7176 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u104 Z395 104),Z4457,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u27 Z1417 27),(R (R Z5229 u23 23) u87 87),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2338 45),Z6156,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3395,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4799 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1745,(R (R Z5424 u23 23) u87 87),Z1745,Z1745⟩,⟨(R u49 Z2578 49),Z6444,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1006,Z5015,Z1006,Z1006⟩,⟨(R u104 Z2076 104),Z5609,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2838 u87 87),(R (R Z6922 u16 16) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5151 u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R Z7238 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z470,Z4575,Z470,Z470⟩,⟨Z1433,Z5281,Z1433,Z1433⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6230 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3463,(R (R Z7433 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z752,Z4859,Z752,Z752⟩,⟨(R u43 Z1792 43),Z5474,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2636,(R Z6540 u92 92),Z2636,Z2636⟩,Z3710⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,⟨(R u30 Z1100 30),Z5051,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u104 Z2092 104),Z5646,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u104 Z2876 104),Z6960,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z335,Z4346,Z335,Z335⟩,⟨(R u30 Z1314 30),(R Z5175 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2274 107),Z6036,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z7307 u16 16),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4692,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R (R Z5327 u23 23) u84 84) u87 87),(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R u30 (R Z1544 u29 29) 30) u62 62)⟩,⟨(R u113 Z2509 113),Z6296,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3519,Z7517,Z3519,Z3519⟩⟩,⟨⟨Z822,(R Z4911 u78 78),Z822,Z822⟩,⟨(R Z1862 u40 40),Z5500,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2678 u84 84),Z6684,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z4946 u84 84),Z908,Z908⟩,⟨Z1962,(R (R Z5548 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u126 Z2762 126),Z6790,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4128 u78 78) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1131,(R (R Z5083 u78 78) u84 84),Z1131,Z1131⟩,⟨Z2201,Z5785,Z2201,Z2201⟩,⟨(R u126 Z2978 126),(R (R Z7052 u64 64) u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4400 u23 23) u87 87),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u27 Z1361 27),Z5214,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2317 109),(R Z6108 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z591 u16 16),(R Z4767 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5381 u84 84),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2549 113),Z6376,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R Z7648 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z994,(R (R Z4973 u23 23) u87 87),Z994,Z994⟩,⟨Z1989,(R (R Z5571 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2801,Z6889,Z2801,Z2801⟩⟩,⟨⟨Z258,(R Z4192 u84 84),Z258,Z258⟩,⟨Z1218,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1218,Z1218⟩,⟨(R u107 Z2229 107),Z5861,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),(R Z7183 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u104 Z399 104),Z4560,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u27 Z1421 27),(R (R Z5234 u23 23) u87 87),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2360 109),Z6174,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,(R Z7401 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u109 Z659 109),Z4810,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R (R Z5428 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R Z6454 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3656,(R (R Z7826 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3993 u23 23) u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,Z5023,Z1042,Z1042⟩,⟨(R u104 Z2080 104),Z5613,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2844,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4259 u23 23) u84 84) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z5158 u78 78),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u43 Z2246 43),Z6000,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7255 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z477,Z4600,Z477,Z477⟩,⟨(R u93 Z1509 93),Z5289,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6256 u16 16) u92 92),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3488,(R Z7448 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z773,Z4873,Z773,Z773⟩,⟨(R u107 Z1818 107),Z5480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,(R Z6554 u92 92),Z2646,Z2646⟩,Z3719⟩⟩,⟨⟨⟨Z158,(R (R Z4065 u23 23) u87 87),Z158,Z158⟩,⟨(R u30 Z1104 30),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u104 Z2096 104),Z5753,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R u104 Z2885 104),(R Z6972 u92 92),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z348,Z4356,Z348,Z348⟩,⟨(R u30 Z1320 30),(R Z5180 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2278 107),Z6048,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3235 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4720,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1582,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R Z6310 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3546,Z7557,Z3546,Z3546⟩⟩,⟨⟨(R Z826 u78 78),(R Z4915 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u104 Z1876 104),Z5507,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2688 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4923 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R (R Z5515 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6761,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z164,Z4084,Z164,Z164⟩,⟨(R u30 Z1110 30),(R Z5067 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5763,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,(R (R Z4381 u23 23) u87 87),Z353,Z353⟩,⟨(R u30 Z1326 30),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2303 45),(R Z6064 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7327 u16 16),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4745,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1614 93),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2522,Z6330,Z2522,Z2522⟩,⟨Z3557,(R (R Z7587 u64 64) u128 128),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),Z4957,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1968,(R (R Z5556 u23 23) u87 87),Z1968,Z1968⟩,⟨(R u126 Z2774 126),Z6803,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1142 u94 94),(R Z5093 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2212 43),Z5813,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2987,(R (R Z7117 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4405 u23 23) u87 87),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u27 Z1382 27),Z5219,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6120,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3375,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z614 u92 92),Z4780,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5405 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,(R (R Z7686 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z4981,Z999,Z999⟩,⟨(R Z2020 u40 40),(R (R Z5577 u23 23) u87 87),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2821,Z6910,Z2821,Z2821⟩⟩,⟨⟨Z267,(R (R Z4197 u23 23) u87 87),Z267,Z267⟩,⟨(R Z1223 u23 23),(R Z5119 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2235 107),Z5962,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3052,(R Z7192 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z437 65),Z4566,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,Z5244,Z1426,Z1426⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6202,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3439,Z7412,Z3439,Z3439⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4820 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1778,Z5436,Z1778,Z1778⟩,⟨(R u113 Z2612 113),Z6480,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z5032,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2085 104),Z5622,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6936 u92 92),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z304,(R Z4304 u84 84),Z304,Z304⟩,⟨(R u93 Z1287 93),(R Z5165 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2251 43),Z6016,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3119 45),(R Z7294 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z499,Z4636,Z499,Z499⟩,⟨(R (R u93 Z1518 93) u125 125),Z5302,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u49 Z2492 49),(R Z6280 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3496,(R (R Z7482 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z809,Z4897,Z809,Z809⟩,⟨Z1837,Z5491,Z1837,Z1837⟩,⟨Z2659,Z6620,Z2659,Z2659⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z5520 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z178,Z4105,Z178,Z178⟩,⟨Z1114,(R Z5072 u78 78),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5769,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2949,(R (R Z7015 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z365,(R (R Z4385 u23 23) u87 87),Z365,Z365⟩,⟨Z1343,(R Z5203 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2309 45),Z6084,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3322,(R (R Z7333 u16 16) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z559 u91 91),(R Z4751 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u30 Z1627 30),(R Z5348 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2526 49),Z6340,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R (R Z7617 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z4963,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1979,(R (R Z5562 u23 23) u87 87),Z1979,Z1979⟩,⟨(R u126 Z2778 126),(R (R Z6828 u64 64) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4161 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u94 94),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2222 43),Z5839,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2991 126),(R Z7173 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4410 u23 23) u87 87),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1414 27),(R (R Z5226 u23 23) u87 87),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2333 45),Z6140,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,(R Z7389 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z618,(R Z4793 u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5421 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z6424,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R Z7743 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,⟨Z1003,Z4988,Z1003,Z1003⟩,⟨Z2038,(R (R Z5583 u23 23) u87 87),Z2038,Z2038⟩,⟨(R Z2835 u87 87),(R Z6918 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z283,Z4204,Z283,Z283⟩,⟨Z1242,(R Z5124 u78 78),Z1242,Z1242⟩,⟨(R u107 Z2239 107),Z5974,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3074 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨Z1430,Z5276,Z1430,Z1430⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6216,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3458,(R Z7424 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4825 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,Z5440,Z1782,Z1782⟩,⟨(R u113 Z2617 113),(R Z6494 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,Z5044,Z1096,Z1096⟩,⟨(R u104 Z2089 104),Z5635,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R u104 Z2869 104),Z6954,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z326 u23 23),Z4334,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u30 Z1308 30),(R Z5171 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2271 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R Z7302 u16 16),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4676,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1536 30),Z5311,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u113 Z2506 113),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7502 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z813,(R (R Z4905 u78 78) u84 84),Z813,Z813⟩,⟨Z1853,Z5496,Z1853,Z1853⟩,⟨Z2675,Z6648,Z2675,Z2675⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R (R (R Z4938 u23 23) u84 84) u87 87),Z904,Z904⟩,⟨Z1939,(R (R Z5545 u23 23) u87 87),Z1939,Z1939⟩,⟨(R Z2756 u62 62),Z6781,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z189,Z4120,Z189,Z189⟩,⟨Z1125,(R (R Z5079 u78 78) u84 84),Z1125,Z1125⟩,⟨Z2177,Z5778,Z2177,Z2177⟩,⟨(R Z2972 u62 62),(R (R Z7035 u64 64) u128 128),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4392 u23 23) u87 87),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5208 u23 23) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z587 u16 16),(R Z4763 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5377 u84 84),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2530 49),(R Z6362 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3602,(R (R Z7632 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,(R (R Z4970 u23 23) u87 87),Z991,Z991⟩,⟨(R u104 Z1985 104),(R (R Z5567 u23 23) u87 87),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2792,Z6875,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z239 65),(R Z4176 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1215,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1215,Z1215⟩,⟨(R u107 Z2226 107),Z5854,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7177 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z396,Z4468,Z396,Z396⟩,⟨(R u27 Z1418 27),(R (R Z5230 u23 23) u87 87),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2356 109),Z6160,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3397,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u45 Z631 45),Z4800,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1748,(R (R Z5425 u23 23) u87 87),Z1748,Z1748⟩,⟨(R u49 Z2579 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3652,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3988 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1007,Z5016,Z1007,Z1007⟩,⟨(R u104 Z2077 104),Z5610,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z2839 u87 87),(R Z6925 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),Z4240,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z5153 u78 78),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u43 Z2243 43),Z5984,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3078 u64 64),Z7246,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z471,Z4576,Z471,Z471⟩,⟨(R u93 Z1503 93),Z5282,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6232 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3464,(R Z7434 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z756,Z4860,Z756,Z756⟩,⟨(R u43 Z1802 43),Z5476,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2637,(R Z6542 u92 92),Z2637,Z2637⟩,Z3712⟩⟩,⟨⟨⟨Z151,(R Z4050 u78 78),Z151,Z151⟩,⟨Z1101,Z5053,Z1101,Z1101⟩,⟨(R u104 Z2093 104),Z5647,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u104 Z2878 104),(R Z6961 u92 92),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z341,Z4348,Z341,Z341⟩,⟨Z1317,(R Z5177 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2275 107),(R Z6038 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3211,(R Z7308 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z511 u78 78),Z4696,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z6300,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,(R Z7526 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z823,(R Z4912 u78 78),Z823,Z823⟩,⟨(R Z1863 u40 40),Z5502,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2679 u84 84),(R (R Z6688 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3843,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z4949 u84 84),Z926,Z926⟩,⟨(R Z1964 u40 40),(R (R Z5550 u23 23) u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u126 Z2768 126),(R (R Z6792 u64 64) u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4132 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1133,(R (R Z5084 u78 78) u84 84),Z1133,Z1133⟩,⟨Z2202,Z5787,Z2202,Z2202⟩,⟨(R u126 Z2979 126),(R Z7063 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z384,(R (R Z4401 u23 23) u87 87),Z384,Z384⟩,⟨(R u27 Z1362 27),Z5215,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2319 109),Z6110,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R Z7354 u16 16) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z592,Z4769,Z592,Z592⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5384 u84 84),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),Z6382,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,(R (R Z4974 u23 23) u87 87),Z995,Z995⟩,⟨Z1994,(R (R Z5572 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2804,(R (R Z6900 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z261,Z4193,Z261,Z261⟩,⟨Z1219,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1219,Z1219⟩,⟨(R u107 Z2230 107),Z5870,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),(R Z7185 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4561,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1422 27),Z5237,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6178,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3433,Z7406,Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4812,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1756,(R (R Z5430 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R Z6456 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3660,(R (R Z7831 u64 64) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3994 u23 23) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5025,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u104 Z2081 104),Z5614,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2847,Z6932,Z2847,Z2847⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4260 u23 23) u84 84) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1253 u84 84),(R Z5159 u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u43 Z2247 43),Z6002,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3102 u92 92),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z478,Z4608,Z478,Z478⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z5292,(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u104 Z2476 104),(R Z6264 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3489,(R Z7449 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z774,Z4878,Z774,Z774⟩,⟨(R u107 Z1819 107),Z5481,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z6556 u92 92),Z2647,Z2647⟩,Z3722⟩⟩,⟨⟨⟨Z159,(R (R Z4067 u23 23) u87 87),Z159,Z159⟩,⟨Z1105,(R Z5060 u78 78),Z1105,Z1105⟩,⟨(R u104 Z2097 104),Z5755,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R Z2888 u128 128),Z6977,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z349 u87 87),Z4360,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1321,(R Z5182 u78 78),Z1321,Z1321⟩,⟨(R u45 Z2298 45),Z6054,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3236 u64 64),(R Z7320 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4733 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1591 27),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2516 113),(R Z6312 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,Z7558,Z3547,Z3547⟩⟩,⟨⟨(R Z827 u78 78),(R Z4918 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1879,(R (R Z5511 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2692 49),(R Z6715 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4924,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),(R (R Z5516 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z6765 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z165,Z4088,Z165,Z165⟩,⟨Z1111,(R Z5068 u78 78),Z1111,Z1111⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5764,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R Z6996 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,(R (R Z4382 u23 23) u87 87),Z354,Z354⟩,⟨Z1327,(R Z5195 u84 84),Z1327,Z1327⟩,⟨(R u45 Z2306 45),Z6072,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3263 u125 125),(R Z7328 u16 16),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u107 Z547 107),Z4746,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5343 u84 84),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2523 49),Z6332,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3559,(R Z7593 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R Z933 u84 84),Z4958,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1969 u40 40),(R (R Z5559 u23 23) u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u126 Z2775 126),(R (R Z6805 u64 64) u128 128),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4152 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u94 94),(R Z5094 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z2213 43),Z5825,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2988,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4406 u23 23) u87 87),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u27 Z1383 27),Z5221,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2329,Z6124,Z2329,Z2329⟩,⟨Z3378,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4785 u23 23) u84 84) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5411 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,(R (R Z7687 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,Z4983,Z1000,Z1000⟩,⟨(R Z2021 u40 40),(R (R Z5578 u23 23) u87 87),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2827,Z6912,Z2827,Z2827⟩⟩,⟨⟨Z268,(R (R Z4199 u23 23) u87 87),Z268,Z268⟩,⟨(R Z1224 u23 23),(R Z5120 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2236 107),Z5964,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3061,Z7200,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z440 65),Z4567,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,Z5246,Z1427,Z1427⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6204,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3451,(R Z7413 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z724,(R (R Z4821 u23 23) u87 87),Z724,Z724⟩,⟨Z1779,Z5437,Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z6484,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z5036,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2086 104),Z5624,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6942,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z309,(R (R Z4313 u23 23) u87 87),Z309,Z309⟩,⟨(R u93 Z1299 93),(R Z5166 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2252 43),Z6020,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3127 u29 29) u62 62),(R Z7295 u16 16),(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨Z500,Z4638,Z500,Z500⟩,⟨(R u30 Z1530 30),Z5303,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u49 Z2495 49),(R Z6284 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,(R (R Z7485 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z810,Z4898,Z810,Z810⟩,⟨Z1840,Z5493,Z1840,Z1840⟩,⟨Z2662,(R (R Z6626 u64 64) u128 128),Z2662,Z2662⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4933,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z5542 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2731 u125 125),(R Z6774 u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z182,Z4107,Z182,Z182⟩,⟨(R u30 Z1115 30),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2155,Z5773,Z2155,Z2155⟩,⟨Z2960,(R (R Z7021 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4387 u23 23) u87 87),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1353,(R Z5204 u84 84),Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z6086,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3323,(R Z7338 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z565,(R (R (R Z4754 u23 23) u78 78) u87 87),Z565,Z565⟩,⟨(R u30 Z1636 30),(R Z5349 u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2527 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3578,(R (R Z7626 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z4965,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u104 Z1980 104),(R (R Z5563 u23 23) u87 87),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u126 Z2780 126),(R Z6843 u92 92),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4166 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2223 43),Z5840,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2996,(R Z7174 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z393,(R (R Z4412 u23 23) u87 87),Z393,Z393⟩,⟨(R u27 Z1415 27),(R (R Z5227 u23 23) u87 87),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2334 45),Z6144,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3392,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u45 Z622 45),(R Z4794 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1731,(R (R Z5422 u23 23) u87 87),Z1731,Z1731⟩,⟨Z2575,Z6432,Z2575,Z2575⟩,⟨Z3642,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R Z3980 u78 78),Z88,Z88⟩,⟨Z1004,Z4990,Z1004,Z1004⟩,⟨Z2041,(R (R Z5585 u23 23) u87 87),Z2041,Z2041⟩,⟨(R Z2836 u87 87),(R Z6919 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z285,Z4220,Z285,Z285⟩,⟨Z1243,(R Z5126 u78 78),Z1243,Z1243⟩,⟨(R u107 Z2240 107),Z5976,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3075 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z460,Z4573,Z460,Z460⟩,⟨Z1431,Z5279,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6218,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,Z7429,Z3460,Z3460⟩⟩,⟨⟨(R Z749 u16 16),Z4828,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,Z5442,Z1784,Z1784⟩,⟨Z2626,Z6508,Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,⟨(R u30 Z1097 30),Z5046,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u104 Z2090 104),Z5639,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2870,(R (R Z6958 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z328,Z4336,Z328,Z328⟩,⟨(R u30 Z1312 30),(R Z5172 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2272 107),Z6032,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R Z7303 u16 16),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4680,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 (R Z1540 u29 29) 30),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u113 Z2507 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z7507,Z3506,Z3506⟩⟩,⟨⟨Z820,(R Z4906 u78 78),Z820,Z820⟩,⟨(R Z1858 u40 40),Z5498,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2676 u84 84),Z6676,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R Z4939 u84 84),Z905,Z905⟩,⟨Z1943,(R (R Z5546 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2757,(R Z6783 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R Z190 u84 84),(R Z4121 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R (R Z5080 u78 78) u84 84),Z1127,Z1127⟩,⟨Z2178,Z5780,Z2178,Z2178⟩,⟨(R u126 Z2973 126),(R (R Z7036 u64 64) u128 128),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z380,(R (R Z4396 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1358 u94 94),Z5209,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R (R Z7343 u16 16) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z588 u16 16),(R Z4764 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5378 u84 84),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6364 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3603,(R Z7644 u92 92),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R (R Z4971 u23 23) u87 87),Z992,Z992⟩,⟨Z1986,(R (R Z5568 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2793,(R (R Z6877 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z244,(R Z4180 u78 78),Z244,Z244⟩,⟨Z1216,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1216,Z1216⟩,⟨(R u107 Z2227 107),Z5856,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7178 u16 16) u92 92),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u104 Z397 104),Z4554,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u27 Z1419 27),(R (R Z5231 u23 23) u87 87),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2357 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3399,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨(R u45 Z633 45),Z4808,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1749,(R (R Z5426 u23 23) u87 87),Z1749,Z1749⟩,⟨(R u49 Z2587 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3653,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3990,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1008,Z5018,Z1008,Z1008⟩,⟨(R u104 Z2078 104),Z5611,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2840,(R Z6927 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z295 u78 78),Z4252,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5154 u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2244 43),(R Z5990 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3099 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z472,Z4588,Z472,Z472⟩,⟨(R u93 Z1504 93),Z5286,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6246 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3465,Z7442,Z3465,Z3465⟩⟩,⟨⟨Z758,Z4865,Z758,Z758⟩,⟨Z1807,Z5477,Z1807,Z1807⟩,⟨Z2640,(R Z6550 u92 92),Z2640,Z2640⟩,Z3715⟩⟩,⟨⟨⟨Z152,(R Z4052 u78 78),Z152,Z152⟩,⟨Z1102,Z5055,Z1102,Z1102⟩,⟨(R u104 Z2094 104),Z5649,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2879,Z6967,Z2879,Z2879⟩⟩,⟨⟨Z344,Z4350,Z344,Z344⟩,⟨(R u30 Z1318 30),(R Z5178 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2276 107),(R Z6040 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3232 u64 64),(R (R Z7310 u16 16) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨(R u27 Z1578 27),(R (R (R Z5331 u23 23) u84 84) u87 87),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2512 113),Z6302,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3522,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3522,Z3522⟩⟩,⟨⟨(R Z824 u78 78),(R Z4913 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u104 Z1869 104),Z5503,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R Z2680 u84 84),Z6692,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3845,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,(R Z4951 u84 84),Z927,Z927⟩,⟨(R Z1965 u40 40),(R (R Z5553 u23 23) u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u126 Z2769 126),Z6794,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z194,(R (R (R Z4133 u23 23) u78 78) u87 87),Z194,Z194⟩,⟨Z1134,(R (R Z5085 u78 78) u84 84),Z1134,Z1134⟩,⟨Z2203,Z5798,Z2203,Z2203⟩,⟨(R u126 Z2983 126),(R Z7065 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z385,(R (R Z4402 u23 23) u87 87),Z385,Z385⟩,⟨(R u27 Z1365 27),Z5216,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2321 109),Z6112,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z7357 u16 16) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z602,(R (R Z4770 u23 23) u87 87),Z602,Z602⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5394 u84 84),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2551 113),Z6384,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,(R (R Z7672 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,(R (R Z4975 u23 23) u87 87),Z996,Z996⟩,⟨Z2015,(R (R Z5573 u23 23) u87 87),Z2015,Z2015⟩,⟨Z2815,(R Z6901 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z262,Z4194,Z262,Z262⟩,⟨Z1220,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1220,Z1220⟩,⟨(R u107 Z2232 107),Z5954,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),(R Z7186 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u1 Z420 1),Z4562,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u27 Z1423 27),Z5239,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6184,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3434,Z7408,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4813 u23 23) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1768,Z5433,Z1768,Z1768⟩,⟨(R u113 Z2603 113),Z6466,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3671,(R (R Z7845 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3995 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z5026,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u104 Z2082 104),Z5616,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2853,Z6933,Z2853,Z2853⟩⟩,⟨⟨(R Z299 u78 78),(R Z4284 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,(R Z5161 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2248 43),Z6010,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7277 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z480,Z4620,Z480,Z480⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),Z5298,(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨(R Z2484 u128 128),(R Z6268 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3491,(R Z7451 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z775,Z4880,Z775,Z775⟩,⟨(R u107 Z1827 107),Z5483,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z6560 u92 92),Z2648,Z2648⟩,Z3733⟩⟩,⟨⟨⟨Z160,(R (R Z4068 u23 23) u87 87),Z160,Z160⟩,⟨(R u30 Z1106 30),(R Z5064 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u104 Z2099 104),Z5758,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R u49 Z2898 49),Z6978,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z350 u87 87),Z4368,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1323,(R Z5187 u78 78),Z1323,Z1323⟩,⟨(R u45 Z2299 45),Z6056,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R Z7321 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4734,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1601 93),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2517 113),Z6318,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3548,(R Z7568 u92 92),Z3548,Z3548⟩⟩,⟨⟨Z828,(R Z4920 u78 78),Z828,Z828⟩,⟨(R u104 Z1880 104),(R (R Z5512 u23 23) u87 87),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u49 Z2693 49),Z6719,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28445 ok28445)
