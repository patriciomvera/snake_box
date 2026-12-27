import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s19681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265096187314162008080) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 950357388916310052) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 1062963868517138480) (lf 128106595131529) (lf 128106595131529)) (lf 7449976937)) (node (node (lf 110512261243017) (lf 774706005379743774) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349391) (lf 1153024867827154952) (lf 26941189349391) (lf 26941189349391)) (lf 123709085573325) (lf 3211529)) (node (node (lf 44533509398541) (lf 819749698234925100) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957911) (lf 1153012773601722382) (lf 101717107957911) (lf 101717107957911)) (lf 1826971) (lf 3342691)) (node (node (lf 999886538786652302) (lf 14228095060) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015642808479) (lf 1153022670682914852) (lf 105015642808479) (lf 105015642808479)) (lf 7449927719) (lf 1144037461594194016))) (node (node (node (lf 872488965) (lf 6715371531134182948888) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468516) (lf 129756532932656) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 1153049059901898802) (lf 1679437) (lf 1679437)) (lf 16846315699)) (node (node (lf 42334217707533) (lf 116558836432926) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746027) (lf 765702099425329164) (lf 131404458746027) (lf 131404458746027)) (lf 1728707) (lf 3277089)) (node (node (lf 10268876933) (lf 105564793733166) (lf 10268876933) (lf 10268876933)) (node (lf 3825655849) (lf 8707601874500905631764) (lf 3825655849) (lf 3825655849)) (lf 1810645) (lf 3219847)) (node (node (lf 1297089471254298640) (lf 918839885421969472) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 11806208975238779568176) (lf 1153019372282200102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 128108474212521) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 819738703118647320) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 846751500762972168) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 1153052358839484472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13872496543862660726840)) (node (node (lf 87420906365063) (lf 918821193455861790) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477609) (lf 101158828245004) (lf 4362477609) (lf 4362477609)) (lf 1827033) (lf 3211569)) (node (node (lf 31337759301641) (lf 95665834098734) (lf 31337759301641) (lf 31337759301641)) (node (lf 94300641436780481776779288) (lf 1153022669609173012) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 876647) (lf 89619862323216)) (node (node (lf 1026915284114751620) (lf 954873080219074632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 8707664936990316838954) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846250155) (lf 774698309066784784))) (node (node (node (lf 79791760605869320014209030) (lf 918817895189413912) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538124849165) (lf 1153014972222357512) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523156041) (lf 1153049061109858372) (lf 44535523156041) (lf 44535523156041)) (lf 140204578824383)) (node (node (lf 7600842271574581174410) (lf 94569274638376) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 417829) (lf 1062952873400696844) (lf 417829) (lf 417829)) (lf 5973286937) (lf 3391821)) (node (node (lf 1302683) (lf 123158187999296) (lf 1302683) (lf 1302683)) (node (lf 35738356211759) (lf 1153014974101405732) (lf 35738356211759) (lf 35738356211759)) (lf 1876069) (lf 12215148598)) (node (node (lf 1384489) (lf 1008922872817385556) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 855785088431358000) (lf 15503843527) (lf 15503843527)) (lf 1957999) (lf 7379562399781945344016)))) (node (node (node (node (lf 1138821) (lf 1008885489690476560) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 1062972118612672548) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 1071984262045827120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449944113)) (node (node (lf 7379454317793767399558) (lf 95668115193886) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060967) (lf 8707908112678497615880) (lf 61026184060967) (lf 61026184060967)) (lf 123709085573265) (lf 3178765)) (node (node (lf 9731948680) (lf 113261241024556) (lf 9731948680) (lf 9731948680)) (node (lf 101717107859607) (lf 846754799298150414) (lf 101717107859607) (lf 101717107859607)) (lf 2056395) (lf 3342703)) (node (node (lf 8191210140077751713934) (lf 139653010145376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144030826654) (lf 8560172045895129923620) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638257831) (lf 6346364587667236257808))) (node (node (node (lf 2483134469) (lf 756688308603781144) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 140752455090226) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947140) (lf 8707709980683172020280) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 991317)) (node (node (lf 9887797121270329483274) (lf 139648580960286) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 131403384938639) (lf 846766893925957644) (lf 131403384938639) (lf 131403384938639)) (lf 5704818709) (lf 3326245)) (node (node (lf 1237015) (lf 11677958190) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 6789167512429386874900) (lf 35737953558553) (lf 35737953558553)) (lf 1040479) (lf 3473789)) (node (node (lf 1351843) (lf 8265096213702441074752) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 1153024869840420902) (lf 141300197728441) (lf 141300197728441)) (lf 1049465172316979368) (lf 7600770206279531741200))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 140746615259144) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300615) (lf 1153029269363392572) (lf 114912858300615) (lf 114912858300615)) (lf 139654823035114)) (node (node (lf 113810124972175) (lf 8265069173412979130398) (lf 113810124972175) (lf 113810124972175)) (node (lf 133602945163411) (lf 127550328537100) (lf 133602945163411) (lf 133602945163411)) (lf 1728711) (lf 3350935)) (node (node (lf 84122774184073) (lf 123157516910646) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288604825) (lf 1153049057888632852) (lf 106115288604825) (lf 106115288604825)) (lf 1990885) (lf 954870333990141982)) (node (node (lf 100617059377319) (lf 8265069198701746569292) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 8707709972986590625834) (lf 117111478853765) (lf 117111478853765)) (lf 8389500973) (lf 783705508053106704))) (node (node (node (lf 110510650499207) (lf 83571206193176) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460059301) (lf 855758700152225800) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 8781695128555888640080) (lf 6510223439) (lf 6510223439)) (lf 9445881518900173848766)) (node (node (lf 9346855575561) (lf 116559507521576) (lf 9346855575561) (lf 9346855575561)) (node (lf 466981) (lf 140750239547404) (lf 466981) (lf 466981)) (lf 14564368537) (lf 3440975)) (node (node (lf 10671579275) (lf 116561655005256) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956079) (lf 855774093315014692) (lf 69823350956079) (lf 69823350956079)) (lf 893029) (lf 15033720928)) (node (node (lf 57727112241189) (lf 1144030862041382996) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 1071957873766367280) (lf 57729796874309) (lf 57729796874309)) (lf 69826438094895) (lf 864770301345923088)))) (node (node (node (node (lf 1138823) (lf 6198817661073102192664) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 140752455024682) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 140753461166128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315529777)) (node (node (lf 2885787659) (lf 100066161770526) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 78068546912268) (lf 61026049810471) (lf 61026049810471)) (lf 123709085524113) (lf 3293453)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 140747018207246) (lf 105015642742935) (lf 105015642742935)) (lf 8389402717) (lf 3506545)) (node (node (lf 4362330129) (lf 7527172407557188288576) (lf 4362330129) (lf 4362330129)) (node (lf 1144019320927797406) (lf 1153049058962374692) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16577781927) (lf 7379382255796850196496))) (node (node (node (lf 11074084997) (lf 774702706844860440) (lf 11074084997) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 140752455139384) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323589) (lf 1153029269094957112) (lf 130306155323589) (lf 130306155323589)) (lf 8523800631)) (node (node (lf 43432789811215) (lf 864777997927317534) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071952929991475342) (lf 140748628738060) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 990910679573217428) (lf 3309863)) (node (node (lf 10268893319) (lf 8265069182209072152622) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 828743699055116308) (lf 4362543129) (lf 4362543129)) (lf 1826975) (lf 3441023)) (node (node (lf 1351717) (lf 1008911877969543232) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1153051258119880742) (lf 565315) (lf 565315)) (lf 7449960491) (lf 711647914283483152))) (node (node (node (lf 13355835527) (lf 7600923333064909127704) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 738665108900970504) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 1153049060572987452) (lf 114912858267791) (lf 114912858267791)) (lf 14093884496544365527102)) (node (node (lf 113811198697611) (lf 954849990474891294) (lf 113811198697611) (lf 113811198697611)) (node (lf 133052920774802) (lf 828760191729549324) (lf 133052920774802) (lf 133052920774802)) (lf 1826967) (lf 3547567)) (node (node (lf 119307280490633) (lf 864791192335286326) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495894168) (lf 6789149506826970382372) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990887) (lf 954870334661230632)) (node (node (lf 127005875314855) (lf 9371954907919625748556) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 1153035865225297962) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307900154029) (lf 819734305340571664))) (node (node (node (lf 92918464454789) (lf 7379454321087469649950) (lf 92918464454789) (lf 92918464454789)) (node (lf 103365704237220) (lf 140746615554056) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535388905489) (lf 1153051262549065832) (lf 44535388905489) (lf 44535388905489)) (lf 17249059008)) (node (node (lf 26939175854089) (lf 8265006128515753967656) (lf 26939175854089) (lf 26939175854089)) (node (lf 499733) (lf 140753058463756) (lf 499733) (lf 499733)) (lf 1008925627771322520) (lf 3375445)) (node (node (lf 14765211796) (lf 123158993305676) (lf 14765211796) (lf 14765211796)) (node (lf 69823216672799) (lf 140748494602276) (lf 69823216672799) (lf 69823216672799)) (lf 6778560549) (lf 1335420)) (node (node (lf 31338833174537) (lf 14160363532) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 1062952873400696880) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 131407143362735) (lf 8265042144118633463824)))) (node (node (node (node (lf 1204363) (lf 7600770210677578252312) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 116011093688368) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 1153024870645727282) (lf 15772262603) (lf 15772262603)) (lf 1657385142991847472)) (node (node (lf 13624270987) (lf 819742001921966110) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904807) (lf 801722100888010764) (lf 105015105904807) (lf 105015105904807)) (lf 1008921229322158224) (lf 3408153)) (node (node (lf 1220629) (lf 1144008871808794668) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1153051256509267982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 3473785)) (node (node (lf 6509764625) (lf 900825486912454720) (lf 6509764625) (lf 6509764625)) (node (lf 4362592305) (lf 828753594659766310) (lf 4362592305) (lf 4362592305)) (lf 8121032777) (lf 684626316250775568))) (node (node (node (lf 13221798021) (lf 783709906368053272) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1062965524495695952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472298815690) (lf 8707908139066776682552) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 17114783927)) (node (node (lf 81605370723237347941498886) (lf 8265042151815214858270) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362477615) (lf 846770192460890124) (lf 4362477615) (lf 4362477615)) (lf 581655) (lf 3244331)) (node (node (lf 10671546503) (lf 954858786836348974) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 6789203541226405904404) (lf 8120639513) (lf 8120639513)) (lf 1153045214564942040) (lf 783715955024183312)) (node (node (lf 774711505958748292) (lf 8265060189303468556360) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 1044928579018031146) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 756683910557270032))) (node (node (node (lf 1122313) (lf 7600959361861928157208) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 747672308155727880) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297806) (lf 8560172060188781084734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141304358985919)) (node (node (lf 113811198828687) (lf 1008893186271871006) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094058533) (lf 1044936275599491084) (lf 4094058533) (lf 4094058533)) (lf 9076798002143725928598) (lf 3408201)) (node (node (lf 972861642219094152) (lf 100063880609846) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107757) (lf 6567806592340562624548) (lf 8389107757) (lf 8389107757)) (lf 1925315) (lf 94568939749420)) (node (node (lf 8486322024707362447522) (lf 9371954909019137376334) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5302198343) (lf 936846584397054000) (lf 5302198343) (lf 5302198343)) (lf 1067481769849749676) (lf 116557896908816))) (node (node (node (lf 110512261111941) (lf 756691607138664478) (lf 110512261111941) (lf 110512261111941)) (node (lf 129754989961380) (lf 8707691939896383438856) (lf 129754989961380) (lf 129754989961380)) (lf 6510223433) (lf 3350935)) (node (node (lf 26939175837705) (lf 900812292772921384) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 666610813397794830) (lf 31339772796967) (lf 31339772796967)) (lf 1827037) (lf 3490135)) (node (node (lf 14765490324) (lf 13825409102) (lf 14765490324) (lf 14765490324)) (node (lf 140200686117047) (lf 1153019372147982372) (lf 140200686117047) (lf 140200686117047)) (lf 15906676933) (lf 1008913531800387648)) (node (node (lf 26940786647049) (lf 17181696012) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 140750239547440) (lf 114912455614601) (lf 114912455614601)) (lf 1076488969238724782) (lf 918813496874467344))))) (node (node (node (node (node (lf 90117) (lf 954842293893496848) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 950360687451242532) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668971721) (lf 1071971067906097200) (lf 128107668971721) (lf 128107668971721)) (lf 7449976913)) (node (node (lf 7379382255801213173892) (lf 774706005648179230) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060971) (lf 8707718961494147710984) (lf 61026184060971) (lf 61026184060971)) (lf 114912858316945) (lf 3227913)) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669491) (lf 765690005200125966) (lf 135802102669491) (lf 135802102669491)) (lf 1728715) (lf 3309933)) (node (node (lf 999903581552459926) (lf 139652204838996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551833775) (lf 8707709969688055742500) (lf 140200551833775) (lf 140200551833775)) (lf 16040927463) (lf 13087244408))) (node (node (node (lf 2483101701) (lf 7084306412609045069848) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 17181597744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1153051258925187122) (lf 44535388872717) (lf 44535388872717)) (lf 1126035163082014898)) (node (node (lf 9887652990688889487364) (lf 123155906297886) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 90163174998028) (lf 131403384971407) (lf 131403384971407)) (lf 1990867) (lf 3178789)) (node (node (lf 14295441557) (lf 116559910174766) (lf 14295441557) (lf 14295441557)) (node (lf 3825655833) (lf 1153011674492731412) (lf 3825655833) (lf 3825655833)) (lf 1810637) (lf 3375485)) (node (node (lf 303139) (lf 8265069192104676802624) (lf 303139) (lf 303139)) (node (lf 106115691421881) (lf 7010591501604692099110) (lf 106115691421881) (lf 106115691421881)) (lf 128108541542600) (lf 7084261372214724771856))) (node (node (node (lf 2617368583) (lf 819738703387082776) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350187) (lf 855758700151930888) (lf 33538393350187) (lf 33538393350187)) (node (lf 100948774286038799349235726) (lf 8560145037491505184828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523849851)) (node (node (lf 96216999387271) (lf 918821193724297246) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288670225) (lf 103358119936012) (lf 3288670225) (lf 3288670225)) (lf 1777863) (lf 3309873)) (node (node (lf 1677893641) (lf 1144009971320455214) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719529) (lf 1153024868632461332) (lf 106115288719529) (lf 106115288719529)) (lf 106994141370981130044981282) (lf 10939990040)) (node (node (lf 30239724216359) (lf 954873080487510088) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 1153019372550635562) (lf 117111747322053) (lf 117111747322053)) (lf 15772246187) (lf 9371720687753653223440))) (node (node (node (lf 79791760605869320014209028) (lf 927825094444171288) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59927477723173) (lf 801715503818473480) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412365) (lf 1153051260133146692) (lf 53331750412365) (lf 53331750412365)) (lf 9445881521099734106334)) (node (node (lf 7600842271574581174406) (lf 7084369471799921393704) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 417813) (lf 140750105313292) (lf 417813) (lf 417813)) (lf 8120901657) (lf 3457357)) (node (node (lf 1269907) (lf 12885884992) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 801730896981262372) (lf 35738356211743) (lf 35738356211743)) (lf 7315726437) (lf 12886237248)) (node (node (lf 26940786663461) (lf 9371954912317672259668) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 936849882931986480) (lf 13893165191) (lf 13893165191)) (lf 8523735119) (lf 7527136352371890192400)))) (node (node (node (node (lf 1204357) (lf 9371954874934276915216) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 140751649669156) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 140753058463792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449747505)) (node (node (lf 7379454317793767399556) (lf 7822203200455068467230) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994319) (lf 8781695088973470040072) (lf 34637904994319) (lf 34637904994319)) (lf 123709085556937) (lf 3195149)) (node (node (lf 114358941237384) (lf 123156845821996) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802102669479) (lf 855761998687109134) (lf 135802102669479) (lf 135802102669479)) (lf 1663131) (lf 3375473)) (node (node (lf 2080579601) (lf 1015928) (lf 2080579601) (lf 2080579601)) (node (lf 1144019871287656622) (lf 8781532974780047196196) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16577847527) (lf 6715299469142098378768))) (node (node (node (lf 4630618117) (lf 6715389545532692463640) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 950363987328352312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947084) (lf 1153024871048380472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1024085)) (node (node (lf 9887797121270128132100) (lf 7600923336363444011038) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458745999) (lf 882795691481792524) (lf 131404458745999) (lf 131404458745999)) (lf 102762089264516544363790356) (lf 3162407)) (node (node (lf 3691192343) (lf 139649654702126) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 8707628896098669903892) (lf 66524816023607) (lf 66524816023607)) (lf 1843423) (lf 3359103)) (node (node (lf 1368227) (lf 954868682172563520) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 1153025969352065062) (lf 106115624304824) (lf 106115624304824)) (lf 128108541313192) (lf 7822131135164449013776))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 639585917098639368) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967755) (lf 8707800054874742849596) (lf 131405666967755) (lf 131405666967755)) (lf 14020088513050138345532)) (node (node (lf 113811198713999) (lf 927828392710619166) (lf 113811198713999) (lf 113811198713999)) (node (lf 100067571941522) (lf 129749620228108) (lf 100067571941522) (lf 100067571941522)) (lf 2023635) (lf 3375425)) (node (node (lf 101715094462613) (lf 139650191573046) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 1153051256911921172) (lf 864792845495894168) (lf 864792845495894168)) (lf 1876163) (lf 89620801847326)) (node (node (lf 96218610196615) (lf 954875279242330188) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 1153024870108856362) (lf 125908377247941) (lf 125908377247941)) (lf 7315497005) (lf 783705508321542160))) (node (node (node (lf 92919001325703) (lf 1143997876692516888) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 1044909887320358920) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465169) (lf 8781713142954398154832) (lf 5436465169) (lf 5436465169)) (lf 9408965512754617893054)) (node (node (lf 1140973581) (lf 123156577386536) (lf 1140973581) (lf 1140973581)) (node (lf 466965) (lf 140750642249740) (lf 466965) (lf 466965)) (lf 15101272265) (lf 3457359)) (node (node (lf 12684845205) (lf 123158724870216) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956063) (lf 882795691481890852) (lf 69823350956063) (lf 69823350956063)) (lf 7315693637) (lf 15033983072)) (node (node (lf 31339370061863) (lf 116007603929096) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 140749836845104) (lf 44535120437257) (lf 44535120437257)) (lf 110621361574202983892762670) (lf 864770301614358544)))) (node (node (node (node (lf 1204359) (lf 6346391613663047041048) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 116010422517808) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 6936804531906789441586) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7047094321)) (node (node (lf 2885804043) (lf 7084369466302363254814) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 140747017928716) (lf 61027123585067) (lf 61027123585067)) (lf 1008921229322191048) (lf 3326221)) (node (node (lf 12013707411) (lf 927836089292013612) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1153019370671587342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820749) (lf 3252619)) (node (node (lf 6509813777) (lf 7600959383852160712768) (lf 6509813777) (lf 6509813777)) (node (lf 1581121) (lf 1153051257985663012) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 7526956208386795044880))) (node (node (node (lf 13221568645) (lf 774702707113295896) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664843) (lf 140751649865788) (lf 96218878664843) (lf 96218878664843)) (node (lf 130306960662733) (lf 8560226100085774745656) (lf 130306960662733) (lf 130306960662733)) (lf 17114783987)) (node (node (lf 43433863667727) (lf 864777998195752990) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664260750) (lf 93461709930508) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 972894631594852500) (lf 3326247)) (node (node (lf 12282175639) (lf 927837189072076846) (lf 12282175639) (lf 12282175639)) (node (lf 8120705081) (lf 1044916484390125588) (lf 8120705081) (lf 8120705081)) (lf 1843297) (lf 3473791)) (node (node (lf 3020234789) (lf 9371954901322555981888) (lf 3020234789) (lf 3020234789)) (node (lf 1614019) (lf 801734195516145706) (lf 1614019) (lf 1614019)) (lf 16040960235) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 8265006119719660945432) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 7231862342004387381256) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 8781713131959281877052) (lf 131405666967695) (lf 131405666967695)) (lf 14093884494345342271550)) (node (node (lf 96217938911367) (lf 954849990743326750) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825623077) (lf 1062947375842476044) (lf 3825623077) (lf 3825623077)) (lf 2023623) (lf 3195205)) (node (node (lf 119309428007061) (lf 900819989085880374) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 8560036937906308562980) (lf 105565532782744) (lf 105565532782744)) (lf 1892547) (lf 107213658980392)) (node (node (lf 100617059360903) (lf 112158508515404) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1153049059365027882) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307497500845) (lf 105562780467216))) (node (node (node (lf 110510650499205) (lf 7527028273677414498334) (lf 110510650499205) (lf 110510650499205)) (node (lf 129753983303844) (lf 1153019370268934152) (lf 129753983303844) (lf 129753983303844)) (node (lf 6510223437) (lf 1153052362060709992) (lf 6510223437) (lf 6510223437)) (lf 141304291655872)) (node (node (lf 3288473615) (lf 864783495485456424) (lf 3288473615) (lf 3288473615)) (node (lf 303125) (lf 1071986461069115404) (lf 303125) (lf 303125)) (lf 680011) (lf 3391829)) (node (node (lf 120958896783508) (lf 13691191372) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216607263) (lf 6789203550022498926628) (lf 69823216607263) (lf 69823216607263)) (lf 15906709733) (lf 1597564)) (node (node (lf 57728185999399) (lf 116010422517772) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 1071960072789655600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140203773255855) (lf 900799098364952592)))) (node (node (node (node (lf 1597579) (lf 8264852997332330070040) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 116011630624816) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 8560145031993947045938) (lf 13758980235) (lf 13758980235)) (lf 1657384043480219696)) (node (node (lf 11476885643) (lf 105563719991326) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 828743699054886924) (lf 96218744414351) (lf 96218744414351)) (lf 1008921229187940496) (lf 3473689)) (node (node (lf 5704458261) (lf 100067235512366) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 738671705970737172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 3506553)) (node (node (lf 6510092313) (lf 7600977398250670227520) (lf 6510092313) (lf 6510092313)) (node (lf 4362575929) (lf 1044926379994775590) (lf 4362575929) (lf 4362575929)) (lf 8121032745) (lf 684626316519211024))) (node (node (node (lf 882795696851320965) (lf 7084369463003828371480) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1053936882281627786) (lf 639585914816921608) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472097464516) (lf 1153049060304551992) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577781943)) (node (node (lf 87420906365067) (lf 900806794946347038) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288703017) (lf 1062942977795899404) (lf 3288703017) (lf 3288703017)) (lf 974871) (lf 3309867)) (node (node (lf 12282224791) (lf 1008901982096457774) (lf 12282224791) (lf 12282224791)) (node (lf 35737953443865) (lf 8707664924895688933396) (lf 35737953443865) (lf 35737953443865)) (lf 1153045214564942032) (lf 10939924496)) (node (node (lf 1026915284316102818) (lf 918844283200045128) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 1062942977795948586) (lf 46734412161093) (lf 46734412161093)) (lf 16846282987) (lf 7527046280379342618640))) (node (node (node (lf 40133852274697) (lf 8265042148516679974936) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538393350157) (lf 6789149491433807593480) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 8707908142365311565886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141304358953199)) (node (node (lf 6420178585566483398790) (lf 9371954882630858309662) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094058517) (lf 1062950674377408524) (lf 4094058517) (lf 4094058517)) (lf 5973385289) (lf 3424585)) (node (node (lf 972878684850667668) (lf 112163071557696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 6789167521225479897124) (lf 12953559213) (lf 12953559213)) (lf 1925283) (lf 819750800632234030)) (node (node (lf 8486285992611741450374) (lf 113258020143182) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893181639) (lf 1062947375842476080) (lf 13893181639) (lf 13893181639)) (lf 130307833036972) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 7527046288075924013086) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 1153022668803866632) (lf 1433647) (lf 1433647)) (lf 5436416017) (lf 3482023)) (node (node (lf 44531361882121) (lf 954855488033030184) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680295) (lf 738668407435853838) (lf 34638307680295) (lf 34638307680295)) (lf 1810635) (lf 3318163)) (node (node (lf 1302559) (lf 13825441870) (lf 1302559) (lf 1302559)) (node (lf 106115691307167) (lf 6936804524210208047140) (lf 106115691307167) (lf 106115691307167)) (lf 15906676901) (lf 109962102505544)) (node (node (lf 57727649128485) (lf 116008006582286) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 1044942872669356080) (lf 128107132035269) (lf 128107132035269)) (lf 1144045712696787118) (lf 8265069165716397735952))))) (node (node (node (node (node (lf 90119) (lf 954842294161932304) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 950363985986175012) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013001) (lf 140751447654448) (lf 119311039013001) (lf 119311039013001)) (lf 7449976881)) (node (node (lf 7379454313395251101828) (lf 9371720695450234617886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637904994343) (lf 1153025967338799112) (lf 34637904994343) (lf 34637904994343)) (lf 123709085573321) (lf 3260681)) (node (node (lf 44533509398537) (lf 109962706092076) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091751) (lf 801718802353356814) (lf 105015777091751) (lf 105015777091751)) (lf 2056403) (lf 3342701)) (node (node (lf 999903581552459918) (lf 15033368672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551833759) (lf 1153024869706203172) (lf 140200551833759) (lf 140200551833759)) (lf 16577798375) (lf 5829855753602429288464))) (node (node (node (lf 4630585349) (lf 8264898033328603856920) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 17181696048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162573) (lf 1153052358436831282) (lf 59928820162573) (lf 59928820162573)) (lf 8389599317)) (node (node (lf 9887797105876965343236) (lf 10604183582) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 801730896981164044) (lf 105015105872015) (lf 105015105872015)) (lf 1728659) (lf 3227941)) (node (node (lf 14295408773) (lf 123156980039726) (lf 14295408773) (lf 14295408773)) (node (lf 8120639543) (lf 1153012774004375572) (lf 8120639543) (lf 8120639543)) (lf 794719) (lf 3391869)) (node (node (lf 319523) (lf 927847084408291392) (lf 319523) (lf 319523)) (node (lf 141300197744829) (lf 8560118003799113007142) (lf 141300197744829) (lf 141300197744829)) (lf 128108541542568) (lf 7379409277394614468624))) (node (node (node (lf 9597689991) (lf 9371765728147973521432) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131661) (lf 882780298318807048) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 1153025970828460092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114816755)) (node (node (lf 113809185431687) (lf 9371864810638310735902) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477585) (lf 104457765781516) (lf 4362477585) (lf 4362477585)) (lf 2023641) (lf 3227961)) (node (node (lf 3825410057) (lf 105565330604086) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 1153025968144105492) (lf 106115288719513) (lf 106115288719513)) (lf 1892581) (lf 878296495940796446)) (node (node (lf 88858040197222780681601030) (lf 9371954905720602493000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 8707691958588081111082) (lf 112713432342661) (lf 112713432342661)) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 84122371432583) (lf 1008889887468552216) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 828737101985349640) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465229) (lf 1153052359644790852) (lf 5436465229) (lf 5436465229)) (lf 9445881521099733975230)) (node (node (lf 7600842271574514024582) (lf 819747499211669544) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 499769) (lf 1044939574134423564) (lf 499769) (lf 499769)) (lf 15101272277) (lf 3359055)) (node (node (lf 1269899) (lf 12885917760) (lf 1269899) (lf 1269899)) (node (lf 69823350956087) (lf 828752495148138532) (lf 69823350956087) (lf 69823350956087)) (lf 7047258181) (lf 13423108168)) (node (node (lf 31338833174565) (lf 116556555026516) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 1044936275599491120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735087) (lf 7600923328666862616592)))) (node (node (node (node (lf 1335429) (lf 79173159682064) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 140752454975524) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 1071986461069115440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315726417)) (node (node (lf 1138699) (lf 783713204634501150) (lf 1138699) (lf 1138699)) (node (lf 34637770743847) (lf 1153049057083326472) (lf 34637770743847) (lf 34637770743847)) (lf 114912724066449) (lf 3244301)) (node (node (lf 13959831694) (lf 11543707692) (lf 13959831694) (lf 13959831694)) (node (lf 105015642841255) (lf 1062927584633159694) (lf 105015642841255) (lf 105015642841255)) (lf 2056347) (lf 3457393)) (node (node (lf 4362330137) (lf 17046683768) (lf 4362330137) (lf 4362330137)) (node (lf 1144019871287656606) (lf 1153029267752779812) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16040911047) (lf 83572547584016))) (node (node (node (lf 4630814725) (lf 7527046284777389129752) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783114616866) (lf 1062965522885083192) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 130306155323595) (lf 1153025970560024632) (lf 130306155323595) (lf 130306155323595)) (lf 8523817079)) (node (node (lf 9887797121270329483268) (lf 7822284265248361283614) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 855780147877691534) (lf 1062939679260966924) (lf 855780147877691534) (lf 855780147877691534)) (lf 990910679573217476) (lf 3211559)) (node (node (lf 10268893331) (lf 8265006131814288850990) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 1153014973027663892) (lf 66524279136281) (lf 66524279136281)) (lf 1827023) (lf 3383707)) (node (node (lf 1400995) (lf 954868682440998976) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 1153029267886997542) (lf 140750441922744) (lf 140750441922744)) (lf 128108407095464) (lf 8264852992934283558928))) (node (node (node (lf 10134610055) (lf 10201530392) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 1153002877594271752) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300559) (lf 1153035866433257532) (lf 114912858300559) (lf 114912858300559)) (lf 2089087)) (node (node (lf 96217938911371) (lf 927828392979054622) (lf 96217938911371) (lf 96217938911371)) (node (lf 133053122240674) (lf 130849266073612) (lf 133053122240674) (lf 133053122240674)) (lf 1728663) (lf 3506497)) (node (node (lf 101715094462601) (lf 8265006136212335362102) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897448) (lf 1153052356423565332) (lf 105565532897448) (lf 105565532897448)) (lf 1876131) (lf 107212987891742)) (node (node (lf 127005338443943) (lf 954875279510765644) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 1153025969620500522) (lf 117111747289221) (lf 117111747289221)) (lf 68726792233005) (lf 100065222246416))) (node (node (node (lf 110511187370119) (lf 92369580261406) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884139) (lf 1062924286098276360) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750395977) (lf 1153051260938453072) (lf 53331750395977) (lf 53331750395977)) (lf 141304358772929)) (node (node (lf 26939175854093) (lf 11275272232) (lf 26939175854093) (lf 26939175854093)) (node (lf 4093943829) (lf 140751447654412) (lf 4093943829) (lf 4093943829)) (lf 15101272217) (lf 3490127)) (node (node (lf 14832607381) (lf 13422788680) (lf 14832607381) (lf 14832607381)) (node (lf 34638307647519) (lf 1044925280483147812) (lf 34638307647519) (lf 34638307647519)) (lf 7315693605) (lf 1335416)) (node (node (lf 26940786663433) (lf 116009482878988) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 855787287454646320) (lf 57729259970569) (lf 57729259970569)) (lf 140203773485231) (lf 7527172381168909221904)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 116010825220144) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 8707691962986127622194) (lf 5302231115) (lf 5302231115)) (lf 1657385143260479568)) (node (node (lf 10403045515) (lf 8264961087021922041886) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585063) (lf 738671705165299724) (lf 61027123585063) (lf 61027123585063)) (lf 941365585509941392) (lf 3162383)) (node (node (lf 12013723795) (lf 954857687056285740) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1153022669206519822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369941) (lf 3424633)) (node (node (lf 6510092319) (lf 8265042170506912530496) (lf 6510092319) (lf 6510092319)) (node (lf 4362592317) (lf 1153052357497307172) (lf 4362592317) (lf 4362592317)) (lf 9076870068535266164902) (lf 7600743184681767469072))) (node (node (node (lf 11074183301) (lf 9371720692151699734552) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 140752455188542) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306960629957) (lf 8707800052675719594040) (lf 130306960629957) (lf 130306960629957)) (lf 16577880247)) (node (node (lf 81604190059559036492267526) (lf 7600959365160463040542) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664227982) (lf 801734195516096524) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 990909030104334484) (lf 3162411)) (node (node (lf 10671546515) (lf 8265096203806836424750) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 1062930883168043028) (lf 3825541145) (lf 3825541145)) (lf 12986944728738600517712) (lf 734173610343907344)) (node (node (lf 88255274378863047984037892) (lf 105561438748736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 828755793683021866) (lf 1630403) (lf 1630403)) (lf 16846266603) (lf 8264898028930557345808))) (node (node (node (lf 13356032135) (lf 864774699392434200) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 8560027915313891016712) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 1153051259596275772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141304358985975)) (node (node (lf 113810124955783) (lf 9371900839435329765406) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825623061) (lf 140749434142732) (lf 3825623061) (lf 3825623061)) (lf 1630359) (lf 3227973)) (node (node (lf 119309428007049) (lf 954863184614424630) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 1153012775078117412) (lf 1548349) (lf 1548349)) (lf 1892515) (lf 94568939716652)) (node (node (lf 127005875364007) (lf 954876378753957966) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 1153051258388316202) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307833233612) (lf 112159850332176))) (node (node (node (lf 92919001325701) (lf 8264898036627138740254) (lf 92919001325701) (lf 92919001325701)) (node (lf 129754989961386) (lf 7010591485112017682440) (lf 129754989961386) (lf 129754989961386)) (node (lf 53331750395921) (lf 1153052362329145452) (lf 53331750395921) (lf 53331750395921)) (lf 17248813248)) (node (node (lf 44533509398543) (lf 7527172394363048755240) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 140753326931980) (lf 1499191) (lf 1499191)) (lf 1007699) (lf 3473749)) (node (node (lf 14765490330) (lf 13691224140) (lf 14765490330) (lf 14765490330)) (node (lf 106115691372719) (lf 6936777502612443775012) (lf 106115691372719) (lf 106115691372719)) (lf 15638241477) (lf 17046986878)) (node (node (lf 57727112241161) (lf 116010825220108) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 140750105313328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1144045712696983758) (lf 7600977371862391160848)))) (node (node (node (node (lf 7158066364012550996100) (lf 711652312061558808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 122608700391472) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 1153025970157371442) (lf 13893197963) (lf 13893197963)) (lf 942131)) (node (node (lf 13624500363) (lf 112160789856286) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 1062930883167813644) (lf 131403384971431) (lf 131403384971431)) (lf 696403) (lf 3490073)) (node (node (lf 10268876947) (lf 7084369475098456277038) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 6567779561946705330196) (lf 1515577) (lf 1515577)) (lf 1843421) (lf 3539321)) (node (node (lf 6510092305) (lf 8265060184905422045248) (lf 6510092305) (lf 6510092305)) (node (lf 4362575921) (lf 1062940778772693030) (lf 4362575921) (lf 4362575921)) (lf 7047028777) (lf 6198817656675055681552))) (node (node (node (lf 1105927) (lf 7379517368183718068248) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 74770012012552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 8781713129760258621496) (lf 1695823) (lf 1695823)) (lf 1144050111280365750)) (node (node (lf 96216999387275) (lf 900806795214782494) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362477613) (lf 140748897206284) (lf 4362477613) (lf 4362477613)) (lf 103367511432038938879508502) (lf 3326251)) (node (node (lf 12282159239) (lf 1008901982364893230) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 1153019371074240532) (lf 66524816023593) (lf 66524816023593)) (lf 843877) (lf 1008895936393117712)) (node (node (lf 8412490009117514285188) (lf 918844283468480584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 140748897255466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943819) (lf 7600833256674315042832))) (node (node (node (lf 79790579942186610048679940) (lf 900803496679899160) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477755949) (lf 8560036922513145774088) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092016033906830) (lf 1153051259730493502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141304358953151)) (node (node (lf 7600770206283894702214) (lf 86869741076510) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 499763) (lf 140749836845068) (lf 499763) (lf 499763)) (lf 6510288969) (lf 3457353)) (node (node (lf 972878684850667656) (lf 113262583201856) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12886450348) (lf 6936741473815424745508) (lf 12886450348) (lf 12886450348)) (lf 1990851) (lf 878301994572759086)) (node (node (lf 8486322021408760414342) (lf 1144027563506466894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 140749434142768) (lf 15503794375) (lf 15503794375)) (lf 1067481769849749676) (lf 9664659472))) (node (node (node (lf 110511187435657) (lf 7600833264370896437278) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189349415) (lf 7010609499510527197192) (lf 26941189349415) (lf 26941189349415)) (lf 6510223377) (lf 3514795)) (node (node (lf 3288473613) (lf 100067101294636) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 1153011674090078222) (lf 105015777091763) (lf 105015777091763)) (lf 2056413) (lf 3490145)) (node (node (lf 4228112399) (lf 123159530176596) (lf 4228112399) (lf 4228112399)) (node (lf 140200686117039) (lf 8560118002699601379364) (lf 140200686117039) (lf 140200686117039)) (lf 15369543845) (lf 116561319755860)) (node (node (lf 31338833158153) (lf 116009482977316) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 140750642249776) (lf 114912455598217) (lf 114912455598217)) (lf 1144045712428351662) (lf 927820696129224720))))) (node (node (node (node (node (lf 1106053) (lf 1008885489422041104) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 1062965521542905892) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 1062977062656868400) (lf 128107132035209) (lf 128107132035209)) (lf 7449944145)) (node (node (lf 7379454317793297612932) (lf 6715398556030482104350) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 1153029265873731592) (lf 26941189316623) (lf 26941189316623)) (lf 114912858284177) (lf 3293449)) (node (node (lf 114908697059465) (lf 112161729380396) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505339063) (lf 828740400520232974) (lf 135802505339063) (lf 135802505339063)) (lf 1728667) (lf 3285391)) (node (node (lf 999903581552427150) (lf 15033401440) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551768223) (lf 1153025969217847332) (lf 140200551768223) (lf 140200551768223)) (lf 15638257863) (lf 6198790635077291409424))) (node (node (node (lf 1409392645) (lf 756688308335345688) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 140751649783858) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 7010609525898806263864) (lf 59928551661581) (lf 59928551661581)) (lf 1024121)) (node (node (lf 81000834017446539126980612) (lf 10604216350) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 828752495148040204) (lf 131404458746023) (lf 131404458746023)) (lf 1744981) (lf 3309861)) (node (node (lf 954846693886673028) (lf 11677925422) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558569) (lf 6567806583544469602324) (lf 35737953558569) (lf 35737953558569)) (lf 778319) (lf 3416479)) (node (node (lf 352291) (lf 927847084676726848) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 1153022670817132582) (lf 141300197744825) (lf 141300197744825)) (lf 1049465172316979368) (lf 7526983229984559317008))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416811) (lf 1062924286097981448) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 8707746011679214305340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114816747)) (node (node (lf 96217938927759) (lf 7822347315643144585246) (lf 96217938927759) (lf 96217938927759)) (node (lf 91880723694654925561987088) (lf 107756703318028) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1777815) (lf 3277113)) (node (node (lf 84628054252196339615170568) (lf 116560447045686) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107875993) (lf 1153035863748902932) (lf 101717107875993) (lf 101717107875993)) (lf 1925349) (lf 10940039198)) (node (node (lf 88859811084653856798556166) (lf 109959485259848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 1153022671085568042) (lf 125908377215173) (lf 125908377215173)) (lf 8389501005) (lf 8264925050528321617936))) (node (node (node (lf 92918464454791) (lf 9371954879332323426328) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 846751500763267080) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465225) (lf 8707908152260916215888) (lf 5436465225) (lf 5436465225)) (lf 9445881521099197104318)) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (node (lf 3825508373) (lf 1062953972912341004) (lf 3825508373) (lf 3825508373)) (lf 14564368585) (lf 3408207)) (node (node (lf 10671579283) (lf 139650862661696) (lf 10671579283) (lf 10671579283)) (node (lf 35738356146207) (lf 846766893926055972) (lf 35738356146207) (lf 35738356146207)) (lf 7047258149) (lf 14228414548)) (node (node (lf 22542605918217) (lf 1144030862041350228) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1062950674377408560) (lf 1646665) (lf 1646665)) (lf 7449731119) (lf 8265006115321614434320)))) (node (node (node (node (lf 1597573) (lf 1143993478646005776) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 140752454991910) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 140753326932016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315726385)) (node (node (lf 1006739467) (lf 783713204902936606) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 1153051256106614792) (lf 25841409253391) (lf 25841409253391)) (lf 123709085556881) (lf 3260685)) (node (node (lf 13959831688) (lf 11543740460) (lf 13959831688) (lf 13959831688)) (node (lf 100617327796375) (lf 1071934784022118414) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956932425629850) (lf 3482023)) (node (node (lf 6509813785) (lf 17046683772) (lf 6509813785) (lf 6509813785)) (node (lf 1144019871287591070) (lf 1153035864822644772) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16040911015) (lf 7084234350616960499728))) (node (node (node (lf 10000343173) (lf 7600833261072361553944) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1062972119954849848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 8560172056890246201400) (lf 130305886871749) (lf 130305886871749)) (lf 8121147447)) (node (node (lf 1171471) (lf 8265006123018195828766) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 140748494503948) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8117540287063797563540) (lf 3227943)) (node (node (lf 10671562903) (lf 8265060175009817395246) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 801722100888240148) (lf 4362543145) (lf 4362543145)) (lf 2089183) (lf 3408255)) (node (node (lf 1466531) (lf 1008911877701107776) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 1153049059096592422) (lf 140750441906360) (lf 140750441906360)) (lf 7315742763) (lf 711647914015047696))) (node (node (node (lf 11208351879) (lf 10201563160) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 6125057697579801018376) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 8707908141265799938108) (lf 131405666967751) (lf 131405666967751)) (lf 14093884496544902529118)) (node (node (lf 113810124955787) (lf 8265096195010743402526) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089971177395601554) (lf 17180262412) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1827015) (lf 3522881)) (node (node (lf 101715094446217) (lf 864791192066850870) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 747687701318516772) (lf 105565532897432) (lf 105565532897432)) (lf 1925351) (lf 89620801880094)) (node (node (lf 100616656707719) (lf 1008918475039309900) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 1153029268155433002) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 110016824868412175078228012) (lf 819734305072136208))) (node (node (node (lf 84122371432581) (lf 7084306415907579953182) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 1071931485487235080) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 8781713156148537688168) (lf 5436448841) (lf 5436448841)) (lf 17249059040)) (node (node (lf 1140973577) (lf 11275305000) (lf 1140973577) (lf 1140973577)) (node (lf 499749) (lf 1062977062656868364) (lf 499749) (lf 499749)) (lf 14564270233) (lf 3539279)) (node (node (lf 12617728148) (lf 116561923440716) (lf 12617728148) (lf 12617728148)) (node (lf 69823216672815) (lf 1062939679261065252) (lf 69823216672815) (lf 69823216672815)) (lf 827429) (lf 1597560)) (node (node (lf 57727649128487) (lf 122606552645644) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1044938474622779440) (lf 57729796874249) (lf 57729796874249)) (lf 140203773452463) (lf 7600959357463881646096)))) (node (node (node (node (lf 1597575) (lf 7084261376612771282968) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 122607894986800) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214411) (lf 1153022671622438962) (lf 13893214411) (lf 13893214411)) (lf 1657385143260282928)) (node (node (lf 11476787339) (lf 819742001653530654) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 81367081844748) (lf 61026049777679) (lf 61026049777679)) (lf 1008921229322190992) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 94566322470956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1153024868229808142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369933) (lf 3449251)) (node (node (lf 4362280977) (lf 900825486644019264) (lf 4362280977) (lf 4362280977)) (node (lf 4362592313) (lf 1153014974235623462) (lf 4362592313) (lf 4362592313)) (lf 7047274537) (lf 8264825971336519286800))) (node (node (node (lf 13221666949) (lf 8264925054926368129048) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438178) (lf 140752455237700) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 990906280989769924) (lf 1153035866164822072) (lf 990906280989769924) (lf 990906280989769924)) (lf 17114783975)) (node (node (lf 81605370651179753903570950) (lf 7822320294045380313118) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719405) (lf 828755793682972684) (lf 3288719405) (lf 3288719405)) (lf 974919) (lf 3195179)) (node (node (lf 12282159251) (lf 954858786567913518) (lf 12282159251) (lf 12282159251)) (node (lf 8120639529) (lf 140747420860436) (lf 8120639529) (lf 8120639529)) (lf 1013431976714764496) (lf 774708755769425936)) (node (node (lf 95119098552453) (lf 7600977402648716738632) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 846770192460939306) (lf 1663171) (lf 1663171)) (lf 15906726091) (lf 756683910288834576))) (node (node (node (lf 7305658333200028598407) (lf 864774699660869656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 1153011673687425032) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 1153052359107919932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141304358985967)) (node (node (lf 113811198697607) (lf 1008893186003435550) (lf 113811198697607) (lf 113811198697607)) (node (lf 466995) (lf 846777889042399244) (lf 466995) (lf 466995)) (lf 2023575) (lf 3342661)) (node (node (lf 828746454143238280) (lf 954863184882860086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389140541) (lf 765702099828031524) (lf 8389140541) (lf 8389140541)) (lf 1990891) (lf 107213927415852)) (node (node (lf 6715398561535624495238) (lf 954876379022393422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 828760191729549360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307833233580) (lf 113259361976336))) (node (node (node (lf 110511187370117) (lf 756691606870229022) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763674276) (lf 8560117987306438590472) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5436448785) (lf 3252619)) (node (node (lf 1140957193) (lf 7822320299542938452008) (lf 1140957193) (lf 1140957193)) (node (lf 34638441930803) (lf 140753461166092) (lf 34638441930803) (lf 34638441930803)) (lf 1007691) (lf 3424599)) (node (node (lf 120958896783508) (lf 123159127523406) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691372703) (lf 8707664933691781955620) (lf 106115691372703) (lf 106115691372703)) (lf 15638241445) (lf 1008911880586788928)) (node (node (lf 31339370061861) (lf 122607894986764) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 1044939574134423600) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696983726) (lf 8265060158517142978576)))) (node (node (node (node (lf 1089541) (lf 711652312329994264) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 127557509644336) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8634004080183119200394) (lf 1153035865762168882) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577880243)) (node (node (lf 909820593553129611) (lf 113260301500446) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015105904783) (lf 140747420631052) (lf 105015105904783) (lf 105015105904783)) (lf 1745107) (lf 3244321)) (node (node (lf 14295408787) (lf 819750797746552878) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 6789140490831622602772) (lf 4362543159) (lf 4362543159)) (lf 14832804045) (lf 3187075)) (node (node (lf 1297071879068254224) (lf 918839885153534016) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 4362543153) (lf 140748628820006) (lf 4362543153) (lf 4362543153)) (lf 128108608430249) (lf 6346391609265000529936))) (node (node (node (lf 1006706695) (lf 7822239225953552613400) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 828737101985054728) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 1153051259327840312) (lf 61028331806735) (lf 61028331806735)) (lf 8121032761)) (node (node (lf 113809185431691) (lf 8265060166213724373022) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 97859890708492) (lf 3288702993) (lf 3288702993)) (lf 1777875) (lf 3178801)) (node (node (lf 1253401) (lf 9371954891426951331886) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 8707691946493453205524) (lf 66524816023577) (lf 66524816023577)) (lf 876645) (lf 1008913528579162128)) (node (node (lf 1026913085091496068) (lf 8265069196502723313736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 6789203553321033809962) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943787) (lf 774698308798349328))) (node (node (node (lf 79791760605864921497911300) (lf 8265060162915189489688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 1153012773199069192) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 8707800059272789360708) (lf 1712209) (lf 1712209)) (lf 141304358887615)) (node (node (lf 7600842263877932630150) (lf 1144001175227400222) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3422855189) (lf 1044938474622779404) (lf 3422855189) (lf 3422855189)) (lf 8120901705) (lf 3375437)) (node (node (lf 972878684850651272) (lf 116561118134336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 8707628904894762926116) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 11678277678)) (node (node (lf 8486322024707295297670) (lf 1144027563506499662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 846777889042399280) (lf 13490512007) (lf 13490512007)) (lf 130307430383788) (lf 9664692240))) (node (node (node (lf 110512261177481) (lf 7822194193255813709854) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637904994347) (lf 8707709954294892953608) (lf 34637904994347) (lf 34637904994347)) (lf 114912858317001) (lf 3178761)) (node (node (lf 5435957261) (lf 7822239236948668891180) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 747675606690611214) (lf 101717107957927) (lf 101717107957927)) (lf 1810587) (lf 3514795)) (node (node (lf 105014032031887) (lf 14228062292) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117023) (lf 8707691955289546227748) (lf 140200686117023) (lf 140200686117023)) (lf 7047274535) (lf 116561319788628)) (node (node (lf 57728185999397) (lf 122606552743972) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502109321) (lf 1044949469739221040) (lf 119310502109321) (lf 119310502109321)) (lf 9372022478413690945710) (lf 927820696397660176))))))
set_option maxRecDepth 524288 in
private def p19681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f226ec52509b934fe11b8557046a34f600c82d0895b139c28f84ac9a77058409781828ca714a4329472b8a561caa691c4ef1a451aae24f86aa99cb06ac67246af83561aba64dc531193532562988c948cf706b433d4c918b1e3242643c52d190d31fe0d78c7e8bf706b42fd43cf87660f3a1eac3b307a931e60d68c78822f129408b41bd835206f20eec1ab03b9077e0d581de846b06b411a453b8a5614ea29bc52b0a6d076e0d581da83b306ac0ec41d78356075a25ac49f096912be24f84ae8967127c259441f876e107a1e8c3b307a10f4e1d983d288af14b422b43e5876a0f9211ec1ad047908de0d68236847706b411d4239835a08e222cc52d08b11156296845488b714b422d445d8a5a1172335c52f0cd5198e29786628ccf14bc33342d1835e0b42167c1af059d0b360d782cc830f14c40c341818a6206020c1c5310305199629786648cd314bc3344d2589d63492311c6330c45328e0d68ca29a730074678812d02b134de01984369a6b058409d8381031314c40c44c7d8a6231f2699c52302e134c667b801c830b14c40c24d2d8a5e34b2697c5510b4934b609d838518f934ae26b815a9a5314b41ed84d899ef14c467b4d258a563492693c5770b4d349628d848b0a6d1b2e36583a08db71c5c36d4d23825e01f40ac4d218c5e1902676c531070a33b2640c53101b23202255c49d095514e629585389a3f0f641fa4d1d87760fc264fc15702b204cc1a6469b993e1a6a396c52b09da14e2372c72d0dc933d60d68cf49a3733cc38544ad893e12b233fc49f0cfd1c36387870c84132e6c10485fc862b105c28743138626135c18a4d19824604cc274815a9a2f322c0b84d1580de019400e4d138a6205840c08c9b0176041c67881589957127c6554d118a3a0584298812f09da31f429c83a502e905ce29081728bdb17b4683c6330c6e157a654c52f1a0e0dfc26b86648da3127c65446cf8da21b3a687c7330dd71c3c375453589be1664320437782c20dda26ec4dd08f214d2686c5890b4d342e645817499bf127c66f472b8a36123c29b46cb8d961caa684c52f06fe199428681829a0f14bc1bf8c7c9a0b191c322855e8c47128c32286228963127c25844ad878612b2681c5230906105c21b4d018ae6175a37ec49f0959022e37f86fc81130224003808a99ff160c67ec5730b4d33ee2f685ef0abd0dde29883770276060a67cc16102e9326e09c8c9a99ef05a405d818099eb16e411c4cf38e5a1caa0b9c12302e533c6090811d00391c9639387248d971cb43654cef826618e418b45df8a56177a0dac02d03691aae2738521095d19fe28f83c3095d164e02f86ab0e3e19fa2c8c5930b221362676c6390cc933260d58593199133760d5834d061613642c98cdc90e3155c2ad887099d715cc2d24ce58b123392674c09b0a1d339e2ab85d699cb013c0ef4ce38cbe19c2670c113059706bc165428f81260a3c1174cdf8a3212c266ec05503b5336e0938cd98a4205d266bc3b1084e0f0266ac5730ba9334e27d817499a30f7c00e4ccf812202aa666c08f01da028a665c4e709b1332602a81dc8d171c8434546b98d72150c4104cc78aae17da662c57b0bad2aae2e0850e886b06a4555442f886a10bc28741bf835215dc0df4cc38af61c160d481be8e03014426c43d787660f5a357c04f03b506ee0d481ba8cf319e438246778e3e1aaa2e7c1a9007215f40df45698ad20ec40158427078218ac2e740a781fa029a2a1c6770d5d08b611685af0d7a150c33c87008d431c1c350422d8b5e08b2660c5d5197f16d42db850e997b026404a8cbb82da143a65cc6ab0e3e1afa65bc6ad0d6f1c8435b41c1835200240e04cb583520702659c3b3007215f41e94cb1876600e42be83d4995f06a42bb81ba8d6b1c7c35a4cad898e0c620bbcc8b02ed1c0e2e780ab0e061a4637d86909957139c654c5210961329e34686d58e261b52652c09104a602aa0dcc1a903711a9638986a49947170c04e823a8bbb16e42ee45df8a32139429b45db8bb6151c2ef4821834e010c14781c681c715d42d140e181c20044071433d867a0cac19f8820994306bc438c16305a11c66401862b10191b76020857f038d1a760d78c8b003a044c0b8467d82ca0274287467b812e16e411e45ad8b5a21c42cd88ba89731c6438d867b0cfa1b7434e83f50972051a64fc70f0db9327629584eb092214da64dc0c1192916b62ce859910ed16ae2d685450b553266295849f09ca136252ac1ef03c6295264bc52b0902105c22b4c9582c20602649c52d1901324614e8a1d8b7e17e250dca1d14361362647cc8f0c26184461c4c8f97ca18345f34c8d8b7617d2209c1690039103620984c3081916f60d4857d038116ee2de85bb0a1d322e0b1816500393226277815c8de71c9c3794c87883a1172112c1a903560892642c52f09b2195428746ed8cfa1bb2641c52d07b6105c23f845699030f6c22d4c7f8c420b422feca5914ca07cc53545fb8b7e08f20afc5fd0a9e17ea0abc15f098e055a63cc09b0475235e63c8c7f11ae06444034c7f832a06743d74c79916226bc0c987e890cb219445889af031e2152432cc7911ae06344324c7d82c2060a63dcc7b06620c8c4a74c7b90aa0c7c4204c798336065440e4c778ab6151c555c0350381294e0d181b4948b294c01480231489294e555802114a5) (ReplayFast.packedGroup 6 0x1ed40c781930f0d1ed6412818b0f69024e04982810d6f1adc1634a8b8b1e1aba544ca6b151618145444e45812e0a6c11c4e4380560ef465380a49c83008c5294db38b66163c2298db29c7f00a452946b78d6e08ba71ec09104fa08ba71dc37b1a1138e6276872a8623135c33186650b1e0a9c18881de9c6f0b9c16a8b62936f11cc4db4e3588ca119c4dc49b788d211e44db4e338b6617526b8c10709351006200857500660f52318c5e30e2a18c46b84e31824635125b3cac316ce09945f84c35806615d420083d2986730d45f1860f186538be2dc857b04d6176270ec26b1c31296609184ae949f29640fd81ef040e293a52cce1d040207a452c4e1d9c3a2942716cb7104c22b3a043c02f010d2d767168b5d157209345544b5d84a62d72716cae11706092c5e442498492093c1308b5e84932aec1248aac9c57005400b8d069c5316744e04b5d84ca2d72713c24515a1389614e8e1e9c472f7416b8bea97272dc4557825f1725388663c850e9c3f16fc11b4e1d83ea2d3a59cc19311492c7659c82e905d62c7259ccb3905e62dca70dce1b154a090455f4e1b849609145b14b59956a2ecc12b8b589c3315ec0dd4e178a32139429c4e15909a384e313884e9c2311f423987929c1f192c1aa8cf89c1b06ac0d482229c1700d425a4e0983be18dc2c7866a9c0f148437e4e0588be043a701c5171c05110627b84409c07171c27285190bbe117c20a8d5f0e5e1b846ba84288cff139c33f41798a4204940bc4e018a4233e26ffc573044533666458cd8882737bc0c381850272104a6fecd070cd137ee05e80c3003937e60388067003905be0b784ff02f137de246810e8ccf34142f6c6650bda199a6fac549059937ce064810c9be3131c26a840e9bdf059c09a81829bdb1aa41de411782ce045a6f5c25704ca2cd26f4c453092d379e20a84449acf14243334d4f8272353a38ac46f082a0f6438a4d09818e0612320c66d1ace14e426284c71a11149629286409bcb09e433d82709acf13fc27e837f1ace0dfc3324de381b206126f0c18b0fbd377e0b1841f0a1d37760b182ca81cb189445040db81ca122406d4ca9995213f467c4c1f983e0b845c74ddb854608d2485c6a50d1917364b885cd121537066eb8dc0930318a44c04dd9831e261a6ebc6290c4e26026eacdd51bb2375c5db826115653766120825704aa2ae26ebc24904962b0a6eacdd516ce2a8c1278b569bab3754550825b16b9375612282431551374e0048019024d3746426818f1149161e314897c880700dc1eb43f788060fdc26c45858b0e161426c4dc78bea0ac2401cdc71005373e298852f07213736089812689570eec2554dcb8a2a145c4e548df91be062c407422b81260a041154dc991ba062c4064dc7831623426e2c52302e9370e1d485389b83262c6dfc62b12fd1b06314862712ad1ade35b86c09b7b143427e81708d5702041a3813319110f261e481250d5536ee00480828dc7136c3714db9812e0072662c5b9198936de1db850e9b6b135c0c445a1839208822cfc59f0b42157a6d9c2a90bf136c665383bc9b5f07e45f546a98dae1aa26d6cbfd09522cda6d5c4ed1b411cce2bc83d282d305a406781808dd7166426f862d0a5210541ec85e308821ba4375871b0e6613d43274da987ca13626d0c51d0a711c6e37b86db097a19041fa8129063a3682292c5250e35369e02883e49b4b106c21d4da3826202126d0c05902b911561ed84549b3f04cc0ae4d9d80d6366e0988158943b0a8c50e4d99898a135c0ac4d9787b21c9a6cac0c50039364e2918d03082e36461ea85790871363e0c48d8d819a034c00e4d538a46354a6c5c07b02ad36260978cf7193633c26c3c41708b936162be83d69b0704bc64a4d8189ae05726bfc34d02b935f60988d389af70f6c24b4d7999e61b9432185e30c9e12dc2234d13825e344a6bbc049044135d61dc86fc89a7134c22e4d73870a060a6b8c6eb0e66194a6b7c12b0646051a6b6c4411a1e193a6b5c0d5192935a628e81749acf135c0c14d65808a020a6afc6430c5a357a6b1c5e50ca13586321864e9abf178c32744198832157a6aec4f70c9d356e316864e9ab300bc04147138e26143a690c32d1a41355e20d84369a2f00cc1e8422d8a3a327209ec13d04591bd62918d168dc70eec25584290dc61bd26aac4471a1e19426a9c16102e11c4637687109aa3147468b4d4f826a007230bc5c70c2d35362638c949a97105c22a4d498a3a14da6a3c1611a8b14840b84117826a045a6a1c5bb0bf1350631c866499af15d41e94a5583920c622dec0390b791c9e20a84408e4300dc1e9471f83920c4a38bc42d0a1d1c562f184408e27106c00e470f8d4e1a440564709805e00cc2574707827a1bfe02584d8845b04dc00e41a7834e08b225cc4e1097106d62b881b4851f069414746fb8ad6335a37cc1ed14a91b760fa86dc838b06940e241c7834a071a117c1a7045d08ae0d3822a8463069c11843bd87620ef21dfc3b1077d0f061d883c08887149c22146518a521942327c5290c9d111e29384468883149c22044458a4e1112292c6ff0a491a0e38986828d8b1c4c36246d38e421b4a371c70f0dc512f638b84bc8def1c5c38a46e18e4e1b82364c6c90e111b5e36486d68d2f1bec34b46878df61a1a363c7070d8d1a5638f8694897b1bdc25e45258df2)) (q (ReplayFast.packedGroup 6 0x30bc4b4821b15ca143c5028629128d281651582e9140930be1db841d19e12b962828c2e8b0b16142d149698c5225a44a3859918b631642138ae499cb34640b584211b560d6c56c8d2b0a3a13b429b845f0cda14ac0ae8ce51dea260e74586538c52194c4a3c94713053bd6090849504423bd465a821f045216242d14ef5826213342a58eed19e210742874ce589da057409884cd02d636ac1ad81210cda1474295822d1cfe04241108cf1013202f42878eed196a087c67282289a3313b40ab8d9d00ea02041108e811aa130e62e5890e8ca7189c3294c2f8b0a3bb42d14ad9868a34646eb48f99dea2b6419b88f895b330e456c8427185d3bd62cd88f98c5223a247bc5990b3623dc31288f8880715142014ef38196124a110c54d0aaa06ac0d485a304413bc609983189ddf0c64189863505a136161d48ea4878f189c1e3898093d300e46c24653900a27a432989d69dc70f4401b816e9d9718a44e14e6b806a1c126e1c3e30039335e20385aa905301fc113467b853e19ea1e9c0351b290f1e3138ed71cee139436883c7105200dc2728e85084208b47658ee707a6243c2a3854d19b2004411d8dd490531f7c0c58e14878f10842ef84e51c2e19b4290835b1b863b6427286d102d6108473b803719ae148424f88290a8a15f41e38e150a560ce477184891aee39aa771c90f191a172c61e4829884200dc66b84e50a4210d41e98a79045a08a44148e6b86723b8c2e58be715b62dfc7358c389ddb151c2a486489dd7044c1684ee984ae2b82773ccb31ced3b960eb81d900a6164266fc4e519bd194e058865294f30ff438483d281430afc0508aca905320cc41485cb066e29e2771c18b0f813b8604e823c99970f7c6654edf9946143a76ec5b904753b6e03381cf043d3b661ad85da9daf189c4c3494786e2251a76ac3af07560de43374cd787f6335a0e9c1d306353b4e63f850e9da315cc7668cea889b11342874ecf8b721752766c54f0ba93b2e1ad822d07a632cc2bc8278862f131426383169d93122420f4a7998722dfc1008a78987b2f9c61c860918793b1e31c86689d8b2fac620860918753b0e260850e9d8315242ab85d49d7f0ea40b74ebd8b7208da6cac57b196902fe05f8d949d77032c0864ea18a4232ac7504eb987c6117275bc5210a1d3ad604b82b49d67035c00e4eb188da11d43c84d779aee08a2656c4c5195935de6bb80829d5f36246914ead819232521bfc37f019206126bdc40f1af61032755c57908053aa602480849d4f116422e83db09353a96091816e9d4704640b74ea1996612d24a5c3631295392e72588a89d3f0b0415e88e09d3b0b4418d4e9b823e049400e4e99835a354274bc6270c5226b26e3c555035a156c6e34e9582ca05d2706c23b0a8e32d26f3c3b5094213626efc019094a377a6bec54d0aaa168c70645d999d615cc2ec4d2b89d23a32687c4c71af9310e1708ad4984f13146954bed8a0e322c26c855507c92a560b2841d013d200654e8a9504b22a5a1cec39d07360e7c5fa439d97d60e74615439590020e5253ecbed14fa081c621480187360e5c1cf8bec872b0e545f0839d184d0e561cc839517bd1fee277815902b602041a647ab82c606bc167855d1915018e0318191033a233a031c7ab032a2002030c47708e611943fd400180c2000403146538c5a178c3298d0f1bcd3a4e099807b068e057252ac3830c7204cc1a38a549d230d8c3e64e8f80de01946a84e8d82461b42745c4eb090a14da744c81f03221e6a743c4c30a6d396609d838118f9391e24485370986131c22b850b030112ae28984aa9037206c0c881950f2d206e40d819d0f09323e0618067021130ce6478c3286cb0d947234d739ae6248271ec2451c7938d62348e349a43138c6904d7384f63962188c0530621355e2918d56836b04ec6b941a3834606d237dc02b0df5332e24f8cca9d0b0ecc7034d0982c2342271dc1611c751e0e086810900fe124a3bfc77f0efb1df43c1477f8c52189c3bf4e8380f6169a73fc773076639fc52cc52114b13a061d98e771d021e0c314877e9d030ecc73b8e7f8c4e1df6315877c9cef139428c86fc8a73146c29c4c6998ce2ffc3028c68949f123421b46f9949e39dc37c8b5303f22972644cdf1191106c60d88b5d04c6092273ec52f09420ed473ac6391ce929662748a589cf705842874e7995822b6c1238ab69cef293c5358b6d03ce2e6a73ac13309b1185e23b86169bb7025c6ed48fd86e223f23c7c1930f1d21460c788509ce726c4459818f10ad39be11a8237001239ba36ec18f104506960d286dc9ce3134426081588ab306b411d8559003939be2a381bc942f285c12f8a2e9cdb0c142c481d89cd707ec12b88e0942328944fc8245142139a62bb821b006206f272fc2151cbd399e1b5889c9ccb1a1c35345d98a9e1762731c2ad0b1e17d2730c3750755397e2c48e5d8092077272dc5af045d396629888751cb20dcc44d4e598a5e259a499c5e3126539562c781d890eb21d472a4e5786e6259a72ac52f0a6224ac1b588889ca700bc0424e518092076a727c58903b53936074803f00b9392e1b583651121392634880a29c8f0dc444d48118082204243ac52f0a620da41b388a8904b16c4117429780860a5c408c581038d157e2e8855e8f6b025c2fd479d808a03723c3c78710ea20440cc879c8f0f) (q (ReplayFast.packedGroup 6 0x9ac73446b3829e05ba124c24916b91ab647086ad03620926124826704a22a8233fc0251cca017a1e1c6b30d7a071c002822e80d312341e4867f0786355c08f80691d3535ee1bd8de28c63123c6bd8dc502de142c01b843686e30dc43184d7b9aea3a0260cc0d91a692d0e2448e46818304c4060818090a7056c6d181568e0f14bc31c87069037048c6a3481787460d3a3c7c2fd05950b9e3c782e705be305a3c7cb4105a62cf20f3c1e703f22e7a176cd7b09350b6e40d88170f1e214a16ccb4305b22c8c16d8b7885b30bb416c8b3c96872e145a182df18313ca654083ed18910f761ee840e9e4f18243078c749e4b0b2c670811502b13c8e20785cf0df1100e0ee84031e45161e2c38984888b178c2224f23999207742c4840e90e721e42e388729ccb39940d14f218b9e1c142bb840e9e3f025c11e4f1d998609d40dc454b8352152c3824aa9806206fa369c09704691ab65ae827711c103a601f802101d2017a0d2c565034a0ef436986ac8cf72aa413c867b04e12aa601a8cc30e0a09d42a38097053e08f2130c26115513ad611b8eb5047505060a083f49e3704840b744458dca33cc2224ee98cda385a71fc2691e220b4400c8e0c970709a40dc4b7d83f638fa5b3c043050e071a58fcb6516fa07bc5a8426385c62c7a0c2c16103090986131826104aa3ba2130c263159609845b3426384c6099412c8ac295532e0c5548aa304ce2d9a554c25d15512e0e5b78aad04b62e0a6aec5911b51111e1c9833318f511162238445096e357278cc639047a17043314e478192391c27d84ff1e2f115c78ac4d503013c4e097818683af0c140eb4f1180160024134823b0aae0b42787c3ed07793c361358d9483af0a9410581d69e17013402884d902a60d3a784c2cb059a004c2a881de9dc3039c3f0847b13293ae60cb89029c97170c11c4d7381ae3ae2685cd051a15252e4a58e4a8957136c255487590ea35ca6e1c5c31dc11c6e26f871a8dd711943754cd982f23362269c4d30cd10ed61da8dc29553097c5544f078aee10d2782c6430c953c0e25284a3059d3ae620b8eb8932711e44c9483b86720c9441d4db79a563a5a491c9290c4a248a250c4a11b6d3c06288864a9dff18a44eb47e188f211f43f04efd882e116218ac52d06293ace0688eb28c37172415f861a9df7105c23f84549df337ec0844ef7817a33c24c9c46913253bd628581709daf0f8426c4ecd8246055a6c0c4c51b0112f623787150bc610541ec86e91ada13d425e4ec98392087a75fc57907ad3a1e19c833710453a06116848f1b8a142c6c24d4b844a20b265cc3631a95071665c81c49cff00d40dc4d938906364a221c109021e02bc22f844292970dac4a54d1f83da2042655ce9b1955215e20588571d2d251e11289a090af251c20586271a56215a1f9c3d908c20fca34dc04f03b918be23289a28a4b15e437e4147828e1a6c68f44e389c60cb431785249c63153c2eb4dd78b7231e269bc5230a1634dc6454dc78a1605d26cdc5c51cf2094c12f8bb49b2f063c4b04d91878610da6c2cd91086d35d624785de8a97152c00e463d8c720e0c31e4d4b86ce246a214c8f9085134862308d969a1733ec4b4440b832a102c76b48059c6213a40918a5902ca058c1e6801d1a2a366a205c627031a0644685840b1a4218a44024d219a16189c690818d1c72213a690c191031a102c31489cc8817139428c840b1a421e6a205c51909ca1cac690886080d30f0c273898300d2102a690c123096123d603e8df68b37166c2cc88f49a3b146c2408e871a9534662408536892312442ef43cb879639da1d3c3c9074e3a6a0e9c63903a51ca62478ec88e1b113c26c44f78a2e192c27b84288def1c3439443f18b32137c37b83f1096e14d2376c6ed0d99342e0ca822499cb088c08482730536077a668c1910fb108961128ccb9a56375a62dc371128929f62bc83ce8d3f0004341869e844b089453e4c598146071c60dc5430d192b960e4822295b311bc68e4a7d8c4e251c427441f8b86107a502c5991a41260e1da8cd087e31b6c6ba83f0928f06344a349698c720e0c33549478c4e259247cc3b91ced23de24485de91d316644c946538ae6168a2c9c1a50082164a02bc057003918f633a86648c33072415640c58b3211bc30c4057827a073c03380c507c6015a2a9c5fb1dc2059428743c7994205c21d3c13d199508961e38ed71b5608946c283a707520d2456c851d09da14dc22f866d0c7a33840a785530b5623dc31488e9128e29f416e8c1a8c7b36ac75f82248abb16440ee4553993a260a1c8c5451d99089611281231bad089656c851d09da14dc22f8dab02ae089464e8e8b07fa29643368652844b05bc11285ab084234ac276815b0262055c76c8391010a00cc47c4391884236ac76c83a51a5608942d58ad902ae19b403783d112d1089656c851d09da36ac336852b1a322814112808102920e4403581210442342a1c8c5530aba18f46f34225940a2b6468c81210a3a13b46d5866d02f605740988225193a3a2c74a80dd07560e445158e811a7128ae0d58dc6844b13b40ae8131024214741128a2b1a1615342aa85a29457152c2a985a2844b13b40ae8131024214741128e951cfe34e2502cd19024210846958ad91b5619b428e84ed0a6e14ac1d28ed902d633940a4808100f601ac1e884950442) (ReplayFast.packedGroup 6 0x48c1168591052a352409986390a5e01b41fb816b036a04740c8807715922a8c51e820111da189c43c407789da0f0c1ef8d490a5e06d4242822d0a3a03dc0758a5100aa037404c850f18fe0b84531406d93e2170c4f540278a3a0e5c08c817109da0e5c6a4802700ee01b41fc8dab0cda141c0b281630a960f0c1a682cb02322c7471b82df04c50f0e2978e74804f0e5c08c8d4919ae14740b8816502c6009c032806f0786152c1798b6c878736ac1cb80271c72046466f806f07a219b428e817102c216b442b88ed00ca058c0b2854b05e62dac2548e2881b70bcc5b44027872e046428e81710a0e36ac33684ed004e021442987070699009e06d80551b560e5c08c851d02e2058401385ad0cda13b42998709006611241e1859a8893089447684490b3a1fca224c0eb03222b1c4d583bb132d0f0e6d584ed0a3a1c241cb811902e2058401385ad01b601543368d49090216440c880b111d22692013c0db00aa0e5c08c851d02e2141c6a48dab19ae13b409f85330a5e2b240758027011e112421080a50d1e1a840d0817d17ee197422880850e1200cc1e187d888a304c437f44498232337c3ec8d17078712a45fd40db872e046428e817102c205942838d491b56335c33684ed0a6614bc3268045079a036c042843d08a61204228827b0062112432e829f054a13640a6863f0e322b245f28b9b18122ee40f285810b62092c2f586c907851c662d6859b044a23b40f481ff1731166e2cd88ed0b3a26ea31fcb6d16ca2d3c2d681f311da08942cd4449823236f44b4866b069a309a1cbcd2b072e112402a8d491b56335c336851d0e322ccc0b8863f02c216442d6806500de215c3be88ed1aa216743bd47199b5619b414a83970892352466b8149029e325438c833317ca215c2d647198cda0a5466b88ed065e2f942ce89c10d8318ac4e3465b852a215c36085ad06562f921cbc44900aa35246d5866d09da08b41fc83fd14b20e5c1cdc2950b2218fc0a4814f02d60e6a31fc0eb152d0e5e2768d4907fa29641fc822d089201546d5866d0a3a05c40a4814f072d0e6e29783950cba136450a839b14310e5e29782950b2218fc26c865d01d62b041cb8ac48c7f03ac4f844499a9236ac66b866d09da1474022810708920fe41fe848514b20f340b88149029e196c06e8099190a287c50a863f052a0cbc476465b829e052429781b518fa338432e84d90bf7284c16b8a1488930114729808516661c240b881610b5a0a540c88590879b02540b080dc8793094c5ab42b58c022b32146c5451c6101561468dab09da35242978055161e197c2f785f30cb611242fd8a591d0a048c0ac82b507920f3408484948bf714bc6d5828d00aa2c3c2f785f30cb611245258a910212170e07b85918e3218a43ec444993f6352427682cf09b20534583814905d62be215ac131056a3a640d582ac859f0fe402583e4856b04c46a840558bc2332c02a8d2b026604bc6d5866d059e23744da82b512b10b3e099812f1a5636ac336862b1356255446882b5863e06445838719029a042202acd2b051a0ad43be8054856b06ac0d682b080ab35242768dab0cda3254695851d051a1d6c21e89fb0a5e0b3c284850d0caa196464282b500aa357411683f908910b3e2768dab0cda0a344b482cf02b605641a68d9d00ea3542167c28d12d214744fd852f19c22c14167850f02d60b7458442cf9a9213b46d5866d192a34ac146875b087a27ec29782cf0022027415882b3152216440ee865d1aba02041168a4b01ee1c62167cd4909da36ac3368d2b051a27ec2978cf1059e0ad4158865d0b861364394804b08931c641f1ca4b01ee2a42167c1cb009235fa146c9fb1b5619b4276851d1a9214bc14681330c7239f464a84d9059e197c32c8b0f1d1a0bec2fd85e70eb6189c09989fb1dfe0f8c224850f02ca33c457c815b05fa0b8c582475b8eb6276c46e89b50912064438c475b8c5626ac4ea88d1091233422fdc1ab035a2bfc1488b0285f7248c49b862b12810bde3148938859f04cc64a8b0b1a560b3c4948627124d0b3e14a836701cb229c07288a4852b3a5c4b1428d851a2c240b7811d05960b74582428d9b5619b460989fb09da14746a4852f051a2c3c14a8aff059e14340b58de2859f27ec7728c13161605c408e812306ba0b2c58282cf05262c0c6e182690a1e170411e801103be16442c4814b029208a2167c5fb05ee2c1c10582e115f50a56276851d1b5635243368c13051a2c3c5858295059e05c408e812305962c1417d85fb8d82247a167cdab0cda304c58584ed0a3a35241468b0f052a3c4c286816b02c619ac3198d99059e2c1417d891d0eba1d6c44381911d1e3a42146cb0b13f614bc32b891b02c605940b585fb1606378c57f828d05962c126f1c52f1c123674772491b93f605c42dd850f19c2154c2258b05160617e42c78aff051b0a3417d891a9827304c64a8388982704cc0978388889b0474090814f010201ac110801d185e106c24a417f82fe11325bdc2ef16e52dd65bd82d705d22dd25bdcb7b05c2304a327cee50612337230bc5e308d6190c30b870b096f1b946798727096e193a68cc51b1a31358e3218d6299db33b428681b49a9313b46a44db5827631f26d1cdb50cd5332609d81828d731ae41474b5d8cbe0aac0af4231812216bc11840539992077402984d88d7b)))) (q (q (ReplayFast.packedGroup 6 0x2414692890705de1474745890f121a1904488851d1212123632185c70a2e357c39787251c1d0bbe2758d2505de220c43d851d1b423a2c440866d10fa2214701862510fd0bbe692848d05de08b40c587ba85df34942468533045a0894177448d8a6620b41128830890b146c3964481811e05320bfc02502fd07ee5d281fb173110e62468438889b0c1472a4449805e049a201c5510b510bbe0c587be8237046c17743f99b023bc20d2c3ed004a172c0d243c38a3e0f0a1e3ceeb078d0f96019873287bf108c3f643cf8d52068a1e6cd5902e10bbe17784aa878700e470543b1818e34d21cdc07b02110d8e2f48d5485e333c43fd42ef8de21b9469042bd9ace134a147c25f14fd06de6d5800f0ce1069e687815c8323148c6e3843a82ff1594787414d81ee028a0a4c6770d6a20842a0828e81c30e1c06c866b0a12143422e84d50311036e0988d6a8133328c2dc8e2080d7125c256849880ab189c44c4027825e0602007c00f1b5619b46db8962801f036c007854d035206b42ad80271c72175413987590c4e1d52013c00f004e0b1415c87410e72102c02a8734801f009c00782c5057201ac69d83870f8901ae013800f1b5619b416280e1058a1f72007c4ed0a3a36ac336802701b635240a6817f001e01ac74f807b191e042405e8cf106ba05ba007c4ed0a3a36ac33680271a9205340bf852f001e295431c8e7d070602640848c9f01863bda04cc1331a92122411684ed00de041c0328e8f013204740a78cf11dde08cc6ae8503013d003e01382c109da14746d5866d1a9205340bf852f001e01ec695806f020e01940c880991aa205246788233013e140c2ae82b10cbe0ab2007c4ed0212030c05e800f193e048c67881918ea618a43a8400f89da34ac0078d390322215c3b741918e9a18a43a4400f845a38e40078121036e0bbc1e78a7d078505fe69582b902fe22344478625111505fe42b8926829b14bc0b08d3b1a26196425040db857a009a04cc16502c601b668a8ef880d71d5c205874480ab0e1c69d40279a561dfc6a48dab00aa01b4013807b089a0474040814f044201d40358c8b029234ac336851d052a164404c81b50321026629780991e063b4a04cc52f013219642fd850e813331f40c8405589da36ac013806d1a5601ec040807500d619b428e8d490a5e05c40b7816106ba1dfc6a88e990a9a15540d581a90ab60884139814d068e175424083cd059e2fb402a865d055a0a541cd805101b501b669581a7004e35246d5866d09da14cc036817f0132122474982950762039417889d30c56272a178c3df12b2276c4e389e5063e0d8c20a83d908861b9c37786f30d9e12ac17883a087bf0d5c31589d51382255420a83d9063e0d8c22186ed07410f0e2a2857519c90ec607286270c5208944e643978f4608943f142ef80763542131cacb01ee29b20e9cacd01ee29ba0bfc22d0133074c036c1a7004e36ac33684ed0a3a352429781611a7604bc0c08171036a0e1c32e865902ba379c0bf822d090a01b4785850f0132037a0bfc12f02c2060469d8d7d1a2601b40bf8494834f009c6d5866d09da14746a4852f091638e46be81a702c234ec097818102e206d432e865902ba048408e81231bce01b4785871283a736ac33681d2834f36ac71c866d034e048c0e9c591052a06460c880e4834f36ac0138d49090238e433684ed0a3a36740b883cd00aa03bc3ee80e18f42102c3e94051997222441b08888804f009c6d5866d0a5e0144276834d02ba04bc09884d5099a327c091811d02420a540708591034e3494790840303a629441748a6483a7057426a812f034e3c841318ed101ee074c55181fd1581098e0ae84d5025e32247918ebf03a7064407b88731595069e2d5839681c30a541a6822d021216ac32d877d11da069c07085fc834f06ac6fd8ee481c30cbc5f281f5173101de65380aa80a336ac33684ed004e327c0918077045a164408e805103520484790898302ca06d46a48485034e0e0c070805501df03bc0758a3c834f13b46d5866d004e327c091829500ee08b42c88191024201440df81b9023a06a4790898307a21c142a4851d1d2a0b44099815d170605940da84c91a4a158411f8cc30b9e18e4297831b19ba09ec0d380eb01ee015453682a90c0229ba0d3cac715962acc55f83b110e618742cb81a680ef36ac33684ed004e327c09080510266047428e80771d2a152c74a87050a92151c0ba8f1d194208f41c181d280ef36ac33684ed004e327c09080510e0a151466185cf037e048c0b581b500ee0bbc14a420187da390a03bc0271a9213b471c84890212369c31c81330786286c4f88a1f1442109c2cd40519b5619b42768027193e01dc2d5826302d606d402883c313fa27ac50f82010b5a215c476405189da36ac3368027193e048c03b826302d606d414a8e7d024235241778e390912042402883e50aaa0e441ae8d39012e09ca177c5ab07bd098e6d580770b5613b401381331cfa18e43368c9f0246048428e8d490a5e098c1e1817502c20a5417783df8b220e5e1cb83d1959203dc5354397832216b2177c489021201445f6426394320bbc4fe407789da36ac3368027193e048c090851d1a9208b469280771cfa18e4099852f00da05d41e183f702ca0f7c69c854d035606b42ad86f904e2175435640779b5619b42768027193e) (ReplayFast.packedGroup 6 0x2e5a0f5c27d050a2f320f2c1eb03fa397c0f28beb03c62e9a0f2c1e5091907ae5c08b71040607ac52b8e5f16a907f60fe8a7b03ee29c20fec1fd1b5d095612a885b1582097456d485b84ce096c5f3425597be2b5c12f8c2884a30944716825504b62aba128cae3170a095c5fa424f849e216c439824504a121ce42d8bc904b62aea42dc25d04be091c55c48538aa218ec74e4841837200c4084483597ae2dcc12c8c148e3f06cc15d8b64826704cc38f81c91dde0c640898c268e0f06e473f842a849b1c1c1264833848a2cbc16b8b30906300c410681b8905f097c5d947138e262ca41718bbe8e270bac16b8b268e231c44122825316691c4654b8247153908de21a85491dd5070611b82350a8e07021e4c7fb1e2232d2173c7130e210906120825715790b6e5b88bbd04962b3a126c2db049a09941e4424d9546093455942d585ce0b54591482d9412097c4ff482594060b4416b8a0090472abc5b8824516c107ce0f98b649043097c5bf481190220ba41758b2290232d041798b808ff7151c2a48d3d04751fc601881b88f8b0b341658557003208ea289c4150a251f0e5c9825904ae2bd229dce171b56049a284c551198d117601a8eeb0a921c12215c06f02ad0db6284866108b90cf6338853a8677358468d861485b71c1c5b78bbb04962b2a151c2db05460cec0cc818b115d0cee16d819705450ca663c8ede80a30144215894506da226a193c329067a0cec19388408f771eec17482d716c51f0616b8abe8f772d941708bd68f472f6416b8be28e4304ec1c08d8e8d1739dc3908cde85470b6c151819b031a1eb2151c7e7031e1e8a06fc2a3008a114c08380de865b15ac01583bc81bf025c06f43298652208c19e882686530ca4471832d11e50ca6194833d11c9125622984948d031a2c34045938042164a3dac51f0629199e28d85f90cce17d23d0c20f04091e7e2bd826f08690a6e14d81088f2f19143238cfb1bf91e260a786f885ab2e0416a8b78818304bc0608d308aeb15d437e477f8b32051a3bec32312b11dee68a81588ee713a4368476f8c5625523aec57b1bfd062609d80c703111d6e14f86d28eb30ff468b47578d2203f4056429d853a394239cc1ef0e711136105844c8eab07bc60d87388ea70a841348e1e8ea30e94671474d81fa1ada35dc58f054e077a0a6c6bb0d2205323a4c5b10e8b392435d45b185062092053c2830b6208bc35d8691014d1b5e36b869301591d0624f8dc0837f08640df47398afe2d9a39ac05f000a028a398c2891a3d1cbe2b78a528e5b127c2528729829e1122078c03f01e2017a168c4a3094a0b4238cc4bf1d851a2e34580a484a3090c570424f849e1c64559825115851c661338253176d093e5658bbb049e2fc2389cd9b1cf209145e247119b362f9a383c70704ae097c1228b5e8e0f1c1c556824115751c1e123825915411bfe12b825f140d1bc665986fc8ddf127c75b46ed8a463612172c2e508ee11cc3f842e58fda11f44dc42dd96ea0b7417242918b620a440488811196e08ba372c02101f6017a152c30d054a3c22162c2c505721f1a2a5c54b0dca2d941228b5a8dcb095c1258bb48dc70fb41df442b80a22482016c02d08551b260108e4c8953095c5be4069895201a229cc5710a711ab61358cc4889b0a9c22646a98b663402347c2fd059919de1098e6c8cb709b46eb441f813a107a326c09d1c9516fe14d86af0a9e391225ec5290979051e27081468aa716fc2a945138a261b8a320c3331d0d15b61b58c5a8a7300b41e041d583aa0c621ebc5230a420f5a215c5711bda068a104c4ed0ce908161548a8a83ff15b452941fb892a14e424c41f396fe097c55341f183e207cc1048205040629720f9c1f114b62e641038ba483e307c40f981ed03de29da0f9c1f114ca07d45f241f183d607cc0f88a6a83d307ec0f48b1f03d607cc5b641fb885607ec0fb81ff173510ae5a88b4f040a2d4a0f4c1e303d210aa209c1ad1bde006c2ac8235002e034c209463f9c221e5c23b885e803706b4004801b012e104a30ecdef05a1185e0dd81b90a8e002411d45fd9d621e5c238885a8bf72a6c16b8a988bd715b4720453d94a614f45b341c5838a0b1a2f4c2a30f69170e2a48d2e857b0da46b140e1870e17cc06c82bd01c219546d1451b8ede189c3b944418dd21cc422043b787660edc247851b086d138e2738e06825704ac27145a9818e360a254c3b3076e148c527424998fa12a464a41b183620922172c2e516f62dd2172c2e516e9166e0b58cba8b2f080c0f88b9e8b03086c554455d8b7239122aac5af1c79152e5608aa704822ada250c37b124e189c25044d39bea1c12264c1611b8912861bd8928891b07dc5cf44618bc612da220c3d908ce178c2208d5a885707945f240c587b2118415c85e7018a1c4439342ef920a0bbc2508d250a66003c28e822d1d1610ac3df87bb0f861f043de8225091a1e7a215c9070a661324269842b122e3444112888289a7003c29989191a220894442442b8c8610aa264c53312263444112887c8857145c2e38477082a178c30b84b701fa1b7c21544a9818e0e2a250c1b705df0bbc482432b870e3422177c2ef0952349441689030a3a08b47458789105e0b142ed88330b8e185c41a8831094234b4415832b069e2f9a254c2ef045a3ae43e086270f7d1286205881285df)) (q (ReplayFast.packedGroup 6 0x2c5c01f808f016e02e413d828705162ea462286771856080c0c786c88493381407dca8100e214cc07d89bb17ea2b8c07c824907d60f7a07dcae3150201c407d8c54862313ec6e342f187d2108c2b28e428403158c213820085cb08fc2ed4249989205e653e81790e65077e3068c5081f714cc24d8c4d01f6109423c87ec838710942118c5507ca31220dac5d519aa10320d0c425084e31341fe8c488313315c06f8b1682e70ccc1984139929a24b40e188f081c339fc0b740db88a6287204fc5471cd501c64e581611ad201c2039c5c11e3d01c64e5813900e20d44039809f0d760356063810c813f0d441958c4d013e2fd415c891f08ca24c2067ce35137e11bc4e4409f8c5e2672039c9cb02c201c41a88073031206d435d407380e2124c4e583511936146c09c8161019e092435d8135018e28ac0ba81090b9a01cc00e8233013d033e03889cb06a2039c0b0832b01aa2b8c0ba8bf50a421734067891f139a379206ac07106a2272c249813902f6360c06783e701ce0c9c0f0807f150203540a289ea81ab1a7c0d040cf82722582038c9cb02c2033c75680c909aa334c22b89cb019e03247568135025e326c09c848701aa2fd4160876b0ed223ac66c816f021201c409340d5933a1ddc3bc899519b23b8c47f40cf819e306406d8c4d02720b940b940cf819e04e406d8c4d02e6038406a4173933a05a623b87e681b704e406d896101c303646c1884b032e1f6a06dc0cf0272058406a813b01b606040b48de918ae17944d98867032e202a06dc139019e035409d849b146634ec6c184ef1bd21aac69489110d5e0c1c3c0839d125903561c58c4511d226241b7892c819f036c09c80cf189a18fc67680d5133a065c3fb40d5989a18fc23b87e7067e201a067c139019e061463e8de909ad033e09c816101c2036c0b4849b02e6033c17280d503bd0b961628bf483bf1ddc3bc89af1362189465589a882e7126c1ed8161162e06041b68311137105a649687c7032e20da06dc13902c2038406d812f02d20b9469d838502e6077c62642e5933a247c5fa41df88ee11bc39f873d05e20b920b9c12f1a760e1406d816102e6360c0708a33093637a42778d290c6e077c25087819752315c1448bf4894324ec49e8625126904e62508e3b027232a435dc15f18ae0dfe1bf85e512710dfe4ec85e7127d04e62508c9b06ee0584064837f030a146c35d848702721e044e88cd91dc61e6462446bb81923ab426a845709f633e2250c3510942313435d87f701fe2b8a35dc4770fb5128665481611af60ddc4c48139188a0dbc49241398942179462b8453162e060409c86bb13732ea41438bf486a3125c626806113710c9e193835118551e664f183bb13891e4e3cc82250f2523fe47f89a8867f0cfc4f5c34f1855277e2dc8dc319d208f24e7c8710a1d27364f48c490056109c3a48c549397272c4d288a2939726944b88225130917362ed85cd18a926ee24d8c4c93731fdc24b89c908d631324d5c6250fb1145e28b8f04934b385c6e0499f9b862aaa2e6c5cd1872273a3a4c5db047e38bc2bd8bcb1c6602443a48c56932f183c62849839cee10c42ef497b8a92339a4b6c5c10c91006e00d8edc92d3258c42b889a92b326d442b88b292931894486494592be18944b1494383da2d5249cc5e31261208612b88208c771fc40dc803502ad14a611f852883ab18ec0ea471b8b92172c43045dd955a0b84569452984c2375429285dc883313a425843cb879610621b7c36f12911106321898c8853119421443638c5a178c22083d906c5110631685290b3211041ec871a926717d422982ac925f171c4cf492784ca303a48fc2b9125d24760e78222904f063c45346e386a6081418c46db8726209a193c393064d159e2b286e286f30de436d432d884e0cb20c4c3810311075e02781d68953159c254491b8a3e3642474c8e9131115d62ba8584922f16f473b4913870e17b2488c52d0c763b5a3bdc12f19ee1dea3cbc8cb07b222ea2f6c7970bd916ee43885ba9213188c4424907893e14946604905997e175a198c3311039240e28d8dfa91ff0eec62448e986d22492450c13100ca057244cc0d91df922461c08cc88abf174c2af46698b9617244e9440d8af2103203cc0790445135e26b8668911f09b475e488783fa2fd2334c6750cd104b6009812d1b51221628d8cfa8dd72cdc6708bdc8dbf05a406a801c8db70d1467740f5959e2a4c07a8aec8d173a9c24b44f58fb2064c45044f3922a0c9447f44df80fa3a0a0f2c1e503d10d8e27a8362896f09e413885251d9d0d8e2798d6c8283050425b862706c512de0a086271dd226321b9c51909ca15d434543638282177c22f8d75096e10a44b940b386e602cc1b144b78bbe12244bc44298bc6190c28b85c7082a12dc36f8428828305044c544918922277c2f38942892317944994141892214642728d751dd2177c22f8489028112f62a6868a8283263c4b6897b12ea18b426f859908821bac1ec84bd0db60fc40a0884e8a731394292868a879f0f3c29c48278c820cc419788269107142c78a487f8c8231ea43ec2d705d221ea42dc85b182e0ba45bc487b954a2d8c12f8b768807152420148738692362a42dc2d705c22e02246ce1b16b1090e16b854a813f13ec27f809e83fb07f45e5825b157907f6122824315c507ae0f58bab04fe) (q (ReplayFast.packedGroup 6 0x37e01180f101f6315c05a8c51007e15ec018800515c610c4624802b17ea09ac06f81bd162e08346668755175103ee01f80f1004600145718431189200ac5fa8421014e2f2c35e860918a1029e04880a681e300fc0028251170a2b8c2188c4900562fd421080fb18a203c425440fb807e00141288ae308623124015802317ea1084203821b01e31d5c353403f97ea315401f899681db08fc0dc403f807e03a62c0802281b7011417840b5880e03ea038cae3020200a438784a8807f31545fa80f118aa2fd45c28ae304f201c45d4803f132d01c60148bf504b2008c0f181ff0d461a9c35a86910aaa01c201fc023080e2e145fa82590092397c10a88e103ee30ac17f803f05b101c6666860503122f2a01fc14f010d008e5fa800508422a0401180db016a08fc01f8c4d020a2b8c0fe85b900e2314410383ef01d22c5c6ed8e4518ae2ea4144859281d30084047868101d101c65408bf50046036c05a823f007e01c4626403f847e15ec0d48005084210c46248ae303fa009407c85b901da315c6ed8b17007e023c052868d0d121b5434a817f18a207e42c18ba9050e02e421e8667054217e2076c5b90c12340462840b581b6008c5408bf5016a31340ef80050046036c5fa8a81016a2b8c0108421189a0414056868d0a861a2435a80ed02ee2f2c196854103f22ea402081ed04fa071a0fcc5830b6615ec0d487a1041e33fc64185f903430a9c333417781b61ab401140ed95c62a045fa8c570e622ea41248c5717ea2a04626810504d6157458b810b1dfa10fc3de40b5800a10842188c4915c6009407c80ad0d1a1a2434885430daa1a0c35a86c302fe31440768ba9008207b43988c57016a2f2c196827d0a82071a076cae3086231242108589041e33f41f383bd0a7e0cb470e8bca81b7008c5408bf5000a108462a8ae30042097c07c80ad0d1a1a2434886830d6a1b0c0768bcb01b603c63088c4c81db097c2d7832d132d036e12f860518ae265c05ac69501f200842c180db162e00fc04780ed175207b4143805d058e063405a40ed8b0615dc648820f1906169a011ca8117ea00142108b85004607e4571825101f202b434686a50ade3902038c60b0d52315a019c30b09b100160028c4900e230d4628803307fa31343098bf480e30014624817701da00e45fa8f0d03fa2b8c0198177000a312407680391e1a2f2c0488a8117ea03e401083e700e231341fd8c51014603c4346407182ee03b40028c4900722fd40d0807103bf184c62841a183c2330a038ca8115c62fd407c8005189203b401c802102ee00cc1f3807103421a3434186e50082330c1078ba8834311cc05640ed95c62a04010803307ce2e145fa825101f207e4076872f170905de0028c49006631540bb83fd186a077c626417798aa0014624803317ea05dc62683fb132d05de5408ae3006600146248c5503422fd412f8331162e03e42be803907ae27a40d4802107660f9c21280ad0d1a1a0c38285bd03c209d43728097007a3a6c0bb433f847e16f2198c005189215f401c8ae3004200cc1f384810d1a1a0c07481e10e090686540802107ce2e141328bf501f207e42f580ed8d4e1a443438734800b00cc571800506de00c45fa80ed18aa0c9c019800507ce0dbc5718bf501da31540d0840718a201c42998e2f17960db40158ccd0d1208ae35a822a83432fd45718c4d0662108c080802b06a202b429f85650d12314435a86bd065a2f2a076c3e7034215ac12f81c306a201dc0768c4d01222c5c19f8bca86df0014571802b00660f9c0388533170a15c45fa825106a231342038c5109521a9c3488ccd06db182458b8c57020e37a21a8c02b0202108c6d880ac80ef00ac03b83bc867f101c06f8c510c02315a198ce2f110d03c610386830c12017c0788c5700822c5c6d98ba8800b2b8c0198bf507ce2a0400280f9038631540158748865b024471e822f175209ec1408589041e1abc58b41c38056097c21386d7065900165718bf501f200ac5c2825103f2068c33f86a7000a39220bcc03502dd02de2118e4280672b8c5fa80b702f231246598d17006630d45c282511a56314401484a90d4e1a4466681c3162e31340838d64864f08fc6ca42f1820e0212124cbcb012216c210dc21b170905e60bc8ae3005602dc5fa80710a6609247178bcb03fa0bc4626849b01ce1d22178c091005604040e182f10d12314435a80fb0b62315a124cae300562fd40388533170a094410d86a70d22333458b81c31ae231320e1c101038602b210dc1a3095207840f18c51175215cc686417982f231345718c55084e2fd412f802b016e01c4299849b01ce02b434686d50df6181462b821b132e03ee2c180fa84372b8c5fa8c5504be09e4315890e82f331543088bf481f7086c69340b7816e31240bc8a8117ea02dc6248cb3170a07e412883b301f62b8c01080f918aa09e42f586a70d2233340518b17011a02445e5816f1dc606b401b811f1bf608d205bcae317ea2a0412480b718aa313401080f900e214cc249843d064e38bc5e581fd0122028c34486b50d2a16c462b8453162e00fc14080b8864f0ee45718a8100422fd407c8b8504a207e42b88a530d4e1a4434380a3000a024402f8bcb1e5216e466a8c50816f313401080f900e214cc12f8427015a1a3434486d50d061a540bf860518a2315c249843d08a6) (ReplayFast.packedGroup 6 0x189412540558a6634ec312896f044a0c9402a40af931a262c0fe83550882372c02d86690c961c8c087810908be12240578d790c56275202dc949122901361ad866d074a038c0268ed900b60ce418e853301e60f9c177815d034636d418482148347068c19287d083470d942e5897482bb0f9c177831d0a6617240ae8db506120d940d1415d82ba0a1c2e4836482bb0c74114815c81e70c7416180f306de3b3410dc32504350b0e2998db50612068c161871b06c90b0e6a5881281e70c74079815d050f0c943c5415d9d9a26aa079c51d06aa08a4079815c84530c74766862512de0c2c279405b809a3b641ad866d0a3a016c1f38e8b05de19a41b2880d0ff21ff4407862b08521f6202dc0e3063a0e94336835b009a3b64161805b1b6a0cd46e4862b050e1f643db891706e608a2143c18b1182171c4408287057e29b2161c2f105850c2e2e3836485e30c2442642c3909a34ec178880d13a6243c2e582c285e334ec3ee830b05861724178404d86b619b41d280e3009a0ce41d283931b6a038c336835b009a237c6e483a50cda0d6c071831d009a0e4c6da851d062e0e5c2ef845f122e11046928335065a1ebc3f987fd0f6e0f640598ec90f910cb607183a50cda0d6c02683931b6a0e5c2728d2503162204143832c872f18ac401439381c60e94336835b009a0ce407183a50cda0d6c0268d2500b71df41c9832309ca254c3e7890100b60cb615f85c9065a29b21c9c3230edd013618e804d1c290c66313884c862f14ac68c8d1d097e130c26284c7062e325c18c85bb0b1e0aa42fb415d909a092c1b7815d064a1e2c23d883c86df0c94421424b864a20fa0aec3250f162114415883d0b32092a026cd250a3a14ac2768d491a763b340ab8d8102ba34640b58121099a146c1b78ca3085a106c0d3804d035203bc126873686df143c77683d5120a10ea1b6c83b18f50c262768d9e85870c241b282f081c7038c05d89650176038c131c62712c5074e0c582c281e7177c077853906e612540e940ef81e603bc1f140f3820603cc07e8a3a83a70db413181d30c020f421b6c10301fa2a243078a4686cb0afc13143319dda377a196c51d0a56337c4c1816b120d0c2e18580fd0206290a185cac501ee29a2184ca8301ee2b9a17bc62b115907de0fb80fd020628fa161c3970fd104c609889668497172428a861b0dee3c12098c56d0495038e1d283a906b637040a0891701c604c41bb8cdf05860494209854b0597189c48742c39bde0b2c48b8cdf0f76049420988ed0a960b0c3df413186b604c46e08141122e038c17b83090c4e243c38f87b9031621e2184c35b026237040a0891701c6384c17bc2f71099038e48b85df01c639da17bc2f711021c7c43b42f783161f72098c157024613b40ae8131023a04841ad82f70e56042476c82d9121e0b9c04b855885ef055c091835b05b2243c3ef82bf03ed038e114821f07f6162407142f1910223f448c42879176016c3d7424b86ca224a124c6e703b7171c47c824a8177076c124828703fa02ec16cc62b0c4e25fa05dc1610a3a05c428d8c9b045a02ea14ec16102e2326c67b81fe85131f6431287dc850f0e4c0db8e1503b6065c135c6270fb9092e370872509ed09261c981b703b60e4c124824b10ae2132125c627103909260c682058c4e22920ffc9071d3606a40d6827283b7076c1c981b683b7076c4c541c3819612240e140c5845a14cc43080c50429076e1c986710a3a07fc199884f03b605846968205045a326c195851b02e208e405dc4bd1d3602ec084423984360d547658a050e3a1b3c11c83a105720bda11cc3611251086e3148956840b081442741db866614741c981db045a215c46188bd08de18a446984e511ee0fc446686e9082a0f6422140c596860cac42e8863018a20e210ac861044a207a102c1970fbd07fe42781970fbe07f6247810e83f3251c45941f794ca03dc56041db83b6065c74441df8a3a31f4263853683b71ec40c6879a838f14746a685368387116c22c84c309f614da0d1c7930f09068623987e280670c240194025804a159a0c8c58f035617cc0d041898a5e19842a94115822a0b2a067c9b7019d05fe018870482ef00446dd410580160b2a054c5450a8e02a40ed405f8082017a07dc6410db60cd442a40f187da070a074c47f0b45037e2de8190815b353c64a40a9802208e2001c0a9000602b2026c0dd009a1c0205ac4cb0a0a198a055c6471a0a37f40e881cd0711017e010805e810b0e0c763407182c6049a026c04d01b9008e12580228093008c48581a2807f16bc12986b8804700a4667400597ea012462681df01d209445c28bf5004631440248c4d000a10840384023970a00fc0428023047e1aa2011cbf5000a008c01f8085016a2ea40f18049189a10840558bcb15c600a408080ad0d1a1a2435286b514a614fc71e40b58b0615cc2d981ab042a33fc728820519060682055c085009231340118bf5000a10845718029020202b434686a50a8617a458b80ab1752078c29e40ab8b06085414e4085809231345fa860b18ad012601180f1007e00c4193803f01e215ec0118031000a2b8c2188c4900562fd421080fb18ae16cc05a8c510aca037c5e58091015601dc34683e70a8601245d48739162e041c2298d65090a1262024c03103520124106858f1ca2021415384830ccd))))) (q (q (q (ReplayFast.packedGroup 6 0x146c439807b023a048477c4293977a30441498bf884eb01346d6896e849f093c13a82ca84ef142c27f848b086d06c613b81b105950b6e16d888912560dac49042db85b60d9c72b42db91520da444d42d992060422165c2cb12190b0e0068d68857f326c66c429d8a3a003467c428f8a3a00343184287850e0a220b3c16717fe301c3018c0882cf059c30686071819059e0b38c00851331a4305861118dd0a1e304861318d5092e17f81e28493094c5de412b8a3e076c09585f8838f11940e385e30e161852120cd2b01c908e675184aa84530df43374221933e08f2088c11109b1086e4c288a3044a25c210ac35b042a38046e04215842a370410d8221028237444c242218436085442687dd0316229210dc215043637040a08e130452189c6ec421b84360884114c627114d08863138de08437384c10ac35b1d4a37020ffc1ff16721f720ffc62909e9041608284d283cf3b0416641e383c607fc0f3894283c707fc52b81e314bd07fe53881e716e107f61478a6683ab0754685412d825a1dea0d0c47d034107e63ee86250fbd059e3008c02825b04bc2988167022e060416680c90aa2187c09641df898a1b420edc49f0f69074e234847910b1071e232846083130a840c440fb83c203ea053c245014d068e26d8ad882ef29e43ac4173888e0db20a3c00d0ce9050e0428f18826700340b7412d894a04b2098c347026504ae16885ba825307d42c9411b8a36363208ccdd51dba0982079c96d0a1d03163e18b93124e2b3a057c2db0482208a050c7cb01b21ffa00ac51b0029021e29183151a85020e0cd881e80b700341514059848a2f52026cacf181e109c5fe404b82860fca006c00d1349011e53880f7159d00561c185ec801f252c098400d801a016c062804b001e211a006c0c500b600340bd8968801b031402d889b001a016c023804d002a020c2ef822d11ee337c025851d0a720d7408c845f06e604fc2728e85018a016429580f31a5a0a743a8836d069e04a461e892f0b8e26443bf899a8107016c062800d0096011c00a822d027e1474026852b05ee05840798b431a5a19641b6834f010e05c2023c0151aea016c0628294802b031402d8533002a011c0bd81d2808f0034062805b008e02bc28e804d027e005c05085de808f0034062805b1289005609f851d00b601342958671023613943848e851a4a020c00a80470caa18dc31986d102d60f2c377411b801a0a240c5804d027e046c00680c500b602be31388b080ab122462f400d801a031428e805b009a01644d08055045a266423780af09ca23dc2ef84b1134e041c08c89b512b2166419c8c950252051a057c9ad0c5226d202ac0c500b6003409f851d009a14cc4da80af002e13ac29b83fd0c5239dc4d6400d818a016c0268055045a35d424783b7001a00bc6c9822d0a3a0cf44cc89ad136a25644d383d90b32127469685270256254202ac04d027e046c062805b00a9046e28e8d25002d031602d80c5036e046c18c40c580b6046c06281b702e5031608d81a3009a05dc0e3804b018a21a20b9c81f081621a205dc1610176325208dc11b031a068c116851d00b6013402c83550ce205cc0fc84e511ee3a146ba84bd0bbe12c408f845f020e04641ae889d03b61b6434c862711761e5c46581df09c235bc1fa85e7112e16b44468df9070608cc30c41f982e60634072417380b6046c338813f034608b428e804d0a5605840798b431a5a19641a7844706ba05c40b980870a721bbc20f81f8810f326c0438221005e146c0b08dd3024e02b42528ddf020e151c2a78cbf0b4630ca0b9cd7505b1046e0c6813f0346013408d8173045a147402c88dd117a16640fe88c30c5211bc46984e511ee12c44668119028e12e425d853483fb35d4072411b827e071c0d18b430a36326c02680f302c208b428e805b0a5619c41958d2d0cb20d740b8811b09ca14e40ff86ef013a07e67738272823704fc2238239138e276c4e9894113ca179c08d41c783462d0c02680f3045a016c6ba848f038e031c5ae86711a5a0d3c22381f9138e276c4a0846705722f8a0fcc1f917d2248c2f38efe83f30ae449141df91961e5c46082490e4d0036699800d0a16001c37641a38096068c135804b0fbe068e00781970632003c427400d9a66142c69b800d0dd905de6a481071b0505761198a94826b398c159404b80b619c2023c0470096326205dc171026a112200bc1610176005c1e640bb82c20f340bb8007002a0114056405b8cda016c4c7862700b619b44c6405b80b6050405d8981131602ee31380bb00b503ce0c2810703bd02ee0a08dbe816300bc6e6405b86b60ea4026805b0176262c05889808177016c1d285331a7602ec079815d1a5625bc11288d282bb352422f84ed1a4a34ac68c89c306c6275a079c6290177262c02dc627074a0ea402d835b009a18ac4bf80b18a3a14ac27285df122e02ec050c3fd1ced016e313835b06aa02c476c8d2b00b617244b980a10fb9038e15f85908163352422f8d3b016234ac4bf40b189da346428a80e30b923c143ee88a512f21c8c058844481c7129c02d40bb8e12127c04480831aee011c2ba404d809a038c05d8671036e0db46968968815f07e44da40558fd6062c459404d81c60e94336835b009a050405781fd063a14cc02a8db50612189c19c821480ab086c0fe80550672) (ReplayFast.packedGroup 6 0x2284276801103b2048410a866f06fa08d412782150596365408c40658a360774032801103b2022c090811d042a0b2c0368109046a013c10f8e7f00f609320eec0590a3607640458cf1083607640b6812102460854165807b087210ec65883d5049a1fec15e41d98a3610ac0ab806502de016404586f483770984127863b05e20e6a0dcc21501c104c610a85da80df085403781e1037638641a2813100b20ea40dc82cb015e16e432d85d71a6607743c441bb80de04c41d482150596031403783450262085402c83a90372078416588410fe206ec2a2869b057629c45cf81f5181506e60f088f50b5504c60f08215026216ac03e81b91bee17620dcc1e10262085465783648263078410a81b9026201bc0f082150d661be42df81088263078410a82ef05ed01be0f082150c7601ba054cc0717de099c564406f80de0854165826100de078410a828d0bb638e4054813103d23b540ec4131851a33aa054c2150bb638e403783ab04520eba037c51b06d20e9404581e1042a1c1c09882cb100a148c129824d19461d6c21d8439021201bc20083d503d20a6405443698a36022c0f082150e0e04c400682cb075a01ec1b481e9100a148c1268ca30b7e10ec21c810900de0f540ee87fb06f219ba1b4c07b03c208543838131042a0b2c291824d194610e42d54367919e08944f041b99e3606e20eec5450a8e08ec00881dc86cb098416543638212048408e8902866f0034339432186420cdc4a743618dba21ba1adc993132a119c4d1433d801a14bc3398272866b190436d88f284e709cc51842d38fc23b843f3402d970200b461842858ce6216a139c2e91419090e1748b8e81c72dc41748bea80f708544bd80590a460f1c03d8d010b720b2c071824280f708544bd8059059601ec29183c7048608544bd80590a460f1c03d82cb01c71e7c389827305090296006858680f708542dc85d70af2158432d86ad04a6016421082cb001a19bc29785231dba328c3fd808d012e355c03d84a70a4a1bbc2618657190e01ac07387bb066a095c071802b014a329c1e040e3971218245c5407b842a01642dc85d71dba094c32d852302e21fec44783a5001a19bc356828d0596022c6e98cef05a601ec07187ba866b0cd455282d7154d0cd617482e115a10b4e76e80110a5e16e40ee8eb50cae02643dd882504ae27d416989f28537143c18a852f0be9099650689f904ae2892129c059042a148c129897b059602bc32d829b02e1094e10a897b00b21ab42bd879f0bae16d42db82150596284429182651c46094c1228273153d0c6642d8eeb10210a6e775885a84e70bac1718272850b20cc2fd42658a46096616889ce84a71d04287859b19421c4a0d9c5fd10bd05de1738177048e094c3e04059842a016419a82ca82ef20bc55a412987da04a209bc28505cd016610a81310b7a3b6409b8c6304b230fc1d18c0f18ba016410c8217036504de1d481311db208541328177079204dc14d82e3182905de1d482151db20b2c1738265042a3b6416582eb02ed0a6e175813684cb04c476c8215059608dc14d8265050b0b5c5ed8ad3048a2f02132c131042a3c1c63b823707523b640068ca3038208ec04b8265050a3a9c345806118d61e8c3048c66850b0034337800d0a5e17cc32b849700c228e42cd4265842a04c463b823b012e07047838e7f074a0ea40068285021a3ad4414826509250a6e09882151e0e05b463b843507523b641658a2f145a0b9c1948eed0cae30f2142c831053509962f9866e84b30bac16b8b4b046e308a02cc2150596185c02c41b384162bd45478c71176203f41f682850251016602c8af482ef1c44595413796760b5c59f413184b2085419e8d3f042a096419e87c5063204dc76c82150f8a0c6409882150f8a0ddc16581b30ff6328c00682e905e60cb4775816b02da09942ab86210e32048c37e823b0f0e025c084817702190cb66f5880084cb08543e28ca305a20b2c775816b02da155c310850f0476374c1a2813d942e27da098c51b042a022c1658343039216847648cad186a0994089802f0262381c7778dd30279099617482f3065a099454d432d85d20bcc59f4319842a0dd469f42c989f214040b841d58b3620b44f741378a36096410a833d0ff61f1476c808b001a0b2c19683a90cde07cc18c8019026e0b240ea8234863314bc10a8ca305a231fc2cd82eb06322c6a19eced90673085412682ca866b172c2e48974865b085476c80c505950c6610a82cb06132c8412f880084b3085476c82cb057a0964184431793fa1bfc4f643099db2085416583a91725096610a82cb1db2096412b826505c22f6a12cc5dd05c2096455f42bd8f7621f441a882105c22a9a139ce2717ad090e121848c80c30184139846908d61fda139c0610fea11f44e441af8a36326c67b8e9a835709cc165408b86121d8c18b87710a220d5c0d783190ebe067415e82b90e7606543a381ab06c20e84366808b09ba1d940cd87431a46048c3158766857b0ae41b486cb057906be18b819d0e76066c3a185a9035d0c66199876c835f06543a341ab8eea1d8431c81ab035e0e1409d831a862f0c243b18769053a0c5c3a586270e9d0c5e205876c86170b8c1708b228613156c2a682150bae085416581ad0352093217bcdd505950bc628d81ad1b710bbe70c824e843f089c783821e80f7)) (q (ReplayFast.packedGroup 6 0x11d4231846d0fde1e9406c8d8303361e4206ac215001a00b401b80b781aa02dc16940d588e605a205bc0b702163bec0d040b7933a3bec0854037806e02dc10a800d12c102de01b845f001a0ecc06a88a2806f117c10a8469021a032c01b83b312b900de234845f01ce0282016c0b7005a085407a813508be022c07f84170a4610dc75d81e50fc20ecc01b817102c2057623e84790f4900de2918417006e361408f82bb02ba0ed422b41e5882e246c6e040ff8bc2117c07f8ebb034103fe22f85c5076603fc23e88c303ca231207fc45f1be603646c1819b1c2103d609a8215016e00b419b845f001a0bc41e08df301b21fdc07f80f485e3085422f802d001a0bc44d88627135d0bc620b828d01b2058478b428d876607a600688a2826b02dc22f847308ee11bc21085e11c6615e40068215026a26543f384e301aa26bc314836683cb0d543218f010e4633cc3288e6701aa1f52050c89f01aa1f5a016c0b7005a028209ac5c5001a0ecc0f282f1026a0ee406a88d883cb003446d80d5101504d61d9800d06aa145c3918cf30ca20d7c3ed8d09114502862d983910be900b605b85b30bea154432480b70b6617d400682150ce6117c137802d05560434155855103ba0e041668d83102e216a016c0b70b66085413d826d026a00b40ee81e508fa11a405086270ff90776006810b0766033c23e84690f5100b613680b70b6604d42fa858f0b1a160c2c5800d042a19cc210845f04de031c08081dd021e13bc26383e7042a01fc1ff86e306a605cc0f4802c83bb030c045840908220f1403f807d12060d4c252833d03ba10ba05bc215028e02da0f2c00d036a11ac3ed41b5801a25da085c10b134611ac3f3410b88fa11a43f240cf879211ac1de40b78be616cc22f826f001a085405b8549068606d4067806100fe01f41a98318816f17cc045800d042a0a3411482ab020202dc0f2845f02160f24235810d0779042e22f847d08d21f94085807d10a107964578469115502de10a85f301160a3408082290556005422f800d076607941e4889508d60c7c1de80b7021601f403f834a83cb117c23e84690f52042c03e819b10310406006835b0766003408083c908ce22e2080c47908d222d205bc5f30b6609b4137808b001a2fac56e8bc7020202440f28561068615e40678c3107ce02da0f2cb8100522fac00a8229032207941558ba7162a05243448ccc836b0d0c0da80ce8793003446483b313450f0600688bf076626721dec00d0f5a0ecc3f3406380c61f644568193135107fe0ff80a48777072415843b9801a20221dbc3050561015e54a80568767065400683af881626121d6c33f08750e9e0a08170817702ec0844289842a01541d742879dea10ea0b3c167050e183c14443a595aa0b8c54f42ef966e0b8c5ee423f847e0bba165c23f079105760ae82ca823308fc08c43a19bca0b2a10ac21505950e6e11f897a84a7094c1654397847e33d21c9c23f0fe10e1611f87fa86fb08fc7834237847e08da0e0c23f03810dee11f8e24865308fc1944099847e02621bcc23f0eb50dde11f8edc86e708fc73f4371847e1b4a1b7c67b05950db611f864c86d708fc1e94369847e38321b2c23f1cd10d7611f8dda86b308fc65143498ba20b2a137c26f05950d1611f8cb484db09b4165426984d20b2a119c233059506f611f81bc846b08fc11a423b847e08ea13cc27905950d0e2e982ca84e309c4165433b847e0d7210dc529096e0b2a096c1a3025907d61c18d40825b07d40964055869237042908cf9047e245c02a821b0c4e374210dc827109d015611f80550435038611f80e08037085400d837b111d0bbe73782ee85ef0854165832d16450bc63218986857f146c15f42bb8a363aca060c51b018104b628d812c8157146c05540ad8a3602b2146c51b122501b628d806c84a7146c2af42398a361b7a116c51b0e4108a628d85ec843f146c6fc41a78a36069a05fc51b017d07d628d8eae83bb146c69b41d98a360e9a02bc51b00ad071e28d8e9a8387146c66c41bb8a36167a0d1c51b1b11050628d8cf081bf146c68340b38a363412037c51b0d39019628d8c8a803b146c00e405582de0f4c06f404b82820a3c025896f0c560a3c4ba804b80ca0a740a0800d045a0a3c7718533042a0b2c2e5846f00de0eec0dd86d9009618942cc81a307b208942ed80551199012e0068065042a0b2c2e5806f03761b641dd846f028208b41478ee3002202cc435804b13ba12242ed8c5e80970eec26d846f042a0b2c2e5804b0a2502ce00681bb0dce1c541dd846f042a0b2c2e58141001a08b41478ee30166176c02a89da83771bcc11c40b382820034116828f1dc6085416585db06b2311a037c06508de085416585cb053a0a3c0a0800d00de279c46885db13ca190c05989d509120d6462540b388de085416585cb038e0f641b880b30b3a255449b88fb06863982037c065053a0504299806f044a2352037c59908de085416585cb053a0504299862d044a234c321833b038e17842f288c70386222a032c29d045a0a3c0a0853300ca27044b78225116d0196116828f00ca18ac4de4065853a08b4032862b117901962998225045a1b02008c06506920042032c06500de23b2032c62700de23ba008c51b042a076408e8121011601940088c8b1b8a176c10a81bb0595004603283ab075e) (q (ReplayFast.packedGroup 6 0xf7424c83e10576361a03ac26d006601f40888215012a00ec04580d302a601d408e8121120607fa04ac07d042a0d3c05a807d04de0854068403380fa0854063835304de02d406380330df201f401d814b02a608540298343069200b404a83370862022c1a6811b04a617d4251863501bd046e10a85f107ba07ec1d880d4821728341e78a3681bf14b43864095885a022c29788850bde02cc251859a806701f401d8153005a014c1a4834301160854153858f04a60254251852d089e00cc1a640c7816a00b403e803b00a60d241a1826f0116003410a8ae504460a9c2c782a904a6128c0638153029619d40c381910cce14b422784d90c3e042a063c07d042a0d3a011c09100461a3434486a50d6a294c29f822e816b014c10a8343069200ec03e8147016a00b413680df018e044467040c780a60d0c1a4802d042a00ec03e8147016a037c13680c7069e0d4c10982af07020362063c26f042a014c03e814706860d2401d80b5005a037c136814f02a6031c1a380d30b4a01d42c481e301a903a651482e11419037e2c180e90be9031e03e8215069a084c029814706860d2401d80b502a609b415882af00ea0e3205ac08b0a5e0054670834d069e054c0a589090c4602d40dd8584805b032c063802d04de307a065c215028d031e01d811300fa014c1a4834304da022c10a852302d60b447758ce10f1e15443108111062a02560a3866680fb014c01d802d04de085404a833700fa216a04ac05300760d0c1378215028e022c00a8ce110b501f60b582d11dd633843108095066e09cc03e80d6812b003431e403b842a051c01d407d88661c5a01dc05306920d0c136826f011604bc219842d0076033c408807d0aa2128c31080951bba0a6a04ac2ff002a0bf4499407d80a604bc2198431042a09bc136803b019e12d4408808b001a094c347858b0b1e160c2f8858d055a01f429880c709320b34180809506a6037c03c84d9094a046a04ac08b014101f616684b5001a0c0403e809506a6032c572409582b2041c3ce809502e101f606f815500f9037e006835309e21014572407d844601f201dc26f019e014c097842d086610c4136826f042a037c2a884a30c42187c3318811022204d415782b3009e1a6c1a78211007639c43d5850e826b0e342988e7a81bf014c136826f01160854129881102221a3c06f82ae825f00b41378b8f05e62d1a088c2ff05fa0aba06fc1cd0699035e1218c3681a70edc15940ab820e0acc15883bb01560e32068cae506a5032e08382a28157037c055866280a70854137802d0196014c0a38c1e817b0cdc60f407d8df20352029c0d300a633542db807d019609bc0068215017a125c34580d701a2051c0458141019d02f610a8053019609bc0a385730722137c0458363019d014e065826f0116003410a805301a619d442d8d2b019e054c0a78eab0446072c1768109017a0502069c0d301b30854040c0d9113620540cd81e880a701f4065826d04de085404082b30562014c088814710b50446182834a80a701f4136808105620acc0658215022208241c8800d066e1974297838300a63974281811782121a2a088c26f042a216c18281108103032c137800d042a020433a80ce81ab21b41d988e681030204065826f042a035206cc00d0766365c42340d5801a19d41a9885a8103022c006811d0242240c15d849680fb0e44065826d04de003410a85b31c6633542bc807d1b660aac06a84531bd2041c2fa80d91be20204088c00d0cea0d3442d40818c720c6a03ec3910196034c136826f001a085403e810b0be6124c24b80810cbe0ab4084807f1cb9020642d834d069e0204084410b84de0854007c337001d033e18580ce80fb032c069826f042a042c03e8147061501f62d983911d8200340b5807d050a17d4324852d0896166c377872d021207fa085c5b307223b04085807d066e17d43248a29144e112c2cd407d82d60e44006852f0c7217cc2498497006e0424167802f00fa101409384a50221042e0a380cf819e2de2007c00f071a03fe5c382e118390356779849a8197079c016826d04de085476083911dd632846a28dbd01fe051c0fa881105fe0ab415785b30bea032c22980d481ff0e0c17e8337102103d65c382f316890366157875d1c65034e0698ec11cb20b3206acaed180a03f42c840d3842a051c06a802d04de0362066ce59069e216a03ac0cd01a6022c0978e590282045c0ad815900ea046a06cc0d9018e003424b8c1e81ab08541378d351b0606141c3800d069e0a12067c2f3167901d603a834c8143058407f40378a42139c483402d801a0854016803701aa028407a810b019e01841e0800d08be320406c8d83032e06ca067c10b01ea03541d98037005a117c006821508f611ac09a80cf1df622e209ac8990369042e07a8037001a1f6a07ac0d5006e085407a819d03ba03d401b800d00c203d406a8037011611a4291816103361e5407fcd8301a603341d340f5805a117c07a80d908b2220c22d40f5814203541d98037005a057477d847d0f4d028606a83b3006e00b422f808b01ea03fc23a80a11926115464080d709f6142c0cd8785185e05c2050c0ff08c611d406a83b308be028207fc0f5084200dc016845f001a085423b83bd1902018207ac0d5006e003407a80ff08e225aa07fc03701aa00343ed80f58766) (ReplayFast.packedGroup 6 0x3b242e14033811602c40a880328223003c0d5410f810e2042064c00d01920d3a043c147010e08541d480bd057a02f40878214810f051c10a83a9017a0444043835901f70b4408a8eeb0c42166c07d82e90279045607f81f305d60c2458d4111828e02f410a8075021f0df419f80590217148c143410184820ecc14a40ff85e60cb2076c67d03550176010805c818300ac2b584270e050056010801480c31f0c060806115ea042c12e8af715c60d743a98a9315d20cfc08080ff05162bac1a285490aee38fc5788ad505ae2b7402d820b1492069455840c184be096c1228c5517aa030401a8f1101a1030612f825b18aa0cfc631824517aa0d1407685490aee38fc6388c2305ae30fc02d820b151e03045d8410b8c0a2bd207fc03501fd0406076837301ff3c441d240cf801a19cc06740fb862e075207cc6d50df503d608480ef018d037e28e800d0a5605d4283850d01e605e406f40f384e2277c03540df801a14740ba8163026606dc093800d01bd03a60d481ad0361025604a850e81c725840c9889a81bf35d428c8c9d09ca1bc410d40d98a8e08ea06bc35901e5035606a832f06660c7c47240d5864223cc19288e281a7096419440d198460b8c5a540cd97860b8c59640cb86ae213a064cd2d0545031e13587de818303dc15b8128817f0ce405ec3a900f5012e336804a817737140b28234816f05e40de40b582de37140178064816715ec01a81bc815708d404d82c2814f099c51e40a5812e0e5a050cf1d00e5015602a8214812b18844b64087859609a203cc37b042901d612681aa80e73754138406b84c209e2013c08b02c2009c6e980ac80d3093c1b58dd480c32bd41238abc80b7085c1c9405782d604ec72c81811b8601cc2cd405381f60cd2023c13b022900ee1868f0880530fa42b28350802b03e4051400f842a051c137800f002a033a007c0150052003c137821505a2032c01d804705fa1a3c1c58dcf0aa2187c3108ec1010e198a023c03b01ea011c69d834f0602060a023c03b00a20c0c0238170807714340b181611bba1e3c181803a808f13f401dc66505b603d2016c68f0c39005e5b882e117b9005601d80cb002e338400a8029001e09bc0458215029e054c016812d00a20e2407f402d801e0854016403b802a085414a803b008e066c006862b130d011e315884e80772124006819b12f900de3158964802f005c00a8215052a02940ce8590805b00ec0238590804703dc5384017802a05b40b5802904de003410a8675004604740898353002e043c60f807f010237cc1ad80530149005e252826f042a003433a80e9197e00a400b80d9198234b405d80c90661008e00a8215001a19d40b5802904de1ca40878109002e00b47608eeb01d2008c0908353010204ec0648c7d09260c1c182807907ee289c1708a0a8047022c09383470182035200ac02904da09bc045800d042a048c092811f0cea0d3c1a9805b00c2005402b803700d2005c011807505fa307a01bc52f023e04940b5800d1d8200dc2498eeb00ea307a02bc0bf00ad00560458215024600a41a7805b00c20d4c0068675023e0494007826f071e01ac0118ec11dd6022c030811f024a05b40b5800d01d200dc4838075098a02f400a8493017e0422011c1e1042a003433a802904da09bc045842100d2005c03a810f171e30145768bd1042207ac011406b811608540918029069e016c030800d0cea047c092816d02d609bc26384d10602241c034801700ea02f2030c13b035d016e014821502460d3c0068675023e0494007826f0116016c696813b18fa325411c82fd02be01ac05e80b700c212b402982c506fe304202dc21500b501f6298852f10ea0e3c51a40758116117c08080bf0219014e0cd81d2806704840a08451034d00a6007826f042a00a401940498c3e3baa019c215001a19d4007826f0076038a014c00d0cea00a4408816b10b6038c1398eeb0c421bbc2a88ec10256076c216865301ae3b141cf835a80531484006867500520f1c42d4029895a3b02011c0290045005e2188421001e09b41378215002e00b4019803b852a0ae417d403396e22b3c5de804917f900b60f08353069a00b45b882f305c22cdc5ee814f049500b61608294802f10cc218801709821bf200bc49f042a10cc218800f04de005c0f0835309d212bc327814f03c5005e2188215002e29641a94017886610c425a811f093e129c10a842d086610c41a1842104da09bc04581230b360d3c37e84c3098a131c00b80b303a2214c3308595043a00b41e78b61155e2e545aa829114ad005e21884330dfa131c26284ad042a048c1a784a7001a0d24210800f04da09bc04586490aa214243108653002a088c1828c7d054621946818017079e00b65228bfd179e31940538aea802f2e543138490802b048c108831b071e06bc00b400f84da09bc045800d042a014c2108343069200ec03e802d086210cc216800f005e053c396816b0066049c2538147069e0d4c116801503c2042c2cd86490aa20a8c6818c8d015500ce10a8147007601f4007814f04de044c10a80cd01b1003e029802d0862025452c807d007602540a98033016a014c016842d086610c4136826f0116003410a8075023a04840508f2505b2031c12984a301a2126420784cf0b36191400740d1824204746b982bb152a0502063c08b001a)))) (q (q (ReplayFast.packedGroup 6 0x244018803f0b9e01840078581013a01346078c7118c6184c0158c6d0146041c344822b16310136048800f013a16bc03e801a8007109c001401b813a2ff4060862b003500a603d8091006200fc38285610b9e01840078581013a01346078c7118c602140158029014631b434686890daa01dc1f381f9077d01de75480db17622c640f78148809b01ec048803f0b9e00c4030800f013a16bc043804d17fa00ac06080771949021e03d809d0b0200c4030800f007e173c07e807d8006109c02a4003801e0274001868d0d261b5433c807d00a9021607e8c0e80fb16bc2b4407b80620184007858100e3002404e807080ef1a3431580f8807f00c4030800f0b02002404e803f00e32f4c5ea860f177900fe018803f00c30c9c00b403f841a02740308b9f0b02302c2bf809103c200340078c0f010e158c01f860d1622301408384531bd2126421083e707fa01dc5fe4061842e01840f08581013a091410a800f00e209f41cf807b0c1e184c63680fd058e1afc0a48b19020e1f4a03dc27d048a003c048809d18e216bc3a64071848a003c1068581013a2ebc3078bb080c3002404e8beb178e091400781ab187e160402b4059813a2a7c1758adc806f027407e8add02062924019c21702fd005e004809d00c2303c1248ace8013005c01980371a7601c40048215013a0162038c0171b6a00de01b807100660ecc00482150c4e066c076881c80e30a340194059888e0d3c5f58399185900de01983b3114e00344c380330336005c69d884e8067005c0048215006600dc4a88db512b100de004821504c500ce01b8323027e0bd40048269001e085404e834f0066026202bc60f187500de0048215006e211c00482151a56257a01bc009042a00da00bcdc1001209a410a809d002e0a8402b808500b2048c1a781730066029a02cc009042a09a404e81df0cc619141668773069e0b5202bc009042a005c038829f04d200cc07a821d00b1005e290849f001209a410a807d00f60e2c1c7816100ae005c067407b8a42127c0c4807b0012003c04e8087811e31cc6388605181501f6298852f071d01ee0048215013a01f400482690066127c10a805901520bf403d838f00ae033a03dc00904d200cc10a821d01520d1c290849f013a06240a180970212032202ccd2b06a5006e01586fb194e028a00cc09b01a5005e6e180950442143c3228d3c80230a541d980e480130cec02c81310cb6148c1bb8019012e01ec0b880091ba61ca400880ef0b21002600b80590cb604c4291837700123c3404e849f04ca0e6c06b401780b20ddc03d8131111e0e8c04e808b04520e142bc85730ac2006c0048f0d012e02342108017010e2e445c38aaf171a2bf40be88a501fa16647214087813a095c621407b80f60166043816d015a02ac02c40ad813a0312043c087067e042c7508dc0810f0b246de809d05ee03fc171831710f6021c2908dc081570d641d640a98a420d3c0918418814f003c04e809997d630ec3078c3e80e3022c04e826905420a7c1198071023e04940e38123015a0e3404c85a1014d0266045800d06a602c41514071801e0a8414f82690a4202641c680a905fa0274038808f18420b7c5c840a9813a168420c80a780a63b1204cc09d1b060e0440b8810811f3c9c60786010c1e304203fc60f184101e601a81be80e32d2c5a68601169101a60b7807102e9019e57a860f15e10156631860f18c1012e04e80d08087010c04e8069037201aa021c055013a01a4021821700d5010e0f08055017a02740348215075601e41b2820d014e09ec14f82a10156012c033807f01ce03a40b38099015202dc5658b0d173a30340478043052e1ac434b80b9087a02d424940ab813a0eac05e80a705420dd414f805500f2083410a836500d2095404c80a902de338405580bb016f180405b8bf281772c345658bdb01d61f4417c8b9c816f099c15a40ab813a085404c85c9161a2b2c5ce8bdb01d60be43e640998132097c12e860f15bd0266055825b013102ae579860915dd029e10a80bd038201e604e806900d5015604e806900d6015410a8373013a05ba02ac09d00aa02f404e8215075601e41bc810880f302dc077809d042a01a4053878d02ae0df403c40a784aa051405380aa816f085405e809d06f20eaa053c145014e02fc12d8a46814f097405340ab83fa290203cc079013a0eac05e822703e202ac14f80ef0f6502ae10a809d047d01e610a809d00f215dc10780b680f302f404e83ab0532085405d80bd013a0eac14c8215015602f4034807902ce02f404e83ab01f6085414c836d00f2045a07dc379042902fe536814517cd02f604e8069049d02665f88c4f0c12314a034c09d026208540b78dc50a46141c280850d013201a204ec101028e0ea410a816d017a0cfc3cf8035046e02741b48da500b102f60a38215017e0ea415e80bd028d02fe0a383a9042a02fc1ac807b01f504060a383a900f6016410a8101028e0ea408a821482030cfc0854083801a39cc1d9808311b10256168809481db34ac08040d390e208f2058c21f1239027609b817705ae0b9a043c35901a500ce019808710b500ce087816d001e0854043808b001a33840248eeb05a2188413980331a5606ac0768057038e07641518edb080500ce0878eeb0c420b440248ce102da05ac04382730a1e04446e1809d0066) (ReplayFast.packedGroup 6 0x13200ac0f50006012c00a8031013e3c7a00bc05b000f001c07a80030026012a00ac039014a0052009c3790055001e00380f50026013c03983f900a5004e07a804b012e001c04580030282014a003c0070052022c012806680131894023400783ee031c07a8003000e004c64d80090186005c01680190045005e0148ecd00cd002607a804f06260024063807303ed002607a804f062600a400980070002022c48180510012002e695806680130c4c0208a7517c22e8c0f6801f00d100061618009002a002c28e80710116000c0178065008a005c00d800100ed006e038843104ee0a3c0444017821a14dc275808880170b0c0048165053a005c005801b051e01da00dc01d018e03bc06e85e91a3a01da005c00900061524775807100b6002a00bc51d001200540388007002e00062bc8000802f022c161801702c6001c02180090a0e147428680030a76031c00e852b007a03bc14f85e9002a16e4019866b003500ce715801a80130024382800900e214742be80019cee000200bc165000600cc00480b3037a036400b4077802a3b3c00e401f803e0d82039c01f01a901c600f81b680df007c0714053803e014a031c01f00c501ae00f896880d3007c09c4051803e0142033c01f0529018600f896280bf007c4ad405d803e258202dc01f06a5016600f889a80af007c4b24055803e0d3a026c01f11ad001600f86730009012602480ca809700b4004801c8093066c1ab8986808f007c4af4043803e0b6406f4041803e21fa01fc01f069900060008068807b0004079403b80021aca01cc001047d00de00082be806b0004188403380020462018c001074100b600080a0805700041b7402980020e52012c0010385008e0008cda804300040ba401f8002085400f8001042a010c128401f81c2010c144401d800201ca002c0010009006e0218670802f00041274015800201aa008c0010991003e0218674801b00041ce400b80020b72004c00102f1000e0b78001807e000410a801700520182000c33b00020044004809d000629845e38abd05d60ba416b8b2d16c22f0c670811308ba0bd463f81e1177a051407b839f0016007434286a10d8e067c1a0817b00b5002e0248ce100120274186830f03922f3463e800c800700040078011013a000c53d8a49151e0bac17482d7012216bc5268a5714e611740f08a7101fa0e7c35b827b04fe09f4542803b14bd000e0008003001e0274005801b0122008407b80a30d1a1a2434186b5002a007607b82d1007e02741758597028a0174364803d00822c045078b25006a05b4089806f18fe32f200dc00b013a2b7402c8acf1562165c6708103073e010413e82f50389002e04e800b15ba0b5c56a400b801e0274048802101ee028c34686890d061ad4005801597d62e9c2aa8c3e801703dc04e859705ae05145d0804100b9000e0078001013a002c00a85af00062b7402c8acf073e080c16b816d0206024c56a83c71526338422e80490c420a940e486651b6a0b6c57440158002027461f82eb05ae2d2c6118ce102261174024830d18fe07246da8c5d001b199416d400b80020274408885b19c20c346da800c80070084048803f0006053472d40038b5e024400080090116027413d8003144a288c5f580f705d60b5c00d8b3717ba1bac01c85cf02263bac024803b039e074463f801d0aae0a4c2cd8665083a17fa001c27b000202740018283050209fc34686c500163c2401d82f5185a36d41cf8203028a016c1a0400b813a002c58a82d71625002e04e800b184a1e8403f400b813a0b5c62087a100ad000e0488014800300fc005879f002e00fc00580790f3e027400085cf0416007c008809d00060044004809d00462ef45388031181d008e008809d00462a343078a8e80470784004809d0042008c5ea8c7117620244020857f04fa3162011c021001202743078bd300662eba000c03f001601e43cf809d0046000402a8bfc8047002c01f879f00f2027400fc067159d0006008809d0002000e07e80228003002c01f879f00f201c40488011013a00045388c0f0402302a000c00b007e1e7c03c8071012200ac05186890d6a1a3434186d5006a004404e80030b622a3c6388c7507da00941038001094e012c09f8127010211346f7400b807e0c740088009013a0cec007800d02c2351c6a989e9003e00b402382750a9231f40c080370f1e0bf40eb800b020a06fc0f0804b17aa298455e8bcf01e22f4a025c00f002202740258067001e004404e80910056028c346868300062a3c6388bb107da017a025ca87175a2bac6318021006715540488744803f00fc19d800d1a8e354c4f48161001e002404e80cd00960e9417785af012203f401981bf0432001c00f834d0146224434686890d26393c36a86b50cf215542b48bac8067003c025809d074a002402680cc801b016c006803280b7189c0768082806703b44324031812200843a28230805304c41e18dc0802300a404e8011006216045678061001e019a008c0290022027456e82e9155d004603d8029013a01dc02d807d0066173c2a483a506a6055401684b3002101f6014807b013a2a7c1798aae807f002404e803e80b7002404e805a80f7002404e814f00ee0d4c02dc21500b602ba03bc009013a085c01fc0af022100a60048029022200a4004809d015d00a601480e700f6)) (q (ReplayFast.packedGroup 3 0x40d48003000a068c696805502c2008429082c3001e0034033400180020014195801100620b941b880748003000401a8c9509aa001c22b400582c20084290800500cd001e00980f48003058416180110f060002002c007000605840d481a3058601240024007802200540d6800700e900560b082c3000a000c0d18048802705840108521000600bc0838026800f15342ad85d48003001c0018001001e0034009812300cd004e003800d0116014c5f58add01fa031c033803700d5001e003803b00b5001e003803f0096005407a8003002636d200ac0f50002022c0018017023a0484091804b012e005403680630c52) (q (ReplayFast.packedGroup 2 0x22000c00b03320002005ce15001601c4003400b9c2a002c0ce80570a66002c0ce806f103618ac02340018002063c02c400b80160004120400b80e2001c0ca800a800f003402e8007032e212a003c0071146206c2c3400d8002228c003c3af00b900160cb818d0002081400088a68007123c0634001818e) (ReplayFast.packedGroup 0 0x4002800a8003000400380570016018414e8059044a017c0c580030bbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19681 : (runProg 6 (evenMask 217) (s19681,get4 s19681 0) p19681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h29 h56 h58 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s19681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4889,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z6306,Z1005,Z1005⟩,⟨Z1879,(R Z7674 u88 88),Z1879,Z1879⟩,(R u56 Z2841 56)⟩,⟨⟨Z187,(R Z5219 u124 124),Z187,Z187⟩,⟨Z1151,(R Z6855 u64 64),Z1151,Z1151⟩,Z2077,Z3352⟩,⟨⟨Z369,(R Z5451 u124 124),Z369,Z369⟩,⟨Z1389,(R Z7094 u64 64),Z1389,Z1389⟩,(R u109 Z2321 109),Z3774⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5741 u29 29) u93 93) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1615,(R Z7452 u64 64),Z1615,Z1615⟩,(R u49 Z2588 49),Z4706⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4940,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),(R Z6478 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,(R Z7726 u64 64),Z1943,Z1943⟩,(R u113 Z2937 113)⟩,⟨⟨Z263,(R (R Z5262 u29 29) u93 93),Z263,Z263⟩,⟨Z1189,(R Z6933 u70 70),Z1189,Z1189⟩,(R u109 (R u107 Z2139 107) 109),Z3472⟩,⟨⟨(R u78 Z496 78),(R (R Z5532 u29 29) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1415 26),Z7198,(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u109 (R u78 Z2362 78) 109),Z3868⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z5766 u126 126),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R Z1647 u64 64),(R Z7521 u64 64),(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2670,(R (R Z4773 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4999 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,(R Z6722 u70 70),Z1096,Z1096⟩,⟨Z2017,(R Z7767 u64 64),Z2017,Z2017⟩,(R Z3077 u64 64)⟩,⟨⟨Z331,(R Z5289 u124 124),Z331,Z331⟩,⟨(R u56 Z1219 56),(R (R Z6972 u70 70) u88 88),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u107 Z2227 107),Z3546⟩,⟨⟨Z573,(R (R Z5584 u124 124) u126 126),Z573,Z573⟩,⟨Z1438,(R Z7256 u64 64),Z1438,Z1438⟩,(R u49 Z2495 49),(R Z4038 u124 124)⟩,⟨⟨(R Z934 u90 90),(R Z5804 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1756,Z7584,Z1756,Z1756⟩,(R u113 Z2725 113),(R Z4811 u126 126)⟩⟩,⟨⟨⟨Z166,(R Z5034 u126 126),Z166,Z166⟩,⟨Z1112,(R Z6817 u64 64),Z1112,Z1112⟩,⟨Z2050,(R Z7826 u64 64),Z2050,Z2050⟩,Z3252⟩,⟨⟨Z350,(R (R Z5316 u29 29) u93 93),Z350,Z350⟩,⟨(R u58 (R u26 Z1316 26) 58),(R Z7005 u70 70),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,(R u43 Z2251 43),Z3672⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5712 u29 29) u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1577,(R Z7422 u64 64),Z1577,Z1577⟩,Z2522,(R (R Z4470 u29 29) u93 93)⟩,⟨⟨Z989,(R Z5854 u124 124),Z989,Z989⟩,⟨(R u107 Z1827 107),(R Z7644 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2787,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4896 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,Z6336,Z1009,Z1009⟩,⟨Z1884,(R Z7679 u88 88),Z1884,Z1884⟩,(R u56 Z2847 56)⟩,⟨⟨Z192,(R (R Z5224 u29 29) u93 93),Z192,Z192⟩,⟨Z1155,Z6874,Z1155,Z1155⟩,Z2084,Z3372⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z5457 u29 29) u93 93),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1394,(R Z7109 u88 88),Z1394,Z1394⟩,(R u109 Z2325 109),Z3825⟩,⟨⟨Z776,(R (R Z5746 u29 29) u93 93),Z776,Z776⟩,⟨(R Z1619 u93 93),Z7469,(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u113 Z2605 113),Z4736⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4950 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R Z6532 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1964,Z7737,Z1964,Z1964⟩,(R u58 (R u26 Z2962 26) 58)⟩,⟨⟨(R Z271 u14 14),(R (R Z5267 u29 29) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1193,(R Z6937 u70 70),Z1193,Z1193⟩,(R u58 Z2175 58),Z3496⟩,⟨⟨Z512,(R (R (R Z5540 u29 29) u93 93) u126 126),Z512,Z512⟩,⟨Z1419,Z7217,Z1419,Z1419⟩,(R u45 (R u43 Z2394 43) 45),Z3877⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1664,(R Z7538 u64 64),Z1664,Z1664⟩,(R Z2678 u124 124),Z4777⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5006 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1100,(R (R Z6730 u64 64) u70 70),Z1100,Z1100⟩,⟨Z2023,(R Z7781 u64 64),Z2023,Z2023⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨Z335,Z5293,Z335,Z335⟩,⟨Z1296,(R (R Z6977 u70 70) u88 88),Z1296,Z1296⟩,(R u107 Z2232 107),Z3613⟩,⟨⟨Z593,(R (R Z5658 u29 29) u93 93),Z593,Z593⟩,⟨Z1456,(R Z7286 u64 64),Z1456,Z1456⟩,(R u113 Z2508 113),Z4232⟩,⟨⟨Z967,Z5818,Z967,Z967⟩,⟨Z1772,Z7601,Z1772,Z1772⟩,(R u56 Z2749 56),(R Z4823 u124 124)⟩⟩,⟨⟨⟨Z174,(R (R Z5054 u124 124) u126 126),Z174,Z174⟩,⟨Z1126,(R Z6821 u88 88),Z1126,Z1126⟩,⟨(R u56 Z2057 56),Z7834,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3262⟩,⟨⟨Z354,(R (R Z5367 u29 29) u93 93),Z354,Z354⟩,⟨(R u58 (R u26 Z1322 26) 58),(R (R Z7015 u64 64) u70 70),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,(R u107 Z2272 107),Z3683⟩,⟨⟨(R u109 Z659 109),(R (R Z5719 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1581,(R Z7426 u88 88),Z1581,Z1581⟩,(R u58 (R u49 Z2527 49) 58),(R (R Z4534 u29 29) u93 93)⟩,⟨⟨Z993,(R Z5862 u126 126),Z993,Z993⟩,⟨Z1849,(R Z7649 u88 88),Z1849,Z1849⟩,Z2807,(R Z4865 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4921,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z6448 u64 64),Z1023,Z1023⟩,⟨Z1888,(R (R Z7686 u64 64) u88 88),Z1888,Z1888⟩,(R u56 Z2856 56)⟩,⟨⟨(R u1 Z200 1),(R (R Z5247 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1161,(R (R Z6889 u70 70) u88 88),Z1161,Z1161⟩,Z2093,Z3378⟩,⟨⟨(R u65 Z434 65),(R (R Z5463 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R (R Z7117 u64 64) u88 88),Z1403,Z1403⟩,(R u45 Z2332 45),Z3831⟩,⟨⟨(R u16 Z785 16),Z5753,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1624 u93 93),(R Z7482 u64 64),(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u113 Z2616 113),Z4742⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4963 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1067 u29 29),(R Z6568 u64 64),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1981,(R Z7753 u64 64),Z1981,Z1981⟩,(R u43 Z3018 43)⟩,⟨⟨Z309,(R Z5274 u124 124),Z309,Z309⟩,⟨(R Z1197 u88 88),(R (R Z6958 u64 64) u70 70),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R Z2204 u122 122),Z3505⟩,⟨⟨(R u107 Z547 107),Z5567,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1425 26),(R Z7228 u88 88),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3883⟩,⟨⟨Z883,(R Z5781 u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7563 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2694 49),(R Z4782 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5014,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,(R Z6781 u88 88),Z1104,Z1104⟩,⟨Z2029,(R Z7790 u64 64),Z2029,Z2029⟩,(R Z3235 u64 64)⟩,⟨⟨Z342,(R Z5300 u124 124),Z342,Z342⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z6982 u70 70),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,(R u107 Z2237 107),Z3620⟩,⟨⟨Z606,(R Z5670 u126 126),Z606,Z606⟩,⟨(R Z1464 u124 124),Z7401,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2512 113),Z4292⟩,⟨⟨Z971,Z5831,Z971,Z971⟩,⟨Z1779,(R Z7622 u64 64),Z1779,Z1779⟩,Z2770,(R Z4847 u126 126)⟩⟩,⟨⟨⟨Z179,Z5199,Z179,Z179⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z6828 u64 64) u88 88),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2062,(R Z7845 u64 64),Z2062,Z2062⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z359,Z5377,Z359,Z359⟩,⟨(R u58 (R u26 Z1326 26) 58),(R (R Z7030 u64 64) u70 70),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,(R Z2294 u124 124),Z3707⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5727 u29 29) u93 93),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1591,(R (R Z7433 u64 64) u88 88),Z1591,Z1591⟩,(R u49 Z2532 49),(R (R (R Z4546 u29 29) u93 93) u126 126)⟩,⟨⟨Z997,(R (R Z6054 u70 70) u88 88),Z997,Z997⟩,⟨Z1858,(R Z7656 u88 88),Z1858,Z1858⟩,Z2832,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4930,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R Z6458 u88 88),Z1030,Z1030⟩,⟨(R u109 Z1924 109),(R Z7704 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z5256 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1185,(R Z6906 u70 70),Z1185,Z1185⟩,(R Z2100 u120 120),Z3433⟩,⟨⟨Z459,(R Z5507 u124 124),Z459,Z459⟩,⟨Z1411,(R Z7169 u64 64),Z1411,Z1411⟩,(R u109 Z2356 109),Z3862⟩,⟨⟨(R u16 Z795 16),(R Z5759 u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u16 Z1633 16),(R Z7502 u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u56 Z2645 56),(R Z4748 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4977 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z6658,Z1091,Z1091⟩,⟨(R Z1993 u70 70),Z7759,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u107 Z3044 107)⟩,⟨⟨Z323,Z5280,Z323,Z323⟩,⟨(R u56 Z1210 56),(R Z6962 u70 70),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u43 Z2223 43),Z3521⟩,⟨⟨(R u107 Z556 107),(R Z5575 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1429 26),Z7238,(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R Z2484 u80 80),Z3994⟩,⟨⟨(R Z930 u90 90),Z5791,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,(R Z7573 u88 88),Z1731,Z1731⟩,(R u113 Z2714 113),(R Z4797 u126 126)⟩⟩,⟨⟨⟨Z141,Z5022,Z141,Z141⟩,⟨Z1108,(R Z6794 u88 88),Z1108,Z1108⟩,⟨Z2046,Z7798,Z2046,Z2046⟩,Z3241⟩,⟨⟨Z346,(R Z5305 u126 126),Z346,Z346⟩,⟨(R u26 Z1312 26),(R Z6996 u70 70),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u107 Z2241 107),Z3653⟩,⟨⟨(R Z613 u80 80),(R (R Z5705 u124 124) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1537 26),Z7412,(R u26 Z1537 26),(R u26 Z1537 26)⟩,(R u113 Z2516 113),(R Z4362 u126 126)⟩,⟨⟨Z984,Z5846,Z984,Z984⟩,⟨(R u43 Z1789 43),(R Z7637 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2783 u120 120),(R (R Z4853 u29 29) u93 93)⟩⟩,⟨⟨⟨Z183,(R Z5206 u126 126),Z183,Z183⟩,⟨(R (R Z1147 u70 70) u88 88),Z6844,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u56 Z2066 56),Z3328⟩,⟨⟨Z365,(R Z5388 u126 126),Z365,Z365⟩,⟨Z1362,(R Z7041 u88 88),Z1362,Z1362⟩,(R u109 Z2313 109),Z3722⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (R Z5735 u29 29) u93 93) u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1605,(R Z7443 u64 64),Z1605,Z1605⟩,(R u113 Z2554 113),Z4572⟩,⟨⟨Z1001,(R (R Z6100 u64 64) u70 70),Z1001,Z1001⟩,⟨Z1870,(R (R Z7666 u64 64) u88 88),Z1870,Z1870⟩,(R Z2836 u120 120),(R Z4880 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4891 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,Z6310,Z1006,Z1006⟩,⟨Z1880,(R Z7675 u88 88),Z1880,Z1880⟩,(R u56 Z2843 56)⟩,⟨⟨Z189,(R Z5220 u126 126),Z189,Z189⟩,⟨Z1152,Z6859,Z1152,Z1152⟩,Z2079,Z3353⟩,⟨⟨(R u16 Z370 16),(R (R Z5454 u29 29) u93 93),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1390,(R Z7095 u88 88),Z1390,Z1390⟩,(R u109 Z2322 109),Z3816⟩,⟨⟨(R Z773 u80 80),(R (R Z5742 u29 29) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1616,Z7457,Z1616,Z1616⟩,(R u113 Z2602 113),(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4942,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R (R Z6490 u64 64) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,(R Z7729 u64 64),Z1956,Z1956⟩,(R Z2942 u122 122)⟩,⟨⟨(R Z268 u14 14),(R (R Z5263 u29 29) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1190,(R (R Z6934 u70 70) u88 88),Z1190,Z1190⟩,(R u109 (R u107 Z2140 107) 109),Z3488⟩,⟨⟨(R u78 Z498 78),(R (R Z5536 u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1416 26),(R Z7201 u64 64),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u109 (R u78 Z2364 78) 109),Z3873⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5769,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1652,Z7523,Z1652,Z1652⟩,(R (R Z2675 u120 120) u124 124),Z4774⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5000 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1097,(R Z6723 u70 70),Z1097,Z1097⟩,⟨Z2018,Z7771,Z2018,Z2018⟩,(R u45 Z3108 45)⟩,⟨⟨Z332,(R Z5290 u126 126),Z332,Z332⟩,⟨(R u56 Z1220 56),(R (R Z6973 u70 70) u88 88),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u107 Z2228 107),Z3550⟩,⟨⟨(R u16 Z576 16),(R Z5586 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1444,(R Z7264 u64 64),Z1444,Z1444⟩,(R u49 Z2505 49),(R (R Z4078 u29 29) u93 93)⟩,⟨⟨Z941,(R Z5805 u126 126),Z941,Z941⟩,⟨Z1768,(R Z7587 u64 64),Z1768,Z1768⟩,(R u113 Z2726 113),Z4812⟩⟩,⟨⟨⟨Z167,(R Z5040 u126 126),Z167,Z167⟩,⟨Z1113,(R Z6818 u88 88),Z1113,Z1113⟩,⟨Z2051,(R Z7829 u64 64),Z2051,Z2051⟩,Z3258⟩,⟨⟨Z351,Z5353,Z351,Z351⟩,⟨(R u58 (R u26 Z1317 26) 58),(R (R Z7008 u64 64) u70 70),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,(R u43 Z2252 43),Z3675⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5714 u29 29) u93 93) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1578,(R Z7423 u88 88),Z1578,Z1578⟩,(R u49 Z2523 49),(R (R Z4514 u29 29) u93 93)⟩,⟨⟨Z990,Z5856,Z990,Z990⟩,⟨(R u107 Z1828 107),(R Z7646 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2795 56),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4897,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,(R Z6346 u64 64),Z1017,Z1017⟩,⟨Z1885,(R (R Z7681 u64 64) u88 88),Z1885,Z1885⟩,(R u56 Z2850 56)⟩,⟨⟨Z193,Z5229,Z193,Z193⟩,⟨Z1156,Z6875,Z1156,Z1156⟩,Z2086,Z3373⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5459 u29 29) u93 93),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1395,(R Z7110 u88 88),Z1395,Z1395⟩,(R u109 Z2326 109),Z3826⟩,⟨⟨(R u16 Z782 16),(R (R (R (R Z5750 u29 29) u93 93) u124 124) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1620 u93 93),Z7471,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R u113 Z2612 113),Z4739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4954,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1063 u29 29),Z6538,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1967,(R Z7740 u64 64),Z1967,Z1967⟩,(R u58 (R u26 Z2965 26) 58)⟩,⟨⟨(R Z272 u14 14),Z5270,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1194,(R Z6939 u70 70),Z1194,Z1194⟩,Z2177,Z3498⟩,⟨⟨(R u43 Z522 43),(R (R Z5541 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1420,Z7223,Z1420,Z1420⟩,(R u109 (R u107 Z2409 107) 109),Z3880⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5776 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z7545 u64 64),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,(R (R Z2679 u120 120) u124 124),Z4778⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5007 u29 29) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R Z6736 u88 88),Z1101,Z1101⟩,⟨Z2025,Z7783,Z2025,Z2025⟩,(R Z3182 u64 64)⟩,⟨⟨Z336,(R Z5295 u124 124),Z336,Z336⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z6978 u70 70) u88 88),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,(R u107 Z2233 107),Z3614⟩,⟨⟨Z594,(R (R Z5662 u29 29) u93 93),Z594,Z594⟩,⟨(R Z1460 u90 90),(R Z7289 u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2509 113),(R Z4242 u124 124)⟩,⟨⟨Z968,(R Z5825 u124 124),Z968,Z968⟩,⟨Z1774,(R Z7604 u64 64),Z1774,Z1774⟩,(R u56 Z2750 56),(R Z4824 u126 126)⟩⟩,⟨⟨⟨Z175,(R Z5055 u124 124),Z175,Z175⟩,⟨Z1128,(R Z6824 u88 88),Z1128,Z1128⟩,⟨(R u56 Z2059 56),Z7837,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3263⟩,⟨⟨(R u16 Z355 16),(R (R Z5368 u29 29) u93 93),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u58 (R u26 Z1323 26) 58),(R (R Z7021 u64 64) u70 70),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,(R u107 Z2273 107),Z3684⟩,⟨⟨(R u78 Z703 78),(R (R Z5720 u29 29) u93 93),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1582,(R Z7427 u88 88),Z1582,Z1582⟩,(R u49 Z2528 49),(R (R Z4536 u29 29) u93 93)⟩,⟨⟨Z994,(R Z5982 u88 88),Z994,Z994⟩,⟨Z1850,(R (R Z7651 u64 64) u88 88),Z1850,Z1850⟩,Z2813,(R Z4866 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4922,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,(R Z6450 u88 88),Z1024,Z1024⟩,⟨Z1889,Z7688,Z1889,Z1889⟩,(R u56 Z2859 56)⟩,⟨⟨(R u1 Z206 1),Z5248,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R (R Z6900 u64 64) u70 70),Z1163,Z1163⟩,(R Z2096 u120 120),Z3380⟩,⟨⟨(R u65 Z440 65),(R Z5491 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z7127 u64 64),Z1407,Z1407⟩,(R u45 Z2334 45),Z3854⟩,⟨⟨(R u16 Z786 16),Z5754,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1625,(R Z7485 u64 64),Z1625,Z1625⟩,(R u113 Z2617 113),Z4743⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4964 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1071,(R Z6598 u64 64),Z1071,Z1071⟩,⟨Z1983,Z7754,Z1983,Z1983⟩,(R u107 Z3037 107)⟩,⟨⟨Z320,(R Z5275 u126 126),Z320,Z320⟩,⟨(R Z1198 u88 88),(R (R Z6959 u70 70) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R Z2205 u122 122),Z3506⟩,⟨⟨(R u107 Z548 107),(R Z5570 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1426 26),(R Z7233 u88 88),(R u26 Z1426 26),(R u26 Z1426 26)⟩,Z2435,Z3884⟩,⟨⟨(R u26 Z894 26),Z5782,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7567 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2708 113),(R (R Z4788 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,Z6786,Z1105,Z1105⟩,⟨Z2032,Z7791,Z2032,Z2032⟩,(R Z3236 u64 64)⟩,⟨⟨Z343,(R Z5301 u126 126),Z343,Z343⟩,⟨(R u26 Z1309 26),(R Z6988 u70 70),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u107 Z2238 107),Z3633⟩,⟨⟨Z607,(R Z5677 u124 124),Z607,Z607⟩,⟨(R (R Z1465 u90 90) u124 124),Z7406,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2513 113),(R Z4304 u124 124)⟩,⟨⟨Z979,(R (R Z5835 u124 124) u126 126),Z979,Z979⟩,⟨Z1780,(R Z7626 u64 64),Z1780,Z1780⟩,Z2779,(R (R Z4849 u29 29) u93 93)⟩⟩,⟨⟨⟨Z180,Z5200,Z180,Z180⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z6838 u64 64),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u56 Z2063 56),(R Z7847 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u16 Z361 16),(R Z5379 u124 124),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u58 (R u26 Z1327 26) 58),(R Z7031 u70 70),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,(R u45 Z2306 45),Z3708⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z5729 u29 29) u93 93) u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1592,Z7434,Z1592,Z1592⟩,(R u113 Z2549 113),(R (R (R Z4548 u29 29) u93 93) u126 126)⟩,⟨⟨Z998,(R Z6058 u70 70),Z998,Z998⟩,⟨Z1859,(R Z7657 u88 88),Z1859,Z1859⟩,Z2833,(R Z4873 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4932,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R Z6466 u88 88),Z1031,Z1031⟩,⟨(R u109 Z1925 109),Z7707,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z5258 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,(R Z6907 u70 70),Z1186,Z1186⟩,(R Z2101 u120 120),Z3436⟩,⟨⟨(R u26 Z475 26),(R (R Z5521 u29 29) u93 93),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1412,(R Z7190 u88 88),Z1412,Z1412⟩,(R u109 Z2357 109),Z3863⟩,⟨⟨(R u16 Z796 16),Z5761,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1637 16),(R Z7507 u88 88),(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u56 Z2646 56),(R Z4749 u126 126)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4992,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1093 u93 93),(R Z6713 u70 70),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1994 u70 70),(R Z7762 u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u107 Z3045 107)⟩,⟨⟨Z328,(R Z5282 u124 124),Z328,Z328⟩,⟨(R u56 Z1214 56),(R Z6967 u70 70),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u43 Z2224 43),Z3524⟩,⟨⟨(R u107 Z557 107),(R Z5578 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1430,Z7244,Z1430,Z1430⟩,(R Z2485 u80 80),(R (R Z4006 u29 29) u93 93)⟩,⟨⟨(R Z931 u90 90),(R Z5793 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,(R Z7574 u88 88),Z1742,Z1742⟩,(R u113 Z2718 113),Z4805⟩⟩,⟨⟨⟨Z159,Z5024,Z159,Z159⟩,⟨Z1109,Z6796,Z1109,Z1109⟩,⟨Z2047,Z7808,Z2047,Z2047⟩,Z3242⟩,⟨⟨Z347,Z5306,Z347,Z347⟩,⟨(R u26 Z1313 26),(R Z6997 u70 70),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u43 Z2244 43),Z3654⟩,⟨⟨(R Z614 u80 80),(R (R Z5709 u29 29) u93 93),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u78 Z1559 78),Z7413,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2517 113),Z4374⟩,⟨⟨Z985,(R (R Z5850 u124 124) u126 126),Z985,Z985⟩,⟨(R u107 Z1815 107),(R Z7639 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2784 u120 120) u126 126),(R (R Z4854 u29 29) u93 93)⟩⟩,⟨⟨⟨Z184,Z5214,Z184,Z184⟩,⟨Z1148,(R Z6847 u64 64),Z1148,Z1148⟩,(R u56 Z2068 56),Z3335⟩,⟨⟨Z366,(R Z5405 u124 124),Z366,Z366⟩,⟨Z1371,(R Z7070 u88 88),Z1371,Z1371⟩,(R u109 Z2315 109),Z3756⟩,⟨⟨Z724,(R (R (R Z5736 u29 29) u93 93) u126 126),Z724,Z724⟩,⟨Z1606,Z7444,Z1606,Z1606⟩,(R u113 Z2555 113),(R Z4610 u124 124)⟩,⟨⟨Z1002,(R Z6122 u88 88),Z1002,Z1002⟩,⟨Z1875,(R Z7668 u88 88),Z1875,Z1875⟩,(R Z2837 u120 120),Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4892 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1007,Z6318,Z1007,Z1007⟩,⟨Z1881,(R (R Z7677 u64 64) u88 88),Z1881,Z1881⟩,(R u56 Z2844 56)⟩,⟨⟨Z190,Z5221,Z190,Z190⟩,⟨Z1153,(R Z6862 u64 64),Z1153,Z1153⟩,Z2080,Z3355⟩,⟨⟨Z372,(R (R Z5455 u29 29) u93 93),Z372,Z372⟩,⟨Z1391,(R Z7107 u88 88),Z1391,Z1391⟩,(R u109 Z2323 109),Z3817⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5744 u29 29) u93 93) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1617,(R Z7460 u64 64),Z1617,Z1617⟩,(R u113 Z2603 113),Z4734⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,(R (R Z6492 u64 64) u88 88),Z1039,Z1039⟩,⟨Z1959,(R Z7731 u64 64),Z1959,Z1959⟩,(R u58 Z2958 58)⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5265 u29 29) u93 93) u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1191,(R Z6935 u70 70),Z1191,Z1191⟩,(R u109 (R u107 Z2141 107) 109),Z3491⟩,⟨⟨(R u78 Z503 78),(R (R Z5537 u29 29) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1417 26),(R Z7214 u64 64),(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3874⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5771 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1655,Z7526,Z1655,Z1655⟩,(R (R Z2676 u120 120) u124 124),Z4775⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5001,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1098,(R Z6724 u70 70),Z1098,Z1098⟩,⟨Z2020,(R Z7775 u64 64),Z2020,Z2020⟩,(R u109 Z3143 109)⟩,⟨⟨Z333,Z5291,Z333,Z333⟩,⟨(R u56 Z1221 56),(R (R Z6974 u70 70) u88 88),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u107 Z2229 107),Z3583⟩,⟨⟨(R u16 Z582 16),(R (R Z5653 u29 29) u93 93),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,(R Z7271 u64 64),Z1445,Z1445⟩,(R u113 Z2506 113),Z4196⟩,⟨⟨Z957,Z5810,Z957,Z957⟩,⟨Z1770,Z7593,Z1770,Z1770⟩,Z2734,(R (R Z4815 u29 29) u93 93)⟩⟩,⟨⟨⟨Z172,(R Z5048 u124 124),Z172,Z172⟩,⟨Z1114,(R Z6819 u88 88),Z1114,Z1114⟩,⟨(R u56 Z2052 56),(R Z7831 u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3260⟩,⟨⟨Z352,(R Z5360 u124 124),Z352,Z352⟩,⟨(R u58 (R u26 Z1320 26) 58),(R Z7011 u70 70),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,(R u107 Z2269 107),Z3680⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5715 u29 29) u93 93) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1579,(R Z7424 u88 88),Z1579,Z1579⟩,(R u49 Z2525 49),(R (R Z4518 u29 29) u93 93)⟩,⟨⟨Z991,(R (R Z5860 u124 124) u126 126),Z991,Z991⟩,⟨Z1833,(R Z7647 u88 88),Z1833,Z1833⟩,(R u56 Z2796 56),Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4901 u124 124) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R Z6348 u64 64),Z1018,Z1018⟩,⟨Z1886,(R Z7682 u88 88),Z1886,Z1886⟩,(R u56 Z2852 56)⟩,⟨⟨Z194,(R Z5232 u124 124),Z194,Z194⟩,⟨Z1159,(R Z6877 u64 64),Z1159,Z1159⟩,Z2088,Z3375⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z5461 u29 29) u93 93) u124 124),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1397,(R Z7114 u88 88),Z1397,Z1397⟩,(R u109 Z2327 109),Z3829⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5751 u29 29) u93 93) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1621 u93 93),(R Z7473 u64 64),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2613 113),(R (R Z4740 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4958,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1064 u29 29),Z6554,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1972,(R Z7747 u64 64),Z1972,Z1972⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z273 u14 14),Z5271,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1195 u88 88),(R Z6942 u70 70),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2202 u122 122),Z3500⟩,⟨⟨(R u107 Z542 107),Z5546,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1423,(R Z7226 u64 64),Z1423,Z1423⟩,(R u109 (R u107 Z2419 107) 109),Z3881⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5777 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z7551 u64 64),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,(R (R Z2680 u120 120) u124 124),Z4779⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5009 u29 29) u93 93) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,(R Z6763 u64 64),Z1102,Z1102⟩,⟨Z2026,(R Z7786 u64 64),Z2026,Z2026⟩,Z3211⟩,⟨⟨Z340,(R Z5296 u126 126),Z340,Z340⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z6979 u70 70) u88 88),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,(R u107 Z2234 107),Z3618⟩,⟨⟨Z599,Z5667,Z599,Z599⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7291 u64 64),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2510 113),(R Z4244 u124 124)⟩,⟨⟨Z969,(R Z5826 u126 126),Z969,Z969⟩,⟨Z1775,(R Z7611 u64 64),Z1775,Z1775⟩,Z2754,(R (R Z4838 u29 29) u93 93)⟩⟩,⟨⟨⟨Z176,(R (R Z5197 u29 29) u93 93),Z176,Z176⟩,⟨Z1130,(R Z6825 u88 88),Z1130,Z1130⟩,⟨Z2060,(R Z7839 u64 64),Z2060,Z2060⟩,Z3300⟩,⟨⟨Z356,(R (R (R Z5370 u29 29) u93 93) u124 124),Z356,Z356⟩,⟨(R u26 Z1324 26),(R (R Z7026 u64 64) u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u107 Z2275 107),Z3686⟩,⟨⟨(R u78 Z716 78),(R (R (R Z5723 u29 29) u93 93) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1589,(R Z7429 u88 88),Z1589,Z1589⟩,(R u49 Z2529 49),(R (R (R Z4542 u29 29) u93 93) u124 124)⟩,⟨⟨Z995,(R Z6042 u70 70),Z995,Z995⟩,⟨Z1853,(R Z7652 u88 88),Z1853,Z1853⟩,Z2828,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4926 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z6454 u88 88),Z1025,Z1025⟩,⟨(R u45 Z1892 45),Z7693,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u65 Z231 65),Z5253,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1166,(R Z6902 u70 70),Z1166,Z1166⟩,(R Z2098 u120 120),Z3382⟩,⟨⟨(R u65 Z446 65),(R Z5496 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z7136 u64 64),Z1408,Z1408⟩,(R u45 Z2335 45),Z3860⟩,⟨⟨(R u16 Z787 16),Z5756,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1628 16),(R Z7487 u64 64),(R u16 Z1628 16),(R u16 Z1628 16)⟩,Z2626,Z4744⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4965,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u93 93),(R Z6628 u64 64),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1986,Z7755,Z1986,Z1986⟩,(R u107 Z3041 107)⟩,⟨⟨Z321,Z5278,Z321,Z321⟩,⟨(R Z1199 u88 88),(R Z6960 u70 70),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2206 u122 122),Z3517⟩,⟨⟨(R u107 Z551 107),Z5572,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1427 26),(R Z7234 u88 88),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R Z2456 u64 64),Z3982⟩,⟨⟨Z906,(R (R Z5786 u124 124) u126 126),Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7568 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2712 113),Z4794⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5018 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,Z6788,Z1106,Z1106⟩,⟨Z2043,(R Z7793 u64 64),Z2043,Z2043⟩,Z3238⟩,⟨⟨Z344,Z5302,Z344,Z344⟩,⟨(R u26 Z1310 26),(R (R Z6991 u64 64) u70 70),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u107 Z2239 107),Z3635⟩,⟨⟨Z611,(R Z5695 u124 124),Z611,Z611⟩,⟨Z1519,(R Z7410 u64 64),Z1519,Z1519⟩,(R u113 Z2514 113),(R Z4358 u124 124)⟩,⟨⟨Z980,(R Z5840 u124 124),Z980,Z980⟩,⟨Z1781,(R Z7629 u64 64),Z1781,Z1781⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4851 u29 29) u93 93)⟩⟩,⟨⟨⟨Z181,Z5203,Z181,Z181⟩,⟨(R (R Z1145 u70 70) u88 88),Z6840,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2064,(R Z7850 u64 64),Z2064,Z2064⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z363,Z5382,Z363,Z363⟩,⟨Z1360,(R (R Z7033 u64 64) u70 70),Z1360,Z1360⟩,(R u45 Z2307 45),Z3712⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R (R Z5730 u29 29) u93 93) u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1603,Z7435,Z1603,Z1603⟩,(R u113 Z2551 113),(R (R Z4550 u29 29) u93 93)⟩,⟨⟨Z999,(R Z6062 u70 70),Z999,Z999⟩,⟨Z1862,(R (R Z7659 u64 64) u88 88),Z1862,Z1862⟩,(R Z2834 u120 120),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4934 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R Z6468 u88 88),Z1035,Z1035⟩,⟨(R u109 Z1931 109),(R Z7711 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u58 (R u49 Z2902 49) 58)⟩,⟨⟨(R u65 Z239 65),(R (R Z5260 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,(R Z6913 u70 70),Z1187,Z1187⟩,(R u45 (R u43 Z2103 43) 45),Z3437⟩,⟨⟨(R u78 Z486 78),Z5522,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1413,Z7191,Z1413,Z1413⟩,(R u109 (R u78 Z2359 78) 109),Z3864⟩,⟨⟨(R u16 Z797 16),Z5763,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1639 16),(R Z7508 u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u56 Z2647 56),Z4768⟩⟩,⟨⟨⟨Z88,Z4993,Z88,Z88⟩,⟨(R Z1094 u93 93),(R (R Z6719 u70 70) u88 88),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1996,Z7763,Z1996,Z1996⟩,(R Z3047 u124 124)⟩,⟨⟨Z329,(R Z5283 u126 126),Z329,Z329⟩,⟨(R u56 Z1216 56),(R (R Z6970 u64 64) u70 70),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u43 Z2225 43),Z3525⟩,⟨⟨(R u107 Z558 107),(R Z5579 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1431,(R Z7247 u64 64),Z1431,Z1431⟩,(R u49 Z2490 49),Z4030⟩,⟨⟨Z932,(R Z5794 u126 126),Z932,Z932⟩,⟨Z1754,(R (R Z7577 u64 64) u88 88),Z1754,Z1754⟩,(R u113 Z2719 113),Z4806⟩⟩,⟨⟨⟨Z162,(R Z5027 u126 126),Z162,Z162⟩,⟨Z1110,Z6801,Z1110,Z1110⟩,⟨Z2048,(R Z7814 u64 64),Z2048,Z2048⟩,Z3244⟩,⟨⟨Z348,(R (R Z5310 u124 124) u126 126),Z348,Z348⟩,⟨(R u58 (R u26 Z1314 26) 58),(R (R Z7000 u64 64) u70 70),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,(R u43 Z2247 43),Z3656⟩,⟨⟨(R Z616 u80 80),(R (R Z5710 u29 29) u93 93),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z7414,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,(R u113 Z2518 113),Z4376⟩,⟨⟨Z986,(R Z5851 u124 124),Z986,Z986⟩,⟨(R u107 Z1818 107),(R (R Z7642 u64 64) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2785 u126 126),(R (R (R Z4856 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨Z185,Z5215,Z185,Z185⟩,⟨Z1149,Z6848,Z1149,Z1149⟩,(R u56 Z2069 56),Z3337⟩,⟨⟨(R u16 Z367 16),(R (R Z5443 u29 29) u93 93),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1387,(R Z7081 u64 64),Z1387,Z1387⟩,(R u109 Z2316 109),Z3762⟩,⟨⟨(R u16 Z732 16),(R (R Z5738 u29 29) u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1607,Z7448,Z1607,Z1607⟩,(R u113 Z2558 113),(R Z4684 u124 124)⟩,⟨⟨Z1003,(R Z6302 u88 88),Z1003,Z1003⟩,⟨Z1876,(R (R Z7672 u64 64) u88 88),Z1876,Z1876⟩,(R Z2838 u120 120),(R Z4886 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4895 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z6334,Z1008,Z1008⟩,⟨Z1882,(R Z7678 u88 88),Z1882,Z1882⟩,(R u56 Z2846 56)⟩,⟨⟨Z191,Z5223,Z191,Z191⟩,⟨Z1154,(R Z6868 u64 64),Z1154,Z1154⟩,Z2082,Z3357⟩,⟨⟨Z386,(R (R Z5456 u29 29) u93 93),Z386,Z386⟩,⟨Z1393,(R Z7108 u88 88),Z1393,Z1393⟩,(R u109 Z2324 109),Z3823⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5745 u29 29) u93 93) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1618,(R Z7467 u64 64),Z1618,Z1618⟩,(R u113 Z2604 113),Z4735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4949 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),(R Z6530 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1962,Z7733,Z1962,Z1962⟩,(R u58 (R u26 Z2959 26) 58)⟩,⟨⟨Z270,(R (R (R Z5266 u29 29) u93 93) u126 126),Z270,Z270⟩,⟨Z1192,(R Z6936 u70 70),Z1192,Z1192⟩,Z2155,Z3495⟩,⟨⟨(R Z509 u90 90),(R (R (R Z5539 u29 29) u93 93) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1418,Z7216,Z1418,Z1418⟩,(R u45 (R u43 Z2393 43) 45),Z3875⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5772 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1658,(R Z7530 u64 64),Z1658,Z1658⟩,(R Z2677 u120 120),Z4776⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5002 u29 29) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1099,(R Z6727 u70 70),Z1099,Z1099⟩,⟨Z2021,Z7778,Z2021,Z2021⟩,(R u109 Z3145 109)⟩,⟨⟨Z334,Z5292,Z334,Z334⟩,⟨Z1222,(R (R Z6975 u70 70) u88 88),Z1222,Z1222⟩,(R u107 Z2230 107),Z3585⟩,⟨⟨Z589,(R (R Z5657 u29 29) u93 93),Z589,Z589⟩,⟨Z1447,(R Z7282 u64 64),Z1447,Z1447⟩,(R u113 Z2507 113),(R (R Z4210 u29 29) u93 93)⟩,⟨⟨Z959,(R (R Z5814 u124 124) u126 126),Z959,Z959⟩,⟨Z1771,(R Z7596 u64 64),Z1771,Z1771⟩,(R u56 Z2748 56),Z4821⟩⟩,⟨⟨⟨Z173,Z5050,Z173,Z173⟩,⟨Z1115,(R Z6820 u88 88),Z1115,Z1115⟩,⟨(R u56 Z2055 56),Z7833,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3261⟩,⟨⟨Z353,(R (R Z5363 u29 29) u93 93),Z353,Z353⟩,⟨(R u26 Z1321 26),(R Z7012 u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u107 Z2270 107),Z3682⟩,⟨⟨(R u109 Z657 109),(R (R Z5716 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1580,(R Z7425 u88 88),Z1580,Z1580⟩,(R u49 Z2526 49),(R (R Z4530 u29 29) u93 93)⟩,⟨⟨Z992,(R Z5861 u124 124),Z992,Z992⟩,⟨Z1837,(R Z7648 u88 88),Z1837,Z1837⟩,(R u56 Z2797 56),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4902 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,(R Z6400 u64 64),Z1019,Z1019⟩,⟨Z1887,(R (R Z7684 u64 64) u88 88),Z1887,Z1887⟩,(R u56 Z2853 56)⟩,⟨⟨(R u1 Z195 1),(R Z5233 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R Z6880 u64 64),Z1160,Z1160⟩,Z2090,Z3376⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z5462 u29 29) u93 93) u126 126),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1400,(R Z7115 u88 88),Z1400,Z1400⟩,(R u109 Z2328 109),Z3830⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5752 u29 29) u93 93) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1622 u93 93),(R Z7478 u64 64),(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u113 Z2614 113),Z4741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4959,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,Z6556,Z1065,Z1065⟩,⟨Z1975,Z7749,Z1975,Z1975⟩,(R u43 Z3009 43)⟩,⟨⟨Z300,Z5272,Z300,Z300⟩,⟨(R Z1196 u88 88),(R (R Z6945 u64 64) u70 70),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2203,Z3501⟩,⟨⟨(R u107 Z545 107),Z5561,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1424 26),(R Z7227 u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u109 (R u107 Z2420 107) 109),Z3882⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5780 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1677 u80 80) u88 88),(R Z7560 u64 64),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,(R u49 Z2688 49),(R Z4781 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5010 u29 29) u93 93) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1103,Z6779,Z1103,Z1103⟩,⟨Z2028,Z7787,Z2028,Z2028⟩,(R Z3232 u64 64)⟩,⟨⟨Z341,Z5298,Z341,Z341⟩,⟨(R Z1304 u90 90),(R (R (R Z6981 u64 64) u70 70) u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2235 107),Z3619⟩,⟨⟨Z605,(R Z5669 u124 124),Z605,Z605⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7399 u88 88),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2511 113),(R Z4246 u126 126)⟩,⟨⟨Z970,(R Z5830 u126 126),Z970,Z970⟩,⟨Z1778,(R Z7617 u64 64),Z1778,Z1778⟩,Z2759,(R Z4846 u124 124)⟩⟩,⟨⟨⟨Z178,Z5198,Z178,Z178⟩,⟨Z1139,(R Z6826 u88 88),Z1139,Z1139⟩,⟨(R u56 Z2061 56),Z7843,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R u16 Z358 16),(R (R (R Z5371 u29 29) u93 93) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u58 (R u26 Z1325 26) 58),(R Z7027 u70 70),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,(R u107 Z2277 107),Z3688⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z5726 u29 29) u93 93),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1590,(R Z7430 u88 88),Z1590,Z1590⟩,(R u58 (R u49 Z2531 49) 58),(R (R (R Z4544 u29 29) u93 93) u124 124)⟩,⟨⟨Z996,(R Z6044 u70 70),Z996,Z996⟩,⟨Z1856,(R Z7655 u88 88),Z1856,Z1856⟩,Z2831,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4927,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R Z6456 u88 88),Z1029,Z1029⟩,⟨(R u109 Z1918 109),(R Z7696 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z5255 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z6905 u70 70) u88 88),Z1167,Z1167⟩,(R Z2099 u120 120),Z3388⟩,⟨⟨Z455,(R (R Z5506 u124 124) u126 126),Z455,Z455⟩,⟨Z1409,(R Z7144 u64 64),Z1409,Z1409⟩,(R u45 Z2337 45),Z3861⟩,⟨⟨(R u16 Z794 16),(R Z5758 u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1631 16),(R Z7500 u64 64),(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u56 Z2635 56),Z4746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4974,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1090 u93 93),(R Z6652 u64 64),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R Z1991 u70 70),(R Z7758 u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u107 Z3042 107)⟩,⟨⟨Z322,Z5279,Z322,Z322⟩,⟨(R u56 Z1205 56),(R Z6961 u70 70),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u43 Z2222 43),Z3519⟩,⟨⟨(R u107 Z554 107),(R Z5574 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1428 26),(R (R Z7237 u64 64) u88 88),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R Z2483 u80 80),Z3990⟩,⟨⟨Z921,Z5789,Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7569 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2713 113),(R Z4796 u124 124)⟩⟩,⟨⟨⟨Z139,(R Z5019 u126 126),Z139,Z139⟩,⟨Z1107,(R Z6792 u64 64),Z1107,Z1107⟩,⟨Z2044,(R Z7795 u64 64),Z2044,Z2044⟩,Z3239⟩,⟨⟨Z345,(R Z5304 u124 124),Z345,Z345⟩,⟨(R u58 (R u26 Z1311 26) 58),(R Z6992 u70 70),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,(R u107 Z2240 107),Z3641⟩,⟨⟨(R Z612 u80 80),(R Z5696 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1532 26),(R Z7411 u88 88),(R u26 Z1532 26),(R u26 Z1532 26)⟩,(R u113 Z2515 113),(R Z4360 u124 124)⟩,⟨⟨Z983,(R Z5841 u126 126),Z983,Z983⟩,⟨Z1782,(R Z7633 u88 88),Z1782,Z1782⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4852 u29 29) u93 93)⟩⟩,⟨⟨⟨Z182,(R Z5205 u124 124),Z182,Z182⟩,⟨(R Z1146 u70 70),Z6843,(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u56 Z2065 56),Z3322⟩,⟨⟨(R u16 Z364 16),Z5384,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1361,(R (R Z7035 u64 64) u70 70),Z1361,Z1361⟩,(R u45 Z2309 45),Z3719⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5733 u29 29) u93 93),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1604,Z7440,Z1604,Z1604⟩,(R u113 Z2552 113),Z4570⟩,⟨⟨Z1000,(R Z6064 u70 70),Z1000,Z1000⟩,⟨Z1869,(R Z7662 u88 88),Z1869,Z1869⟩,(R Z2835 u120 120),Z4878⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4935 u126 126),Z35,Z35⟩,⟨(R Z1036 u88 88),(R Z6474 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1939,(R Z7722 u64 64),Z1939,Z1939⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z244 u70 70),(R (R Z5261 u29 29) u93 93),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1188,(R (R Z6916 u64 64) u70 70),Z1188,Z1188⟩,(R u109 (R u107 Z2129 107) 109),Z3471⟩,⟨⟨(R u78 Z492 78),(R Z5529 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1414 26),Z7192,(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u109 Z2360 109),Z3866⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z5765 u124 124),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u16 Z1642 16),(R (R Z7511 u64 64) u88 88),(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z2664,Z4769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4996,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z6721 u70 70),Z1095,Z1095⟩,⟨Z2006,(R Z7765 u64 64),Z2006,Z2006⟩,(R u58 Z3067 58)⟩,⟨⟨Z330,Z5287,Z330,Z330⟩,⟨(R u56 Z1217 56),(R (R Z6971 u70 70) u88 88),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u107 Z2226 107),Z3545⟩,⟨⟨Z565,Z5580,Z565,Z565⟩,⟨Z1432,Z7253,Z1432,Z1432⟩,(R u49 Z2491 49),Z4032⟩,⟨⟨(R Z933 u90 90),Z5797,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1755,Z7578,Z1755,Z1755⟩,(R u113 Z2720 113),(R Z4810 u124 124)⟩⟩,⟨⟨⟨Z164,Z5031,Z164,Z164⟩,⟨Z1111,(R Z6805 u64 64),Z1111,Z1111⟩,⟨Z2049,Z7819,Z2049,Z2049⟩,Z3246⟩,⟨⟨Z349,(R Z5311 u124 124),Z349,Z349⟩,⟨(R u26 Z1315 26),(R Z7004 u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u43 Z2250 43),Z3671⟩,⟨⟨(R Z617 u80 80),(R (R Z5711 u29 29) u93 93),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1572,Z7419,Z1572,Z1572⟩,(R u113 Z2521 113),(R (R Z4378 u29 29) u93 93)⟩,⟨⟨Z988,(R Z5852 u126 126),Z988,Z988⟩,⟨(R u107 Z1819 107),(R Z7643 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2786 u120 120) u126 126),(R (R (R Z4857 u29 29) u93 93) u126 126)⟩⟩,⟨⟨⟨Z186,Z5216,Z186,Z186⟩,⟨Z1150,Z6852,Z1150,Z1150⟩,Z2076,Z3351⟩,⟨⟨(R u16 Z368 16),Z5448,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1388,(R Z7083 u88 88),Z1388,Z1388⟩,(R u109 Z2317 109),Z3763⟩,⟨⟨Z764,(R (R (R Z5740 u29 29) u93 93) u124 124),Z764,Z764⟩,⟨Z1608,Z7449,Z1608,Z1608⟩,(R u49 Z2579 49),(R Z4688 u126 126)⟩,⟨⟨Z1004,(R Z6304 u88 88),Z1004,Z1004⟩,⟨Z1878,(R Z7673 u88 88),Z1878,Z1878⟩,Z2839,(R Z4887 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19681 ok19681)
