import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32466 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 140751448604740) (lf 90117)) (node (lf 8412526040113556504708) (lf 900825488254631952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181295691) (lf 9371954894725486215220) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 130856850686062) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490266249) (lf 139651063988259) (lf 13490266249) (lf 13490266249)) (node (lf 95119165653132) (lf 131954281152540) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353681) (lf 1144046259633373296) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936101522781798452) (lf 1153029265873731592) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224988445433233416) (lf 107215269986344) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34638441930803) (lf 7822338308443889827870) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810635) (lf 950340894765252622) (lf 1810635) (lf 1810635)) (node (lf 1153060609606975708) (lf 1044949472692207636) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 1008918479804039244) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 927841590339813430) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990891) (lf 1044951123033391140) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 765702100364902436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 9372080975723843518480) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601153036) (lf 9371846809433940754486) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438324303) (lf 630578718380752904) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 1155085) (lf 1155085)) (node (lf 104465014505614) (lf 1135039055815114780) (lf 104465014505614) (lf 104465014505614)) (node (lf 64327135043605) (lf 9371954912317672259668) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 882793497290637324) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 936836693155233932) (lf 819754092724666420) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107986125593821334) (lf 9372026940224896368670) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 1098994317085540366) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 114360350670886) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399822) (lf 1144052852273938467) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 1135017068803883080) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1098994318696153126) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 114360349753382) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 927833887449874460) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920488879339946054) (lf 8855446061760190873654) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718415) (lf 87970057912328) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835717) (lf 116561319460892) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 954857689606422558) (lf 12282405043) (lf 12282405043)) (node (lf 680007) (lf 122604673695752) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 801728704132038670) (lf 17114783927) (lf 17114783927))) (node (node (lf 12147925139) (lf 954870335600754742) (lf 12147925139) (lf 12147925139)) (node (lf 137451705548954) (lf 864791195287994408) (lf 137451705548954) (lf 137451705548954)) (node (lf 1843423) (lf 1098994317488193556) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 134151156957232) (lf 17248952545) (lf 17248952545))) (node (node (lf 123705863954577) (lf 7600770206279531741200) (lf 123705863954577) (lf 123705863954577)) (node (lf 6912860231) (lf 1144037462198173792) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 14161674288) (lf 16040911047) (lf 16040911047)) (node (lf 3211577) (lf 7248216112) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 127554691563656) (lf 139649520484380) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912858316945) (lf 1080976073640771660) (lf 114912858316945) (lf 114912858316945)) (node (lf 140753663541480) (lf 114358336487432) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10671497359) (lf 107215269904414) (lf 10671497359) (lf 10671497359)) (node (lf 3825639461) (lf 8264961087021922041886) (lf 3825639461) (lf 3825639461)) (node (lf 1108007568218308758) (lf 116009215295500) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16980599027) (lf 87970862727188) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237127) (lf 116561118781524) (lf 1237127) (lf 1237127)) (node (lf 12953575607) (lf 9371900844932887904296) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564843680) (lf 127558315409512) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195149) (lf 140750643003460) (lf 3195149) (lf 3195149))) (node (node (lf 10773132748219717271556) (lf 1080958478233501712) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147973) (lf 1080969475765698612) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 14966161464) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408201) (lf 140753863868464) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 1071984268622545000) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1008911879311720464) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772262603) (lf 900825490804768822) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930661) (lf 127557509677160) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885787659) (lf 107213927612432) (lf 2885787659) (lf 2885787659)) (node (lf 95119165653132) (lf 1144024264971190300) (lf 95119165653132) (lf 95119165653132)) (node (lf 8855446076609906966672) (lf 9372081006510169096264) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443662549) (lf 1098992667415445512) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724190736521) (lf 12886311075) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930775) (lf 7822347315643144585246) (lf 34638441930775) (lf 34638441930775)) (node (lf 2056415) (lf 950349690858405902) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 1071938082557493268) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 954876383787122766) (lf 10671579275) (lf 10671579275)) (node (lf 1597507) (lf 1135007173199233078) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 1098994318561935396) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 140748494602276) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061863) (lf 105563719712796) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 639585917635510280) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42333143965709) (lf 11544059932) (lf 42333143965709) (lf 42333143965709)) (node (lf 130854635749518) (lf 6715371534432717832222) (lf 130854635749518) (lf 130854635749518)) (node (lf 102762974726246480931749908) (lf 9372026976508780085344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800691) (lf 140748226920460) (lf 8523800691) (lf 8523800691))) (node (node (lf 82814444134824463330082835) (lf 105565196410932) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405154423445291048) (lf 105564660367400) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6241755165) (lf 950349691261059092) (lf 6241755165) (lf 6241755165)) (node (lf 17249067249) (lf 140748629737510) (lf 17249067249) (lf 17249067249))) (node (node (lf 88521357615247) (lf 756683904920027152) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111478853765) (lf 1008918478260535372) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 116009885696042) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 140748628885542) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89462576903014139050622984) (lf 1134999473395925020) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100949364644899552838074382) (lf 9372026953419035902006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946225) (lf 738665108900970504) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 139651063988252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133602810945683) (lf 1144008873956327454) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 950363984107126792) (lf 581655) (lf 581655)) (node (lf 17249001705) (lf 1071944681774759950) (lf 17249001705) (lf 17249001705))) (node (node (lf 14295408773) (lf 1135007169977434147) (lf 14295408773) (lf 14295408773)) (node (lf 21206827036) (lf 9297978760649094119464) (lf 21206827036) (lf 21206827036)) (node (lf 1843297) (lf 116009618112550) (lf 1843297) (lf 1843297)) (node (lf 9482770506746634698944) (lf 140749435043890) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15101075617) (lf 9297870661063897497616) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 864791196093300788) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 134154579509296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244349) (lf 114362363183152) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9731907719) (lf 3391869) (lf 9731907719) (lf 9731907719)) (node (lf 1342130965958639626) (lf 900819985864507420) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132506252353743) (lf 1008919579114340430) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 140746615554056) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124955787) (lf 954852741804097566) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557072917) (lf 918839887703670814) (lf 3557072917) (lf 3557072917)) (node (lf 761931) (lf 116007872364556) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 1044923084413141012) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 131954281570416) (lf 10671546503) (lf 10671546503)) (node (lf 1564855) (lf 819754099771097140) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 17181696160) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 17181573280) (lf 3375377) (lf 3375377))) (node (node (lf 10773348927598900822020) (lf 864790094165737488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147913) (lf 9298059832039456702516) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 122609506697278) (lf 16175145161) (lf 16175145161)) (node (lf 3293515) (lf 8781695112063214223410) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 17181573228) (lf 1597573)) (node (lf 100616656707719) (lf 9371864802941729341456) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 1008911881861857334) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144652) (lf 140753059340392) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 11476770955) (lf 11476770955)) (node (lf 16040419495) (lf 1135020364117164060) (lf 16040419495) (lf 16040419495)) (node (lf 942163) (lf 9371954907919625748556) (lf 942163) (lf 942163)) (node (lf 16980549861) (lf 140746616045576) (lf 16980549861) (lf 16980549861))) (node (node (lf 114909770817679) (lf 112163273670732) (lf 114909770817679) (lf 114909770817679)) (node (lf 93696104703966975552176150) (lf 8265096195010743402526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 122605076348942) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 90170691289124) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1946378261) (lf 1008922877850550356) (lf 1946378261) (lf 1946378261)) (node (lf 1630403) (lf 113262583971918) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 122606686961702) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 114360215601188) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 1080950779503951900) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 8265069186607118663734) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 936830095480487944) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797112474236461066) (lf 12885188636) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1369155862660448272) (lf 9297915704756752678942) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 990909030104334484) (lf 1004379691844468744) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 936856484028383244) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1080971125033140276) (lf 12013723795) (lf 12013723795)) (node (lf 12819259563) (lf 1008900885806055464) (lf 12819259563) (lf 12819259563)) (node (lf 16980386013) (lf 122605479002132) (lf 16980386013) (lf 16980386013)) (node (lf 141304358904001) (lf 1044928582776586282) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8191210140627843104918) (lf 954842291477118992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 1008919577772163150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 116009886122026) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 114360618254378) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 12886310940) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 954873085050912840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662171696) (lf 1153011673687425032) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 43431850270731) (lf 810737553727979550) (lf 43431850270731) (lf 43431850270731)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023635) (lf 1044951121154342920) (lf 2023635) (lf 2023635)) (node (lf 16510779624) (lf 140747018207246) (lf 16510779624) (lf 16510779624))) (node (node (lf 1237015) (lf 1144014369366499382) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 927847087629516840) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 14966587440) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227907) (lf 10738303032) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 810742500590780432) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 8855256909476329340980) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040680) (lf 116010422992946) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 130855843250224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 3359103) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234443) (lf 1008906378532012060) (lf 11611234443) (lf 11611234443)) (node (lf 132505178579145) (lf 1008922877649223764) (lf 132505178579145) (lf 132505178579145)) (node (lf 16846315699) (lf 114358336552968) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 1080950779504255006) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573477) (lf 1080969474289303582) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 1004410478438940684) (lf 1007699) (lf 1007699)) (node (lf 2072701) (lf 9002749779680795328532) (lf 2072701) (lf 2072701))) (node (node (lf 10134659209) (lf 138551351017539) (lf 10134659209) (lf 10134659209)) (node (lf 2089151) (lf 927840490828185652) (lf 2089151) (lf 2089151)) (node (lf 1892581) (lf 122606552743972) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 130852622024812) (lf 3391763) (lf 3391763))) (node (node (lf 99517145063557) (lf 864791193677381648) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035209) (lf 9371864822732938641460) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 1044951125180874820) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440973) (lf 13959528504) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1153052362060709992) (lf 1204363)) (node (lf 15503515783) (lf 9371900831738748370960) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 7600959378354602573878) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 17181696108) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 918841536031588368) (lf 13624270987) (lf 13624270987)) (node (lf 12819161231) (lf 1135023662652096540) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 9371954909019137376334) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 1153002877862707212) (lf 16443547829) (lf 16443547829))) (node (node (lf 114909770817673) (lf 138550009159804) (lf 114909770817673) (lf 114909770817673)) (node (lf 135801968418983) (lf 8855446048566051340318) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 950367283044712462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887615) (lf 1098968479770247204) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 138551351410812) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693605) (lf 950367284655325222) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 140748494667812) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 819747494782369820) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280989769868) (lf 8265096208204882935862) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943823) (lf 87970057420808) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787531) (lf 109964249595932) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289650596080848748562) (lf 105564660285470) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 729171) (lf 1004392885984198664) (lf 729171) (lf 729171)) (node (lf 2023607) (lf 140751448145932) (lf 2023607) (lf 2023607))) (node (node (lf 46731190509587) (lf 105565331415094) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845791403) (lf 864790095776350248) (lf 16845791403) (lf 16845791403)) (node (lf 794719) (lf 116012436586516) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 13959954480) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805829777) (lf 774706006990241808) (lf 10805829777) (lf 10805829777)) (node (lf 8412670172895966150788) (lf 1008922876307046484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 116010422517808) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 104457765847088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134610055) (lf 3424627) (lf 10134610055) (lf 10134610055)) (node (lf 92919873962120) (lf 116559775957020) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092016033906830) (lf 1144024269400817736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 8560036922513145774088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 43432789794823) (lf 819744752982736926) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638579221) (lf 864791194616905758) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826967) (lf 140752454746120) (lf 1826967) (lf 1826967)) (node (lf 8523849851) (lf 1071971070053826574) (lf 8523849851) (lf 8523849851))) (node (node (lf 3691241495) (lf 112163072270412) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 1135012670488936488) (lf 12953575607) (lf 12953575607)) (node (lf 141302345375905) (lf 14966587448) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293443) (lf 114361961283646) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 918828891647868944) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534404) (lf 918839889180065844) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789404873) (lf 14966980664) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 1099005860212703280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004101) (lf 3473791) (lf 13490004101) (lf 13490004101)) (node (lf 129204227498123) (lf 112163071557660) (lf 129204227498123) (lf 129204227498123)) (node (lf 132505178579089) (lf 1080987068757049440) (lf 132505178579089) (lf 132505178579089)) (node (lf 64329148440629) (lf 1098953083654176776) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9346855575561) (lf 1134993975838007326) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152566751396) (lf 8855337962174994251806) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007643) (lf 116007872856076) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347548) (lf 1071938082557001748) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10738647188) (lf 954873085252239432) (lf 10738647188) (lf 10738647188)) (node (lf 17114325151) (lf 1144013272942362676) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 950363985986175012) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 747687701318516772) (lf 3391773) (lf 3391773))) (node (node (lf 6641602578041397330052) (lf 8264961079325340647440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249747592) (lf 8265096207105371308084) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742763) (lf 140751649931332) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 1071984262045827128) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 140750642577476) (lf 90119)) (node (lf 1368103) (lf 918839886764146704) (lf 1368103) (lf 1368103)) (node (lf 5302214667) (lf 9298239976024551850036) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 134154580263028) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454313395251101828) (lf 107212047613968) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611226276) (lf 138551351017500) (lf 11611226276) (lf 11611226276)) (node (lf 8855446076609906966728) (lf 1144052856703139964) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 112434676543674628493180980) (lf 1044949471886901256) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1225005488064806924) (lf 1144021519011135528) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 31339772796967) (lf 8265060166213724373022) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 1004384090293698574) (lf 2056413) (lf 2056413)) (node (lf 140754468946140) (lf 114359142285332) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 2080612379) (lf 1080976073842098252) (lf 2080612379) (lf 2080612379)) (node (lf 140750441922720) (lf 954863188104085558) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925315) (lf 1044957720103157796) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 90163711967268) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 756691601501437980) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601103884) (lf 7600977392753112088630) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438291535) (lf 936825697433911304) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15944059559947) (lf 1135014318145765392) (lf 15944059559947) (lf 15944059559947)) (node (lf 130854635782310) (lf 1144046255204073500) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762974726248130400632900) (lf 9298239993616737894484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 114359947853836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 936836693155233928) (lf 878301994975412276) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974220062870) (lf 9372080983420424912926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 140751649488910) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 1044926383753330726) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777367054) (lf 1144052852273938499) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 1144024268058640456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 140751649685542) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 1044926379994775590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 57728186064937) (lf 954855485616750620) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322848423038629232654) (lf 9298167919530025418806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9372026984762366017742) (lf 1071944681372106760) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 774698310208405636) (lf 123158389325852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617462112403) (lf 1008900885134966814) (lf 100617462112403) (lf 100617462112403)) (node (lf 974931) (lf 950357387037261832) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 87970460139534) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 1008913531129298998) (lf 14295408787) (lf 14295408787)) (node (lf 137450900242586) (lf 7600878305864728363048) (lf 137450900242586) (lf 137450900242586)) (node (lf 1827023) (lf 140751649538068) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 17181179952) (lf 17248952513) (lf 17248952513))) (node (node (lf 123708011454623) (lf 7822131135164449013776) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893181639) (lf 1135039059036438640) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 127557509644336) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 130849266139184) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 105565196288028) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 1135019269169315916) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507124957392) (lf 1044909887320358920) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 113810124972175) (lf 900827138461597726) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639445) (lf 8855256897381701435422) (lf 3825639445) (lf 3825639445)) (node (lf 6510288981) (lf 122606285062156) (lf 6510288981) (lf 6510288981)) (node (lf 16980599019) (lf 801728704534691860) (lf 16980599019) (lf 16980599019))) (node (node (lf 1499287) (lf 116561320345684) (lf 1499287) (lf 1499287)) (node (lf 140200686117047) (lf 9298167911833444024360) (lf 140200686117047) (lf 140200686117047)) (node (lf 843877) (lf 14161281132) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 127557308776552) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927599102173218) (lf 1135001673762045968) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 110514274869385) (lf 1135012671294242868) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 130856044576824) (lf 15638241481) (lf 15638241481)) (node (lf 3424585) (lf 1098976173398360114) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1099005866386817128) (lf 1106053)) (node (lf 12282306727) (lf 1080969473349779472) (lf 12282306727) (lf 12282306727)) (node (lf 13758980235) (lf 918839889314283574) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 127558314983528) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885804043) (lf 810727101253836816) (lf 2885804043) (lf 2885804043)) (node (lf 11611177100) (lf 954875276826345500) (lf 11611177100) (lf 11611177100)) (node (lf 8855446076609906933904) (lf 9371873843126332932172) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662517) (lf 140751448113160) (lf 16443662517) (lf 16443662517))) (node (node (lf 88520417992845) (lf 12886310979) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638307680295) (lf 8855364983772758523934) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 1004392886386851854) (lf 1826971) (lf 1826971)) (node (lf 69826975227967) (lf 140747421351956) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302683) (lf 1008919579315667022) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 1144014372453990454) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 140751649669156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 801730897383931940) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 927828389891653660) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 9298077847537477845046) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192090831) (lf 936826796945555464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887580933094851559428) (lf 13087637532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695639569) (lf 864783498035396638) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206597) (lf 9372081019704308629600) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896951) (lf 114358604922892) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 107215270084660) (lf 10134659219) (lf 10134659219)) (node (lf 171527639580724) (lf 900814494748966952) (lf 171527639580724) (lf 171527639580724)) (node (lf 8389369885) (lf 950350790772703252) (lf 8389369885) (lf 8389369885)) (node (lf 17249067233) (lf 93469226172458) (lf 17249067233) (lf 17249067233))) (node (node (lf 105014166282395) (lf 94567663894544) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907571875973) (lf 1080976072298594380) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 950367284923760682) (lf 15369543845) (lf 15369543845)) (node (lf 3178801) (lf 1153029267886997542) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826477860678582308) (lf 1144006672784883740) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 131405666967751) (lf 9372080996614564446262) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913457) (lf 738665109437841416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828891648401540) (lf 878294296917508126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 6715425577628246376478) (lf 12282388627) (lf 12282388627)) (node (lf 974871) (lf 950367282642059272) (lf 974871) (lf 974871)) (node (lf 17248985321) (lf 140748226936846) (lf 17248985321) (lf 17248985321))) (node (node (lf 14295670933) (lf 1135007169977540662) (lf 14295670933) (lf 14295670933)) (node (lf 21207416884) (lf 9371765736944066543656) (lf 21207416884) (lf 21207416884)) (node (lf 1585320401457348696) (lf 122606687879206) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 107762877497400) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454609) (lf 9371657637358869921808) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893165191) (lf 7600878312461798129716) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 17181597744) (lf 1908841) (lf 1908841)) (node (lf 3277117) (lf 140750642249776) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342130965958639626) (lf 918834384642424860) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573265) (lf 1080977173152399438) (lf 123709085573265) (lf 123709085573265)) (node (lf 111830139851395719213236274) (lf 801715504221143048) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892706443) (lf 954870333990141982) (lf 13892706443) (lf 13892706443)) (node (lf 7852171301) (lf 927847086958428190) (lf 7852171301) (lf 7852171301)) (node (lf 1007709) (lf 116007872430092) (lf 1007709) (lf 1007709)) (node (lf 2089211) (lf 1098966279941685268) (lf 2089211) (lf 2089211))) (node (node (lf 12282224791) (lf 131954483134576) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 105565197271092) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 950350791846445092) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 127554087125096) (lf 3440913) (lf 3440913))) (node (node (lf 99517413531813) (lf 7822230214356251344912) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 9371846808334429126708) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145129) (lf 140751649882174) (lf 16175145129) (lf 16175145129)) (node (lf 3342667) (lf 1071954575231909938) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 140753461969006) (lf 1138823)) (node (lf 127005875314855) (lf 9371873810140984098832) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1080969475899916342) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 130856044576876) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624254603) (lf 105564056190992) (lf 13624254603) (lf 13624254603)) (node (lf 12819193999) (lf 1144027563506122780) (lf 12819193999) (lf 12819193999)) (node (lf 679955) (lf 9372081008709192351820) (lf 679955) (lf 679955)) (node (lf 16980549845) (lf 720654015100207116) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520417976457) (lf 113262785298510) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730988573316399126) (lf 8855392005370522796062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 950357387439915022) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 801730904363253796) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1946378253) (lf 1144030864524427348) (lf 1946378253) (lf 1946378253)) (node (lf 1663171) (lf 116561118855252) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 950357389050527782) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 1044925280483213348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 1134993975837704220) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989769924) (lf 8855364996966898057270) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175194319) (lf 738678308946083848) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797112474035109892) (lf 12886237212) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 167133284016144) (lf 9371702681051725103134) (lf 167133284016144) (lf 167133284016144)) (node (lf 1098999269653364884) (lf 1004380791356112904) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023667) (lf 1153029266142167052) (lf 2023667) (lf 2023667))) (node (node (lf 12013756563) (lf 1144013269854748707) (lf 12013756563) (lf 12013756563)) (node (lf 12819259547) (lf 1080958479844114472) (lf 12819259547) (lf 12819259547)) (node (lf 14832804045) (lf 950357387842568212) (lf 14832804045) (lf 14832804045)) (node (lf 141304358772929) (lf 140748898172970) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140627843104910) (lf 1008885487810871312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 1080977171810222158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 1071972721200316458) (lf 7047274535) (lf 7047274535)) (node (lf 3326257) (lf 1044932977064558640) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 109962706092060) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 1008916280579457096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662138928) (lf 747672308155727880) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 17043571204103) (lf 810734798842003486) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 8855247890182446678046) (lf 1482805) (lf 1482805)) (node (lf 1728663) (lf 116007604420616) (lf 1728663) (lf 1728663)) (node (lf 17181884648) (lf 114358739206158) (lf 17181884648) (lf 17181884648))) (node (node (lf 2080563219) (lf 1144021519950659638) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 954868685393788968) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345474257) (lf 122607493185586) (lf 141302345474257) (lf 141302345474257)) (node (lf 3252619) (lf 130852622024760) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 819749699845537808) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 9297978767246163886132) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 116011227922488) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3547567) (lf 134154378182704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (node (lf 15772000427) (lf 1080963973643681820) (lf 15772000427) (lf 15772000427)) (node (lf 114912724066449) (lf 1080980471687282772) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056519836713138) (lf 1044909887320424456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892837519) (lf 1080971123556745246) (lf 13892837519) (lf 13892837519)) (node (lf 134702322573461) (lf 1135012669817847838) (lf 134702322573461) (lf 134702322573461)) (node (lf 679963) (lf 116012436520972) (lf 679963) (lf 679963)) (node (lf 8389615733) (lf 114359141793812) (lf 8389615733) (lf 8389615733))) (node (node (lf 10805764233) (lf 138551552901244) (lf 10805764233) (lf 10805764233)) (node (lf 17114325151) (lf 1008905284121002036) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 90165523972132) (lf 1925349) (lf 1925349)) (node (lf 3227925) (lf 134151156957292) (lf 3227925) (lf 3227925))) (node (node (lf 125906229469349) (lf 7527091316375616405520) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747652) (lf 7822347327737772490804) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 116011630952516) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 134154378182712) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 140753461166188) (lf 1335435)) (node (lf 127005875298439) (lf 9298167898639304491024) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124504285601153092) (lf 8265042165009354391606) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826572574827) (lf 140753461993582) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476885643) (lf 954852740864573456) (lf 11476885643) (lf 11476885643)) (node (lf 16040583335) (lf 1144030862041055260) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 9372026966613175435342) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 747685508469276684) (lf 16443416757) (lf 16443416757))) (node (node (lf 720655664502898824) (lf 138551552737404) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855784546461073558) (lf 9298167906335885885470) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 116012436537358) (lf 6510321749) (lf 6510321749)) (node (lf 140204578889967) (lf 140748495519780) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 34636696838159) (lf 1144037463741677664) (lf 34636696838159) (lf 34636696838159)) (node (lf 55531042054213) (lf 139650863038590) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 1044951123167608870) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 1098992669294493732) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 105564390883356) (lf 31338833158153) (lf 31338833158153)) (node (lf 990904631520952460) (lf 8855392018564662329398) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773452495) (lf 87970057486344) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552835723) (lf 112163272884252) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920813158069854242) (lf 900814494077878302) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 729159) (lf 950350789967396872) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 1153052355886694412) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190509573) (lf 107215270101046) (lf 46731190509573) (lf 46731190509573)) (node (lf 104465551409306) (lf 7822230227550390878248) (lf 104465551409306) (lf 104465551409306)) (node (lf 778319) (lf 1044951121959649300) (lf 778319) (lf 778319)) (node (lf 141304224686305) (lf 127554087092272) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12953329823) (lf 6641539514444890226704) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 1135023665873649748) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 5570494512) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 107756703383600) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580068) (lf 123156845821980) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912858317001) (lf 927853686309896268) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363537) (lf 765686707202113544) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87420906365067) (lf 819741998096760862) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187621) (lf 7379517371482252951582) (lf 3557187621) (lf 3557187621)) (node (lf 2023623) (lf 1004380791624548364) (lf 2023623) (lf 2023623)) (node (lf 8523833459) (lf 140751448162318) (lf 8523833459) (lf 8523833459))) (node (node (lf 3691175943) (lf 112163273834572) (lf 3691175943) (lf 3691175943)) (node (lf 1581247) (lf 1144019869743693864) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 116011631378500) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 114362363936836) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 927836090902626320) (lf 1400995) (lf 1400995)) (node (lf 12101460469257547055112) (lf 927847088434823220) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257865) (lf 127557509644344) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 140753058463792) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11342585993) (lf 3506559) (lf 11342585993) (lf 11342585993)) (node (lf 1400971) (lf 113262583201820) (lf 1400971) (lf 1400971)) (node (lf 132506252353737) (lf 1135030264285593696) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329300565) (lf 140746615619592) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 26939175854093) (lf 1135014319085289502) (lf 26939175854093) (lf 26939175854093)) (node (lf 134152566751380) (lf 9298059819944828796958) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608356753915930) (lf 1098994316951322636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224768245) (lf 140747420860436) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10067542152) (lf 1135017070347386952) (lf 10067542152) (lf 10067542152)) (node (lf 141300197744801) (lf 105565331488822) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925351) (lf 950367284521107492) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 747687701855387684) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113757855906) (lf 8855256889685120040976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249731208) (lf 8855392017465150701620) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960523) (lf 140752455237700) (lf 7449960523) (lf 7449960523)) (node (lf 3457359) (lf 130849266565176) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 1153052359644790852) (lf 155655)) (node (lf 10846928731713944436742) (lf 927847086018904080) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291179273090748661770) (lf 9372026952319524274228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764498567338) (lf 17181597904) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1138699) (lf 734173610343907344) (lf 1138699) (lf 1138699)) (node (lf 95119165653132) (lf 139650862661660) (lf 95119165653132) (lf 95119165653132)) (node (lf 8265082710607389065360) (lf 9371873840927309676616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13724936101521842143284) (lf 114358336978952) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1225005488064806920) (lf 107214598930486) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 31339772796951) (lf 9298077834343338311710) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810587) (lf 87970460360718) (lf 1810587) (lf 1810587)) (node (lf 139105000128732) (lf 1044916484659019796) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2080595987) (lf 1135019269370642508) (lf 2080595987) (lf 2080595987)) (node (lf 140750441922720) (lf 1008906383632629814) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 116009483468836) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 114360215535652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 94568603435036) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 7822338321638029361206) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584177088541573222) (lf 1152998479547695112) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 15944059559941) (lf 1144021517400522768) (lf 15944059559941) (lf 15944059559941)) (node (lf 130853293572238) (lf 1144052852273938460) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762089264516544363790356) (lf 9372026969911710318676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 1044923083876270092) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 936836693155217544) (lf 105565196288035) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 810742502201393192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 140752454795278) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 91270203408422) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572064459407374) (lf 1144052856904466556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 927853684967718988) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 116009885630506) (lf 15638241445) (lf 15638241445)) (node (lf 3260715) (lf 140748628820006) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 1008898681950502940) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920488879339945998) (lf 9371954895824997842998) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 1098966279136378888) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 131954482479132) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 1080958479173025822) (lf 12148170899) (lf 12148170899)) (node (lf 679959) (lf 116007603994632) (lf 679959) (lf 679959)) (node (lf 17249001717) (lf 114359947870222) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283283) (lf 1080963977066709046) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372394033306) (lf 7822239234749645635624) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2089183) (lf 140752454844436) (lf 2089183) (lf 2089183)) (node (lf 17248821441) (lf 97867272749106) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 8264852992934283558928) (lf 12953329809) (lf 12953329809)) (node (lf 15503794375) (lf 1144046258291196016) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 127558314950704) (lf 16577781927) (lf 16577781927)) (node (lf 3326265) (lf 17180327984) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 163830118498314) (lf 954862082686615580) (lf 163830118498314) (lf 163830118498314)) (node (lf 132505178595529) (lf 1144026468424073292) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731804368) (lf 74774038839304) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892722831) (lf 918841536971112478) (lf 13892722831) (lf 13892722831)) (node (lf 7852204085) (lf 9297978755151535980574) (lf 7852204085) (lf 7852204085)) (node (lf 5973385289) (lf 1004392886252634124) (lf 5973385289) (lf 5973385289)) (node (lf 2072827) (lf 87970862792724) (lf 2072827) (lf 2072827))) (node (node (lf 10671546515) (lf 123158188548192) (lf 10671546515) (lf 10671546515)) (node (lf 12953575583) (lf 9371954888128416448552) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 134154579869812) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 13959954540) (lf 3293453) (lf 3293453))) (node (node (lf 10773348921001831055364) (lf 1144008873016803344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035271) (lf 1144019870549000244) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 134154579509304) (lf 15638241449) (lf 15638241449)) (node (lf 3457353) (lf 140749434191922) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 130855843250284) (lf 1138821)) (node (lf 11342766215) (lf 1135012668878323728) (lf 11342766215) (lf 11342766215)) (node (lf 15772278987) (lf 927847088569040950) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 1071984268823871592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 819734300642795536) (lf 9597722763) (lf 9597722763)) (node (lf 12819194023) (lf 1144026463994478620) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609772716176) (lf 9298113888429124780108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 139104664576213) (lf 1044909887589253128) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520417992841) (lf 13087801516) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638307680279) (lf 9298086841542593069086) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728715) (lf 950350790370050062) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 1153052356423565332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 1135020368882270286) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 109964049088584) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 140752454975524) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 9002812838871671652388) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 954849988058529820) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 9371864823832450269238) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194347) (lf 1152999579059339272) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000833945388945089052676) (lf 100066497314844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 167129056083984) (lf 7600815249972386922526) (lf 167129056083984) (lf 167129056083984)) (node (lf 134704470204565) (lf 9372081028500401651824) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 76973062094860) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 927848737702264884) (lf 10403094675) (lf 10403094675)) (node (lf 171527639580712) (lf 918828893258481704) (lf 171527639580712) (lf 171527639580712)) (node (lf 15101305045) (lf 950352989795991572) (lf 15101305045) (lf 15101305045)) (node (lf 17249067201) (lf 93469226237994) (lf 17249067201) (lf 17249067201))) (node (node (lf 105014166282383) (lf 819734300642738192) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 1135019267827138636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867796758692) (lf 116012436766762) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211569) (lf 93462246850602) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 89464347790445215167578120) (lf 98967589650460) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 114912858267791) (lf 918844288031883336) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 936838891573641224) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 107213927727134) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 864790095105261598) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038938879508502) (lf 116012436488200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140753999134952) (lf 936838891976294414) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136283269) (lf 1135014320695902262) (lf 117110136283269) (lf 117110136283269)) (node (lf 21207416860) (lf 900825489865244712) (lf 21207416860) (lf 21207416860)) (node (lf 1585320401457348696) (lf 116009886548010) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 13959954488) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079184) (lf 864783497095872528) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503777927) (lf 7822239241346715402292) (lf 15503777927) (lf 15503777927)) (node (lf 62129453998121) (lf 17181696048) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309885) (lf 127557308317744) (lf 3309885) (lf 3309885)))) (node (node (node (lf 11342520455) (lf 3473789) (lf 11342520455) (lf 11342520455)) (node (lf 1342130965958639626) (lf 927841584031383580) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178595473) (lf 1135020368680943694) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 936846588155150344) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671480967) (lf 1008913529518686238) (lf 10671480967) (lf 10671480967)) (node (lf 7852171285) (lf 954868684722700318) (lf 7852171285) (lf 7852171285)) (node (lf 761883) (lf 122604942196748) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 140748226986004) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 138551351017507) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 900818893063913524) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 1004393987374891044) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1071984265401319528) (lf 3457297) (lf 3457297))) (node (node (lf 95119098552453) (lf 8855247882485865283600) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455598217) (lf 7822338320538517733428) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 140752455188542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375437) (lf 140750642249784) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 140753864622196) (lf 1204359)) (node (lf 12282290311) (lf 8265096187314162008080) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710789) (lf 1135012671428460598) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 134154579509356) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10403045515) (lf 107215269789712) (lf 10403045515) (lf 10403045515)) (node (lf 16040583339) (lf 1008922871206674460) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 9298113889528636407886) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 936826797213990924) (lf 16980549813) (lf 16980549813))) (node (node (lf 114908697043081) (lf 123158389948512) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642841255) (lf 9298113863140357341214) (lf 105015642841255) (lf 105015642841255)) (node (lf 1663131) (lf 116008006647822) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 90170691354660) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1946329101) (lf 1144030866671910996) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 123158188621920) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 116009617260582) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 1071946878650089508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061861) (lf 1144001175226662940) (lf 31339370061861) (lf 31339370061861)) (node (lf 8117504253868195217548) (lf 9298086854736732602422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485263) (lf 747685508200841224) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9887797112474236461060) (lf 12885450780) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1369155862660448272) (lf 810742501530304542) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1098995421161226388) (lf 950340894362599432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089207) (lf 114358605414412) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 1144013269854871604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845889715) (lf 1135001675372658728) (lf 16845889715) (lf 16845889715)) (node (lf 16980353237) (lf 116008409301012) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 10737877040) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627843072142) (lf 1134986279256293392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 1135020367338766414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1098994318964588586) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 97863783039024) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 112161729380380) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 1080973874617516104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657386792527921200) (lf 747672308692598792) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 43431850270727) (lf 878300893987373086) (lf 43431850270727) (lf 43431850270727)) (node (lf 3825639475) (lf 9297969747952281223198) (lf 3825639475) (lf 3825639475)) (node (lf 1827015) (lf 1071972718918615048) (lf 1827015) (lf 1827015)) (node (lf 17181868264) (lf 1153029266276384782) (lf 17181868264) (lf 17181868264))) (node (node (lf 3691175955) (lf 109964049014856) (lf 3691175955) (lf 3691175955)) (node (lf 174826577117214) (lf 1008911880922333224) (lf 174826577117214) (lf 174826577117214)) (node (lf 123709890896033) (lf 10738098232) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260675) (lf 134151156957240) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 105564660170768) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 9371765743541136310324) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 116011630624824) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 17181573168) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 1135007169977434140) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353741) (lf 1135023667215827028) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007157) (lf 74774038904840) (lf 2007157) (lf 2007157))) (node (node (lf 7600770206283894702214) (lf 1134993975837745182) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322458773) (lf 1144019869072605214) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 1044951121422778380) (lf 1007691) (lf 1007691)) (node (lf 8389615725) (lf 1044916484390125588) (lf 8389615725) (lf 8389615725))) (node (node (lf 10805747849) (lf 139650862964862) (lf 10805747849) (lf 10805747849)) (node (lf 12819292319) (lf 1080962878159061044) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 116009483042852) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 17181180012) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 7600878292670588829712) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 9298086853637220974644) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1071972722945146948) (lf 7449976939) (lf 7449976939)) (node (lf 3359055) (lf 17181573176) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 140753863868524) (lf 1597579)) (node (lf 8486322021408760414342) (lf 9371954874934276915216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249052438445024641036) (lf 8855337975369133785142) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826572574823) (lf 140753462091886) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13624500363) (lf 954870333050617872) (lf 13624500363) (lf 13624500363)) (node (lf 16040386703) (lf 1135030259721961500) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 9372081009808703979598) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 87970325856268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674566190327676371080) (lf 139651064365182) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974220161190) (lf 9371954882630858309662) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 116008007073806) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 91270202916902) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960965571011592206) (lf 1135039060579942512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734143692805) (lf 918844286689706056) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 116009617686566) (lf 7852564517) (lf 7852564517)) (node (lf 3506473) (lf 140751448342564) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 900812289282998300) (lf 57728185999397) (lf 57728185999397)) (node (lf 990906280989720716) (lf 9298113876334496874550) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718439) (lf 114359947821064) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743109) (lf 113262784528412) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 918828892587393054) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 950352988990685192) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 747685508603494414) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 918841538581725238) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705614506) (lf 8855247895680004816936) (lf 137451705614506) (lf 137451705614506)) (node (lf 1040479) (lf 116008409726996) (lf 1040479) (lf 1040479)) (node (lf 141304224686273) (lf 10738303024) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15100813471) (lf 6715326490739862650896) (lf 15100813471) (lf 15100813471)) (node (lf 5302198343) (lf 1144030865128407124) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 14965735472) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 13959102512) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 131952938975260) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085573325) (lf 954875284074168396) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419314385) (lf 936842190108573704) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956875) (lf 878301993499017246) (lf 9731956875) (lf 9731956875)) (node (lf 3557187605) (lf 7600878300367170224158) (lf 3557187605) (lf 3557187605)) (node (lf 1630359) (lf 950340894631034892) (lf 1630359) (lf 1630359)) (node (lf 8523833451) (lf 1153052356020912142) (lf 8523833451) (lf 8523833451))) (node (node (lf 1237139) (lf 113262583898190) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 9371873823335123632168) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714698912) (lf 14966980768) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 1044942876427747396) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 954857688666898448) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123534344) (lf 954868686199095348) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638257833) (lf 127558314950712) (lf 15638257833) (lf 15638257833)) (node (lf 3293509) (lf 17180753968) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13490069641) (lf 3539327) (lf 13490069641) (lf 13490069641)) (node (lf 1925291) (lf 116561118134300) (lf 1925291) (lf 1925291)) (node (lf 123709085524113) (lf 1144037463540351072) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 936853185225015304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854089) (lf 1144021518340046878) (lf 26939175854089) (lf 26939175854089)) (node (lf 134152566636692) (lf 9371846796239801221150) (lf 134152566636692) (lf 134152566636692)) (node (lf 1827037) (lf 1099000914021089292) (lf 1827037) (lf 1827037)) (node (lf 1153060609606975708) (lf 1098959680723943444) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10738647176) (lf 1144024269602144328) (lf 10738647176) (lf 10738647176)) (node (lf 12953567392) (lf 900819992575541302) (lf 12953567392) (lf 12953567392)) (node (lf 1990887) (lf 116012436717604) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007))) (node (node (lf 8412490009117514285188) (lf 9297978747454954586128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 9298113875234985246772) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 14161674348) (lf 7449960491) (lf 7449960491)) (node (lf 3539279) (lf 17180753976) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3490133) (lf 127557308350568) (lf 155659)) (node (lf 10847144912192706764834) (lf 954868683783176208) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893214411) (lf 9372080995515052818484) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930667) (lf 17181696208) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 878288798419763216) (lf 1006739467) (lf 1006739467)) (node (lf 11611226252) (lf 954873077803057180) (lf 11611226252) (lf 11611226252)) (node (lf 8855378520966094717072) (lf 9298113886230101524552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549875) (lf 1071971069651173384) (lf 16980549875) (lf 16980549875))) (node (node (lf 1225005488064790536) (lf 12886310947) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 34638441930791) (lf 9371864810638310735902) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827019) (lf 122606285078542) (lf 1827019) (lf 1827019)) (node (lf 140754468896988) (lf 8781695095570539806740) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10671579283) (lf 1144026468625399884) (lf 10671579283) (lf 10671579283)) (node (lf 17181450400) (lf 1080963977670688822) (lf 17181450400) (lf 17181450400)) (node (lf 1990819) (lf 1071972720797663268) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 1044925280483147812) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 819741997224149020) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 8265060179407863906358) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995278) (lf 720654014831771656) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 42332338626565) (lf 107212987154460) (lf 42332338626565) (lf 42332338626565)) (node (lf 130854635782286) (lf 774711505487986718) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762974726248130400632852) (lf 9372081013107238862932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 87970326347788) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 105565197197364) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 819749701456150568) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369933) (lf 116009215361044) (lf 8389369933) (lf 8389369933)) (node (lf 17249067261) (lf 1071947981517602854) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357615255) (lf 711647907975233552) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377215173) (lf 954875282731991116) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 950357389318963242) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 1044926379994841126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 1080956277062172700) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339913230) (lf 9298239977124063477814) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 140748226887688) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891648401546) (lf 138551552344092) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 1135001674701570078) (lf 16308936883) (lf 16308936883)) (node (lf 974919) (lf 122604673761288) (lf 974919) (lf 974919)) (node (lf 16577896681) (lf 1044923084010487822) (lf 16577896681) (lf 16577896681))) (node (node (lf 12147925125) (lf 1080971125167358006) (lf 12147925125) (lf 12147925125)) (node (lf 8389042205) (lf 8264961092519480180776) (lf 8389042205) (lf 8389042205)) (node (lf 1826975) (lf 122606553661476) (lf 1826975) (lf 1826975)) (node (lf 141303419248833) (lf 1098976176351641650) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15100813457) (lf 8855148803294062952464) (lf 15100813457) (lf 15100813457)) (node (lf 13490512007) (lf 1144052855360962684) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 14160855088) (lf 15503777959) (lf 15503777959)) (node (lf 3178813) (lf 114361960480816) (lf 3178813) (lf 3178813)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 163834346430498) (lf 105565330522140) (lf 163834346430498) (lf 163834346430498)) (node (lf 114912858284177) (lf 954876383585796174) (lf 114912858284177) (lf 114912858284177)) (node (lf 140753663492304) (lf 1098953083654111240) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10671480971) (lf 927848736225869854) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 900825489194156062) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 950352989259120652) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 114359947919380) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282159251) (lf 123158390112352) (lf 12282159251) (lf 12282159251)) (node (lf 17114341567) (lf 9372080988917983051816) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 17181597856) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 130855843659886) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414891845003001860) (lf 6715425569931664982032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614601) (lf 7822320306140008218676) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 17181597752) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490121) (lf 1044932977333436466) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 134154378182764) (lf 1335429)) (node (lf 15503532199) (lf 1144019868133081104) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 954868686333313078) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 1099005866588143720) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 819734301515366416) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 954876376337989660) (lf 11476983951) (lf 11476983951)) (node (lf 696403) (lf 9371900864724097204300) (lf 696403) (lf 696403)) (node (lf 139104664576181) (lf 1153049057083326472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114908697059465) (lf 109964250415176) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 9371873817837565493278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 950352989393338382) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 747687708834709540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269899) (lf 1144027568137027662) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 112163072344140) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 950352991003951142) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 855774093315080228) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 1008893184392282140) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301325) (lf 7822347328837284118582) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194343) (lf 666607515399782408) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797105876965343236) (lf 107214597963804) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 167133284016168) (lf 8264898036627138740254) (lf 167133284016168) (lf 167133284016168)) (node (lf 1098999269653364932) (lf 950336496316022792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800631) (lf 140746883989516) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1008913530995081268) (lf 12013707411) (lf 12013707411)) (node (lf 171527639564328) (lf 954857690277511208) (lf 171527639564328) (lf 171527639564328)) (node (lf 15101305037) (lf 116008409235476) (lf 15101305037) (lf 15101305037)) (node (lf 141304358904033) (lf 114360619106346) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191075032088930599054) (lf 105562780172304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 1144026467081896012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1044951123436044330) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 1044928579018031146) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 100067101294620) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405666967695) (lf 927851487286640712) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657386792662171752) (lf 8560027915313891016712) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 17043571204107) (lf 810734797835231262) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308920467) (lf 7822230222052832739358) (lf 16308920467) (lf 16308920467)) (node (lf 1728711) (lf 122609506254856) (lf 1728711) (lf 1728711)) (node (lf 17181884660) (lf 114358739140622) (lf 17181884660) (lf 17181884660))) (node (node (lf 954862087049461892) (lf 1144014369366392867) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 173731159113756) (lf 918839888374759464) (lf 173731159113756) (lf 173731159113756)) (node (lf 193520556818524) (lf 14161281072) (lf 193520556818524) (lf 193520556818524)) (node (lf 3219847) (lf 127554087092280) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 7527028265980833103888) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 8264961099116549947444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040712) (lf 116010422566962) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244351) (lf 13959528496) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13490004103) (lf 3506557) (lf 13490004103) (lf 13490004103)) (node (lf 1417387) (lf 954863182198259740) (lf 1417387) (lf 1417387)) (node (lf 123709085556937) (lf 1144027567935701070) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 882780298319167496) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955783) (lf 1080950779503992862) (lf 113810124955783) (lf 113810124955783)) (node (lf 99517816152213) (lf 1008911880251244574) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 950367282910494732) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 738671706507608084) (lf 2056427) (lf 2056427))) (node (node (lf 10805764245) (lf 138551351337084) (lf 10805764245) (lf 10805764245)) (node (lf 1564831) (lf 918833291573428276) (lf 1564831) (lf 1564831)) (node (lf 106994141370981130044981282) (lf 950352990869733412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1099005863165591656) (lf 3522833) (lf 3522833))) (node (node (lf 125905692598437) (lf 9371756716550672252944) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595131529) (lf 9298077846437966217268) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 116012436979780) (lf 15638012073) (lf 15638012073)) (node (lf 3391821) (lf 127557308317752) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 140753058496616) (lf 1597575)) (node (lf 15503646887) (lf 9298113855443775946768) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 1144019870683217974) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 17181597804) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 1080980466318344220) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 9371900865823608832078) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 1152999579327774732) (lf 16443547861) (lf 16443547861))) (node (node (lf 114909770817677) (lf 131954482970736) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617327796375) (lf 9371900839435329765406) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056347) (lf 950363984509779982) (lf 2056347) (lf 2056347)) (node (lf 141304358985975) (lf 1044925284241702948) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10478164980977407000588) (lf 1080987068958376032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 131954281644144) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 122606687027238) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 1098968476816965668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 94569274605596) (lf 26940786647049) (lf 26940786647049)) (node (lf 936861435992506508) (lf 9371873831031705026614) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718443) (lf 765699906710355976) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743115) (lf 13087801372) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 819749700785061918) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 950349690455752712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 1071971069919608844) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1144021519816441908) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 1144008874627416104) (lf 12013887643) (lf 12013887643)) (node (lf 16980353229) (lf 950367283447365652) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 107762877497392) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140077751713934) (lf 1143993478645252112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 1144027566593523790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 140752455024682) (lf 16040927463) (lf 16040927463)) (node (lf 3227955) (lf 1071954575231434800) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 113261241024540) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 1135017070146060360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363561) (lf 936839991085285384) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43432789811215) (lf 819741997224189982) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 9371756724247253647390) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023647) (lf 1098994316682887176) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 114358739632142) (lf 2056315) (lf 2056315))) (node (node (lf 2080563207) (lf 109964250579016) (lf 2080563207) (lf 2080563207)) (node (lf 174830805049398) (lf 1080969474960392232) (lf 174830805049398) (lf 174830805049398)) (node (lf 141302345474209) (lf 14161281080) (lf 141302345474209) (lf 141302345474209)) (node (lf 3285391) (lf 17181179960) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 900814493138354192) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 900825490670551092) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 14161674296) (lf 16175145191) (lf 16175145191)) (node (lf 3195205) (lf 127550597431344) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342520453) (lf 3441023) (lf 11342520453) (lf 11342520453)) (node (lf 15772000427) (lf 109964048269340) (lf 15772000427) (lf 15772000427)) (node (lf 123709085556881) (lf 1144030866470584404) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727329415253) (lf 1071931485487300616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 99517749035156) (lf 7600959365160463040542) (lf 99517749035156) (lf 99517749035156)) (node (lf 614427) (lf 1044957718492545036) (lf 614427) (lf 614427)) (node (lf 8389566573) (lf 81371108605972) (lf 8389566573) (lf 8389566573))) (node (node (lf 87970997764232) (lf 139651064529022) (lf 87970997764232) (lf 87970997764232)) (node (lf 17114325175) (lf 1135006073687605300) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 122606552809508) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 140753461575790) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 7822239221555506102288) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044945627757707400) (lf 9371873829932193398836) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 1098994320709419076) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 127550597431352) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9372026932528314974224) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 9298059833138968330294) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826572574799) (lf 720652915320127496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 1144037459110920220) (lf 16040583311) (lf 16040583311)) (node (lf 48933972254741) (lf 9298167936022699835476) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 87970325921804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 936828446616682632) (lf 819754091852234787) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 9298239963929923944478) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389402717) (lf 122605076840462) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 91270202982438) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399830) (lf 1144046259834699888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 1080973873275338824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1071972720931880998) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 91263223595046) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 918826688060915740) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044923083607834632) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 116559171977244) (lf 112711552868493) (lf 112711552868493)) (node (lf 11289920812058490978322) (lf 927836091842150430) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729111) (lf 116007603929096) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 87970460073998) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182836931262867980292) (lf 927848737836482614) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 137451705614490) (lf 9297969753449839362088) (lf 137451705614490) (lf 137451705614490)) (node (lf 778271) (lf 1071972719723921428) (lf 778271) (lf 778271)) (node (lf 141304224555201) (lf 130852622024752) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 106113677910161) (lf 864777999537651728) (lf 106113677910161) (lf 106113677910161)) (node (lf 6912811079) (lf 1135030262943416416) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 116011630624816) (lf 16577847527) (lf 16577847527)) (node (lf 3178809) (lf 127550328602672) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580040) (lf 138550008840220) (lf 127554691580040) (lf 127554691580040)) (node (lf 132505178595533) (lf 1008918479602712652) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153054011731804368) (lf 74770549178376) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9731956871) (lf 105564056305694) (lf 9731956871) (lf 9731956871)) (node (lf 7852171315) (lf 7822239229252087496734) (lf 7852171315) (lf 7852171315)) (node (lf 2023575) (lf 1004384090159480844) (lf 2023575) (lf 2023575)) (node (lf 17114833147) (lf 738678309751390228) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302679) (lf 113262785462350) (lf 1302679) (lf 1302679)) (node (lf 17114341567) (lf 9298113868637915480104) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 127557510103144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 107762877825092) (lf 3178765) (lf 3178765))) (node (node (lf 29139809902597) (lf 1008900884195442704) (lf 29139809902597) (lf 29139809902597)) (node (lf 12101532535098123517960) (lf 1008911881727639604) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175145189) (lf 14160855096) (lf 16175145189) (lf 16175145189)) (node (lf 3375433) (lf 140753461166128) (lf 3375433) (lf 3375433)))) (node (node (node (lf 110512261177481) (lf 13087801379) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 123158187999260) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178546321) (lf 1135039060378615920) (lf 132505178546321) (lf 132505178546321)) (node (lf 64328208916533) (lf 936856483759947784) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 26939175837705) (lf 105564391890984) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 7600977379558972555294) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 140752454778892) (lf 1810643) (lf 1810643)) (node (lf 140754468946164) (lf 140747420925972) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10738630792) (lf 954875284275494988) (lf 10738630792) (lf 10738630792)) (node (lf 17181450430) (lf 918834391085056054) (lf 17181450430) (lf 17181450430)) (node (lf 1892547) (lf 122609506484260) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 1153012775078117412) (lf 3408159) (lf 3408159))) (node (node (lf 8412526037914533249156) (lf 9371765723749927010320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 9371900851529957670964) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 130856045379694) (lf 16846282987) (lf 16846282987)) (node (lf 3375445) (lf 114362363510852) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p32466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217414b828f0526409c72b8e7d11170abc855884490bb3984738827f1c4607ec0f5821f016638ac08f80fb11160ab43d5874d0f2a1a1472b82530522409c33189ec8d0b21140278e7d0d0a082242dc79510c61eac156430b83a2081c104830b009e39f41498e2a8d0b16d4342484583a20c1c10382050b6a013c74382971c551ed62d8875f8c9617423abc28d1cad1c1e42f883e87470e2c2cd84a107451bfe43187b48d0b0a5474346838a2610e20fdc1fb1ce11a0637f85030e0d19a671180b321310d3e02e84e0857f0e3c1dc42bd80c213820fdc8452172011c1c781fb1d123a1437b82bd0ebe165483e8e2301660afc72e868108260ee424e834f05de39b4334868310b61d4c3e4834a869f127474486f70b2a38c40ca834f0d0a1f22340c845217207ec7448e850dee165483e8e230166217473682ef1c6206541a787c90f961d4c3ab885b108218542b6868090bb21140fd8e891d0a1bdc15e875f0b2a02cc15b866910ba20fc3a9885b0d0121761c781fb1d123a1437b85951cc2075c6668ccf0c2a185c2f986450c9a409c74185b70b1617c435983e10ce6144c3738643052e114a422ce6103f63a2474286f7057a1d7c2ca907d1c4602cc0eb8e7f071600b420c88451c62010c0ff82ef1cda19a483f839f07a221743ab88410c2e191432690271d0616dc2f8485d9cfe41f47118e8503f63a242ca86f7057a1d7c05988451c62075c02181ff05de39b4334885ca0ff07ec7448e850dee165405987db0eae217642e8680908b1064016838b0dee16540ca84a1069e0e8c84487c8857b41f4842884500860af215fc1fb1d123a142ca907d04c60a1c84282bea0fb07ec74480b3007e211413f8e5d1d0a074c37b90a5167b425c1a546858ea6216c3424b338ace20f23afce85016639842d281f71d0619341218b3d16721d7c59f48459cc207ec74481d703fa16947418e850c9a090c37b8b3316522cd43afc73d0ccd0afe73f8e231cc23a1421b8419057e2cb483e902704520a7472b42bf8bf2074c3af41fb857e09bc0fd47618ec2159e43287ac83f716a405981d703f607f417a82f1004600fc7188e6d1c46065409383490f921d4c3b9813e857f16a405981d71cba074c15f81fb03fa0bd401f8e312132388a15fce5d03a616a40598e6103ae3a1485885f9050e00fc85281ff0f3e1e8c17a82f10e9a1d4c7188e711cda1eac41d87b7024e0acc84e82bf055e03dc17f83030ace090c72b86111d06104c2de80c5002608723afc0890832421c308475d853e38aa135c75d108902ce13580b2865b218c3ca426b83a639741378e7105a6075c8548e31008608042d4907e81670b4c19690b91cfe0e2c0eb8e85216a3a242ca90b70ebe09bc72e90bb03fe008c01f80431c4638c4044841904d602ca85dc32d216a3a243af826f1cba3a142ca8e610b4a3a0c32686f7206a20ec3a6879f214942e60eb80470b5607fa3afce8505a639840eb908503f607e473f85a5007e3a0c71184370c9a10645d5907d0ebe0a7433150b79d0a0b4c73081d70bea17e47438e5d04de42140fc8e7f007e388c21b8297083241f285ac2d303ae16a40ff8043215238c2858ce8521623982196c32d1cda0b5473847998ea61e62857d0b30bf21ea4418c56f0eba20c2196c2d303ae42a47188043065a08042d490aea16717e4133432d9ce242a471882d303ae0cb4811866f20fd0cb61378e5d043e0bfc852879f0e9a1efc19650b18c9a3a0c3658e8aa15f3a241728e70a15b0abc855c79510c61eaa10dc58b0042086c2c580210d8605b419150a985c639c2853c8330ba1429613390a38bf23a12850c797213f21943d0509ba1361ed284ec1270571426e3a687c7069142660ca80890692099484bc43d0f8d42561c780470b560ed2849c38f008e16ac1db509183a2081a15ece231c62065415e8e7e887b218c3cf42bd9d0a10dc20c8a54800b001415e4437887a140421b508f881610e2846c8430ecb20643b2508b8ec6422642f87d8a10f20ec135c74d0f3e09aa842c1d7008e16ac0fe5083907e420642f878ca0ff0b94744475f9cae172c116825f165902ce3af87d5016604f41d1482d8ea620b42b7507d9c4638ac08f80fb13b141ee296855ca0f3074c0278208a0ef21cc3be5075899a1e04430880aa0e701342d98208813b027428c4099813214623f2c8530fc941c62a0847d0ab941be2a0906d892a1382835c5410e82157a834c54108ba101c22950438a86410a833c3e109c141962ff8642a0c70d0c830c6ef0dda162a818d031036e417e0c480208c030e3c25685a7077117fe30085ff0a31417640e905b90d620023bdc525094a065c40188610ef5416629081970a96415e3bc886b103941561ff841ca0a7103c22c47178a8a138438b8518a0a30724514504f829605ea826c5430786101c22d8452a09709bc15350498dca411e1378340a08b150423190438786115a820c3c30a82118c22947218dd61c8281fc54108de14bc2ad503d8dca1c1281dc407086540e614b83409ca7394c72f82311cc540de387833d8f0a209443d433b867a145c19d50358bf2183a819c5b10bfa189a818c165030e06da817c0a9020540b60c581b0a05714e4271851b0a9940a60ac819ea04f3a1c74286491cc1024e04780930a3140960e98266a04704bc1685021839e079280fc03d0189) (ReplayFast.packedGroup 6 0x1f82736c48f1cbb138c253905d2055395e0cf84cb0e1d39361b8871e9c631bac35a85450e5a0d7c38f485d900221ac3bf484583761e7e0af81788c531ad42a285d70b161ba4314871c8f2b058c0bc47858d0e1a442c54779904a1e123aec351033d1d4e43587788e9f14c439b855e8ccb058c360831e8b8f1df443987768b8b057c8164411831e104428c45698a8241ea0f2c03303c9159e29983a50961158e20790408653171c2e284e086171bac360871e84cf07642e3875284cb09cc2c540039ce2099473e8e611d0a000c73680051c9a0c0411a85690f1621943e0832884cb0994002875d1c9909960018e6d000a39340e782671cae0a3414d82991cba3a1c71582690f46217c3c6826484cf000c73680051c9a0b6c1338e5d000a39342b485630f1238ac431829f0e9d099e0018e6d052a3a1c2da830b0f2a218c3c480031cda0014726826585b615a2065c5670f15000e0028e4d1cc2000c72e8e310f12218c3ca8e71019639f411a88450006397414880051c9a3984718878b10ca1eb4738823510b9081e18385b5040d000e7388e61000a393411a81cf04ce38c43c488630f3e000c1328e5701161992133c0051c9a073c74385fd04ce1e8c42f878d1c6339c40028e4d1cc208d41708568819739c40028e4d1cc208d40e783311cba0b842b4878910c61e7c7188e71000a3934730823505c239742b4878910c6073c14d80031cad031e063800d01953a16738800505c239323d0c6b50da109a62fe82688ad3001472681cf1d09158e02781cf0f4208242b1856903c63a2413447a1839e1e543cb886310ca1e243d081e30aca09a2742c1e30b323a1283cc05909c11f2e42487ca84d3022c13450278a5a12ca745c5ef0da1081e0e78223040d3a2621e87888fbb20643ee4e31a04e099a711c4310a3120de3238836999b0f1c010488b8bfa40923a7ce870b6a17f43a748378bea183a3dbc08701f602aa001c79f0f2a099c1328569000608223aece61046a39c23abc5a10be11d4e030821c8c0301143004665853a38aa002c6651cba428c002474d8c9a0aba30ac85f106d15ae0c7818d004107ee1ad833a800b39840fd800504a63a0c3328e5d03a6087c133879f0e9a1eac157864d1d0902ce0e99098800b07ec10f8e711cae185473e83070166199472e81d3000a081c2b587948e9f074c3ca879f0412000c1344615800a199472b8e5d03a607ec10f86151d0e17f43a78209000609a43cf874d0f5607ec10f885d1cc11d3e0fd821f1116398230ac6651cba074c85281fb000a199472b8e5d043e1e843a7879720f21d72002ce711cae18541838e7d060639b417f81fb000a07ac2da8e870ad2199472e81d30166075c14f8e2b011609a43cf874d1d0a1f1c3a982d10cde0d2c37b8e888ea704bc098817a8c2b07ec72b86651cba074c10f8615000641fc10246158cca39740e981fb043e15a4134879f0e9a1efc73880b30651001672b85b51d0e15a40fd8e710cca39740e9821f0166001401f81f11c463334044829f04d239f43cf83070ad500162b486651cba074c1338e71000a07ec10f80b30f3e15ae3a687bf065100163328e710ad2395c2da8e87060e39f472e81d3000a1d343cf826901161d72002ce6103ae07ec12f85a50402395c3ab8e31000a087c3d587c7055a42a407b81950186388a002c0051cda3a2c00681fb043e39840eb825f0b4a080417782f11c623a243a9879f0e9a1eac3e3883b055a03dc3db856b0ac6421c71580fb1c46032c2098e850dee1852854c0b30691421e059808d1c4619a60ca83488ad70014736800d03ae3a2c0fd825f0b4a0804332821f05de38c42b58e571cba074c33447b7801a075c74581fb04be169410080051cda0bbc718856b0cca395c72e81d3043e15a4334d0791c5602343344753810a199472e874b83a609922b5c0850cca39740e987970e9e1e848518268800b02143328e5d03a600143cb874f0f420992002c085000a19943a540058cca395c72e81d303f6087c05985690ad609a43d087a30e9e1d4c73887970f6e0c0c00282048e97395c72e81d303f6087c3a582069d1702143328e571cba074c0fd821f1d163a1414385f9011a09a471587a30f3241e283fc7970e9e1e848524e8b9d0a07ec10f86651cba074c042856904d21e7c3a687ab1cc20abc3e381eb01660a1c745808d01760a8471e837b17b218341a550278bfa3a1a3abc2ef1cda1d2e1818e708d0b1d2c00446658cca39f43ab81d10cca39f473881fb043e398414a82931c561a14445c7950e9a1eac42ed027055d199673881fb043e222c3a687950cca21164228e568ccb41fc332885d03f642a40fd82531d06421c73050a984162e1a332c1fb04a63a0c83f83510cca21747388e61060239b41788e891d0a193437b8b971786425e39c837ea10f0a443258e86a0ff222c3a6879503f639c410f88451cae094c1488662a0fb1914157488b8f56222c0fd821f1cc2024404b8e231c5639fe07d82ac91171eac0fd866503e2217410f8e61055e0ab481380f7052e030c71580fb1c45199642e81d70cca1694100803f199a0a5c1498e7d204e222a666ce2301663984715811f01f62742445c1fb0cca094c72b8e71043e222c730466590ba07ec0598e611d06097c1488e870c962dac5ba87430cc927b60c6833e90bb398473881fb043e)) (q (ReplayFast.packedGroup 6 0x35cc7dd824f1b760f542664d738be216945c685cb0952375c26683dd046e35ca7c7c6b90da2058c19182170dca2cd62f18b350a0a1c126ebc3bb09520f441de85f1172216942a184e11bae35d408c8237198935566aa8d591aae43842664dd38d2644cc2478b92898b0c9c5ca85210a7e153440f88610fc620744358801103621cc438877d03061ae42a58b970952067c26284c9099644cc38986d10c3e172c5c883690a860c8c6e984e1042e0f0c5c685f10b4a0f747c782371f71152e39a854b0d9d1d6600488190eb119961b6866489671a84259516984423cd23aec53f0d4e132c3ae831ea2cf274c0548b7ea2cb0bac7c851638a7e0d4c81451618b160b1c339515f891e04dc253515d82c62dea193c32722ae2ae28adc7d30edd1fd643987f4a2b31b9434a8700a2af15040de874ea2ab1cec88f50ed8a8206f48765153a18621323dcc4950f71436e24a90da8acf12542b351518ca621464298850a29f137c367514d8d6e175c366454b8a4214e43498b93091e138c899905d0a9544ce33a869322662e4a193d14b064d19961608664a2971b948a4c3712285451e37283732287151439386b50e3d0c9e1938b9aa20f1ae4160869505f60be488386d0a21b1254349853521b51ee6349910c8967125429a84b2864f2ae43dc836f0dca062c1a0854702be06dc19386b922850c9e372818b0682151c0af81b7012e0cfc484890d09522dec1938b6b0d2a0b140768021028e05ec01c82fc9ca73e8c1238e528f73062c372836f06821ee48a2c6b9227605ac8a1c28f06451ee65ca8b7b0d5e1b940c5833f056e12a42a385210a7a057c2e281b7037203344ea80f31722153c40d88730f721fd48a283110992111c221861f07fe450a8a2c5210a7a153c41387d30ede208c4128855019a44fc8a2810301522e3c8a08b970c3e194a8a2c2ab04562e5c0808735015242ec5c75143972e2e3c8a0c735217544fe0668233045a041289ec495096540de29e9036828b05340a28020a277151c0b5818b036d44e626e84db063d44de29a8704a26b02a40cb50c5880e146225ac2fd210a12d218ec5390a3e1b64862431b8636137c18e5037a06e067a899c13d094d0c2e1b6830aa2630db485b512f80fa05f2896c07300d20082895c48f072e128a894c8730f71449e1de912590e6202426651238d761afc2c5512189f242c288fc54108f6156a88ec2db1e29446e43c87fb90a61fea88cc5350e01445e063911381523aa2888c53f06a6444287bc0a91d4d439e2038450a18b1c3c862854ca07340e4871473f8e7e42d2816c54706e640b285ac5310abd12ce0a584b2966f126428c4b3586d20cfc1a082cd2151024e0498020966311b422b4b298d721b3a593c6d921612c9629784750ab51bf62ef86fd0b152a9e2878340946f0d441bf46fd8dc61bf2254cb29146e439c59b853d09521d1439c8b31166a148436c90b506f606ec553854f103621cc43890b1164e1ae40b18b25063d42d68738b37165212a439c8b350db228dc29e90b5154e060c8898b2706a643da889c16322022c9616083471649443e2a3910ea2231b6487bd0f7205112a651b9111154e060c25486cf0d722c9c8738b3706a62ca429e90290efa21cc40d911303922cc4290854ea22b139c2a55113870e2ca2888c4a90d9e2ca40dd84d709be443e1ae902ca21b14d4259510b81e606da884c619054d441e2d2814703f9441628285170e09409e24a90268f0f1f4c3c351038582440635c8369063d428e2a390a2a1ff14bc23b855ca1fb206c2a750fb861e1eee43087baa1f31adc359858aa1ef0cf485850f58a6243ce3728700a1e3151c1b7902ca1df151c876c36f0b894296852877ca1d71ba4373858aa1d312643738672a1cf38c459450e5892a12d2871c5450dd60dcc39250df892a437a870c3bb09c1437e29984b2a1bb125425950db874a12ba86cc3fd0875435e24a84aea1ab209441150d38b46400a868c54506f218c439146298bbe18a2867c6190ca543363208724895312a459450cb8d121a5c864c6370c7a162a863c68b0d32162a254c4a91c622cda85fc2c1067542f6160833ea0f714f483d50a590e6206a72bc53d1cad41ee2a6881b10e6395e3be88711cad39762a0907a81b7062406d81ae89532ca42548a36965f17a43694b2d86b60e02595c6d9218d12a685e8aa7214a2cbc247853d0cea14940c190bf1cba2cc42a0874f0e8a2cac59a855f0db214bc596838106a20d6459390290efa1dfc439886b0eee1ffc40981970952105c27d4e5da17e42f455390a5165e397409b813d164a1a540bc8b3502c61b6459390c7a05642c4862c81b218721cc4384e5da14a397459750bfa17a2a9c8528b2f0cea430c85f8b34a187072459884e30a4a123c36c902b10362074439886b10e2200485884a7164e04f41ac86b9164a43060b190b6a17f429459790bf03922cc285fc695164a04f472ec525091e19d472e50bda16a06ec59450bb8a6e1c0a85bc2c1063d42d685a85470b8942d61ae8b28a16314f435783530e1d42a613e858aa14b1a4c59a869b164a0d1c51b50a386d605ac816507b8a5a41ea84cc5410e9d421e1e183f8a0ff21ac434507b8e8a157a595c7450a4a123c09b81c90abe05e40bf85610a5e137c0328b2d0da6172c1f88b2b09ca0e5c2518e8987be3a1e4008e7d90d6) (ReplayFast.packedGroup 6 0x193a8bcc6eb0a8a40b48bbcab922eb060c0ac819f06a21bdc392913f8c32193a885cb99172a2e5c29c8b9b0e921b648a484df09ae1a9c35c870f0e1a2dec1a883530c3e2ae45c8818b221520260fc8b99171a2e543c68b970a561394883881d10d6209c3e9876f103e21843f18801103621cc3be84a90b9a14e424784a7026e04f45b588090d6a1bac3328b7b22ea44fa7ddc15f03723eec4ea51758d6a151409b8b9712122434254819503223ee455c8159033e0d4439286370c7a431c17e86d122df16942f8513f8dd615140bf8179205a01940a88ab907ba060c0cf83bd06a243345c84809973214ac5c684e5172a2e5c883881d10d6200424784a7027a2dac09b88270fa61dbc40f88610fc6208c4128855103621cc408853917361d2436c8195032213ec1fe88091f7245d455c4fb982be06e40bd89d500ca0aac083480982fe35a47b48ea9022a3ee23c6c78d17361f0635a87291c991e365ca84a903f22e342728b990a5614e42a688270fa61dbc40f88610fc6207443588691002206c439887110ae20444048645120e242c36c878d0f8219d433e8b6b0b8a45dc29c854702be062c0dc89d500ce439c2e582430da2041435380cd0e1e0d440db45c58db214e48b58b7b16561abc55c870f0a8e17123e0c6d909ca123c29584a709461be41a3819107360e5c27d85f70c2220ec41e886310ca20a43e0832b0d5e1c3c18083090cd613341df856e8f1b07e45cc86d9172a2e34272852b0a72153441387d30ede207c43087e3103621cc438878d0cea19f45b5916f227e45de55c818322eb3e54595917386a22dec860c6b9218144fe29c8b8d121212a42a3815f0372062c4ea806721ce172c36886a70d721adc3878351036e033489f80ed020a087411c8f7b1caa00e404150e789ca0f741ef83bb098e0ef41cb870d17222e3c30c845f21cd45be36c85391ab245ac5bd8b2b0d5e2ae438785c586a217128b5c16322051e360fc8b990db22e5425484e50a5614e42a688270fa61dbc40e886b10d2200440d88731022191424789071212129c25186f9068e06440ca813702760e541cd839716d613ec5c785f70c2220fc42f878d03d245ac8b789d5039a019c08091718a8e057c0c580cd06de06da8b7c1b908f22ae421b8b2b02262dec8b6c16302f545ae7aa8e9f02fe3c5434c803503f9455635a86298d9e1b4c34586289c9b15143758e4ca29319d436751359d0e0f62899c9d505563ab64ea8b9717322e3c063860d01523ab288cc5a3076140b60af902ca20f14e42a650fd880e14bc22e8432a1c3123c36c853d0e1e395c43a887310d61ffc433881309461be427d8395082a0ff42198b8ea1b31a4c88c46e18dc61b842c550b590c21f8a857c53122a941ee439853d10e21c3a838c5412169419e35c90298d2a1b3a7ddc2ab09ce019c2e683dd020a194c1dd83bd019a18642708b910a1a11627dccb9713aa0aac2a48b8d0916139c03385cd07ba041432983bb019a186422c4f95a0f612fc25e90369f1f1ae43694f81826e04f43dc8b929df71a5436a4dd981523a8a6ebc6c10a8a18641bb87249ba743642204d7f8fea1f7a667c48f09491dae27085bb0be11d3e3f188610ed50c9e1de83dc83f307e429883270dca12a439b915916d61d3c8a48b9a8e9f15043a781c713aa14c439b855b1afe2e5c1558ccf171a019c73481750f723bec09e8b92999f14fc81f8463171e2e4430f80d707fe40bc66784449b771f7c3b483dd020a041c1dd83bd019a02a45c89069171d35fe29f911f08d211d45c68b91171e019c06b83bd07fe02a40808443199f1fd43b44b358a5244d2427c861109d1e760e390708e17075c17c454b8da616ec27044af8e4e0f5635a86ce83f30c9c5ca8909030614fc372879d10e61df42628b7b220e1b941938183172a14fc3ce88730efa13145bd81630d72242425483d50a96138c2738b93171a125434985350f72052436884af03f20fac83383ef1afe08ec667454b8dca0c9c0c18b950a7e1e74439877d098a2dec35c852116d6153440e886b1002374c368881f10c21f8c2a5816310e22cd41a8870b0dca0c9c0c18b950a7e1e74439877d098a2dec484890d1f1d1c2e3728b8d0e160eec1de8b910a8613846aac4ff0e092cd63728327030613145bd86b90d9e1c9c5cd86d1172e058c484890d0a7e067c0d084c90996033438986190c3e2e441b48543063e0c8c16682170e16178c1e1858b081a11623cec52121f9131629f916320522e6c1a8914287ab2e5435c8163098a0f545cd830b8a8a1c9c18544c589c6139c5c98b8d092a1a4c29a84af0da2419c1f58dd887ab2dac35c8163098a0d44191821707aa132435c8b950a422dac193853f0a9a207443588011ba61b4440f88610fc61b94484890d166a1c2e2e586e5171a0f64382858d8a6e14d45c7839717250f5635c8b950a420c9c29f854d103a21ac4008dd30da2172c0b184c506a20c8c10b881f10c21f8c411882510aa152c5cb89071212242c48684a907aa131c38586ad0d52193c3298f8f171a17c41ee858d0b4a08dc8578f9505223e021eacb95064e1ae42a585210a7e153440d8873103a21ac4008dd3103e21843f18823104a1e744048163033235541ea81cc9ae741345c843d5864e14fc35c81631aaa1b442e58323042e080c484890d09523e3c5c685f10b46))) (q (q (ReplayFast.packedGroup 6 0x20bc2b7480f905615ba27dc81509f5203640b84fa9017204427d47eb902613ea266c80d09991fa640584cc8ee3203c26644058fd210123adc7eb080904a63b8812880131d6c00447558eaa00223a8c751001143fe29c9114a1d305640cfc53f033d436e29990daa1a7057c0d847138a7a1c4a866c54121fd1cfe2a0873e874700c41d1426983a609a2390c5450e41414e2a190528403075c10041ff83ae07fa1d8c38f07610ede1c783b68ce712643394135893604d20fec1d703f908760ec821c8abf15042af455d8a8215722adc5410ab512de24a84b68963125425843b3871e0eca1dac38f0769114e2a184528ac315042b043cf87220f3a22ac54308a911462a1845088af150c22b44598a861162392c5450e491c762a2871c85a30774168502383ba408a7dcc16302f906d62a381b4835f151c0d741b18a8e06c20d9c54703651c7e2a2871e8e4715143914f7386d644ea756c6df2285395e35d90e89b7703ac0104d73801a03d237ec6cf0daa453435986fc90e317a436841b78a8e06da437c60d202121a60ce84f70885208e3068f74900f0ffc20d4803880e10e23f1c5430786138225ac191092a1f8c5b5869b029612d2400c6d10b960f7c1ec8065077a05ec5c8815f15722c9c8668b9a8fe305e40bf84df00ca1b442e583de8fc707e41a38b988fb31b645cd40db8a8e036a3e9c3e909c11df61b5816b063d1dbe35c86b50ed72dec383d111173517162508dc8877339f45cc419183f22e6473e876b032207e41dc8707038e171481f8b99037a2ae43958b9b030644448b58b7a8e0f07e43b5819107722e5c5cc854d171e1714306847d1ec90ee648687410bd22c9423d86d50da6136c1f983f90b4e00ec1dc45c5972e07e489984a88a9b1504297846f0ab910562a0874108f615820c8c1f917322e4c3b58b9509c614e42958909121a12a42a6881b10e61df420a85c5026e04f45b581910a8a1ad4383876f0cea128436885db0bc643ac3e98ab9039a060c03e817b02a2134c0cf83510e4a18dc8b047d3972e12a40af81b902f627541f783f105563f223b7c76b172a14e40fc8b991726138c295854d103621cc3be84150952171409b8707172e209c3e9876f1046209442a881d10d62004247890909460e543ec8ab9039a060c03e817b02a213740b08163033e06741fb83f506a203342e585db08e608745c782a90c1a44fa3ecc137032a3ee2383cb9703f212a40bc817f02a2057c03e8ab913aa060c0ce82ab01ae03346b98eac8323171409e8b6b026e2e5c5ca84e3173214ac29c854d104e1f4c3b7881b10e62e6c2fb8137032a06443f18fb9157117de0bc879502be2dec5958ab88b8b2e5c5ca84e3173214ac29c854d1046209442a881d10d6200440d887310e21df424784a70cea19f45b5910b0d6a19943688b7b0b96129455c902d0372438c4ea86190556194a252c6eb0a8a14e48ba4415972a07e45cc8b930ed6138c29585390a9a207443588691002206c439881107a22424485890d0c8a17a42e284a5026e04f45b587f10e522e6c36c84150cea1b4426f84d109ae1a9c0bd831d00fa01e40378351039a40c40c580e700420b1409a44158276138c29c848f0a56128c37c81910b2e13ec20a85f7073e184438387d88fe3129409e8b6b026e17a4271852b0a72153441387d30ede24244868f8f0da645545bd84df09ae1a9c5cd8b2b02f60c7455c806500fa01e4037835113aa40c40ca80cd020112962f484e30a5614e42a688270fa61dbc40e886b1002206c4398871091e242448684a7094a19d41ca86d50da21ca426f84d709b61a9c35c8b9b07ee0fcc18e8b7b164e019403e807900de11c41a88ab913aa40c45c787e1819a02a408045c58ed617a40fc8b991726171409b81790f2a137c0af8b7b0da62ae459587e08b8b1dac2f481f917322e4c271852b0a72153440e886b1002206c4398871091e129c33a867d16d6171436a87e18e522e6a3c6c36b216d1dae5c9878d171a13940fc8b9909521fc45cb85cd0fc206f40e38ab913aa060c15580671b7621cc73e84a9171a071c4ea8067172e0aac0de8ab90a821f8c5cd86b50e561b4c3678dcb1cd216840b9876a8fc71b6488891731cad1f865c984a9171a07e45cc878d0fe22e5c2e6854109ca24343f088070e562e6c3f184130c1a0e5c7b591191ebd1f865c68b9917261fc45cb85cd09ca123c29588030e562e6c36c87e1094e04dc0bc879502be2dec55c884f830644423f1cb8f0a5e43fc2ae89d508ba0aac0338b91077a187c1ee8653109e1f8a403cb990cea2e5c2a08b8d0abe452436a852f0d6e2e3c2f8860d072e434a3f0c5cd0a822004403886b104a1f8443786f90c1a2e3c29790ff0aba275422e8067064e2e4273ec34716d5200e5cb8541171a2e4c5cc890d0abe14bc5c7860d072e3dac7b98f5f0b420ec23f8c52b0e8239f40e389d500ce2c945c780c7072e02a440188610fe2415475c84691721200e272848f0fc6200c1ef84a30b963eee33a86d4964b15045924e7d8e821504272906b0ac214bc2408469171e27545c8839700ce02a4404c3bd20aa0f6c73e87ee8f1b07e45cc8b8d172a1e345cb852b09ca441c41387d30ede207c43087e31046209442a881b10e621c43be84a90b9a14e4404867d16d6442c2a286b50dd619945bd91791f7645da8bdc6190dee) (ReplayFast.packedGroup 6 0x1ec3fa9077077a460a252cb9320a22e345ca84e30a36441c40e905b0d5604dc66784a70cea12942c6903c90af0b3433944a597262e5428d8b9709c6441c40e905b0d5604dc2538a511042214440d90c320ee2e64904867d0b962dac88586650d6a2dec2529031157120060548eb08d5729440c8915d00f60734036807702e61aac484890d10ae2e548288b8d172e2e4c271851b220e206c3fa8909121a2e441de9191088e0334400515d8d5629445ca8b9322ba03dc0e6815f02f54576271851b220e206c83b89d503722ae40c186b0a1c713740bd46b182f613148ae46ab94a20644484890d0d5605cc03d807700da07343588b9110af03cc400c36f10791d6e357918880131d6c00446b1972a2e5c5cc9051171a2e4c271851b220e206c86187f5121224341de86b117361b64903861f019a215a358c6b506e6438c41e8619019a111a355c17b0d56057c07b81cc8d5729440c88b9917262e5427189d503722ae40c1834716d62e5c10f9051171a146c883882110a2207c85a881b21861fd483b848f0a72242c4848907121a46cc0bd815109b2058c0cf8b7b06a22cac5cd86eb0e4a186431e86410c6e2e4486383bd088247ac40091250802172c1cd86ab0d62203c32987ad055947462f2858a9baf0ef406b88491bae132c8e850cf819a03f48678458a43716ac15f521989ba057c1fc847f039946ce35c86b523662dec1a98b9aa42f137c0be52158ff62082909c15f02f948462648442a41f0e541fb5051972a2e4c52881910102146c27185ef220e207482d91ab026e129c6678675072a41426ebd20d1736111c4248dd702b22dea906c61f088e1114264920b89ee0672904c67523d5481e86187f50db2187c38684c7088d46ae8d5817aa40b18f431b8784a4071d4c0cb520189b611628ffc0a9239547f62898704a3f70e5420e51f98ff621e43894e89872e148c7448ccea3ef186438651f58ce2408a8f9c63308a147c6220911b0e1947be85a83daa3db17bc8f5c6d50da21ad43a451ab89ba137c1fb91ab0da11d563e58754a3d31a4c86b51e78d360ee28f2c1370961478e289843aa3c31a5c1d390d6a3bf17bc2f283b4a3bb1a4c34051db81ae21221dcc3b914a14766375871ea3af1fec3c151d18dae1b7c8e88b9aa2bf19d48af51d58db21c328e9c5cb07b9474630f870ca39f172c1fb51cd807600d421b51cb8a521d4c3f7819709ee10722f3c5e7057d472627a870ca38f09ec1a051c587520fd28e1d077218644868909162a38317d42c785d30c2246fe4098834a37b062c0db51bb94a22e5c5cc89d5171e031c054860d1d691e3635c816b0f193a1e74384a2a3731e043fc88488c13182437c51a586a6469485851b7819a0dbc0db51b38d4e1ad48d951b58daa1b4439486a723670c745cd51ab8cea46aa8d8c40b086946be1de84428ba317444078834a35b00ec1d951ab872a128a8d4c4090a31469e3a08560a34314c48d0416782da059a8d2c87b0ef2068a8d1c7410ab5468639b855aa33f039422a519d8c66115282ed05d0945466e29091070306466640d90770339171e2e3819ca32f0e5c667841b232b1fcc4025193819a11128c8c61f228e2e6a8c7cccf20b6463640e9106a26b148c1cb9135199d2036406887aa317059401051898db21c3a8c3c51508b146163068650a307060c8c180a11071460e42480cd02354606353917f8b961b428bec5a7076904760c18839033a0284066811ca2f7186415ac40708a1032e81080cb056945de1ff8442a2eb13dc2215173a20e4174253516182ca04d28aad09505f945363ac8810a22b0d4488a51438b460ed289fc20b064544ee306864ea267082c12f511987fe110288ac20b21670b0418d44c5898a458c36f8b9aa13b1a6c34983b8a0e71a9c368505984160c6a828c5ef07ee136c3685031a2f6438a27dc3fd080e13ec5c887fb1e2f187c2204dd38b460ec2598c7510ec521ce35c86d090d700dc01d84b090d305b4432c05709c1218e1d690d690c321844318f17046a3d3a431c23904863c52430cf3b1e2208f479a485f8d3639f242cc52d0ab5215e484890d0e221c341a886af107a05ac5bd416782ce0082429c60d083611043fa87ec909714ec6e946298e5218a2424c53b10d120f62a390308ef7123c3bd48398a72416241bc51b1cd920be2a18b3083cb167c0f2482b8b1e20da414c1d521392096119907283a7074c8594819837a41420d0c53f034108160e882048aa314e42a842bb83aa0aea15cc1d5057108260e8820884db074c136439f87160e7a1d0c38b0741078e0e781e283d3073c0f444438a76110a253c48f094d128e24784a28a9f14e42a7470f8a7a1c3a0d2c53f0349067629f819c834714fc0d147118a7a1c42386c53d0e191c5629e8714889314ec22444478a76111a220c53b0881111629d844483cf073c0f341e1839e0782406c82510191dc641287708fcf20943f3475190be1d423b9c85f0ee5203e432880e8faf21943eb478b90ca1e2a409c86510791fce42987f28edb214c3b6466b90c219aa3f4c8610fd11e6e430879a8fd721ac3f5412990d604a23f7c86b0fdd202e43988128fa321cc405475b8fa21d6a40bc7d1109520563e88838880b206420247c390921f0a3bac8490ee915be431856e8d0b218c342466b90b219aa409c8570cd515be414856e9023)) (q (ReplayFast.packedGroup 6 0x2e6c36c911116f6058c35c84fb02f604dc2ab8347094e2dac3ff82f3222a41dc861875d0e1d155e0b1811d14a206f455c8183097e12f481b8351227d13ee08e81bd157229440c18b9917260644173858d173644445bd86b902c6020403b8b8d09ca0d1c5b58699076e18dc19082550da615642ab84fa8c6f04740de8ab914a2060c88882c116f513ee08e8a51032206f455c8183173244445bd8b93068e2dac88a86d9172e0b9c33a848f0a5614fc0e391bb21c2131c27d84328b1b04745288909121a1cac35a86d30bba1794875871d068e2dac31b90c685cf0b9c0b78b99023a29440de8ab903060d1c5b5858d173644448818b7a8b1b1cac1ea42e7973229440c882e702f60d1c5b59179023a29440de8ab903061b54368872b0d721daa173c11d14a206f455c818309be058c3678b7b0e561c1a08ec2e7023a242448686fd10be0b9c08e8b951732147c3558b8d09ce2944883881b20ee430c2c68efb02f1415e82b91068d571aac5cc885f023a02045288efb02fd407606b8ec490bf047442f890d12120b9c37ec5350d261bf277dc14b1cf916360a884df02be163455c8b9b0306067c1a88631120f1bac392485f97322e5428f901d171a139c883881b21861fd435582e7023a1254484890d0bd6241c5cd8a510b1a217c36891b509ae1adc8d983511572062c0db80cd01e62e441de84431df60ffc5c7853321ae14641d690608b1b058c0af858d16f54076355808105ce17b408e8a512432413c73e4ffd87861142173c11d05ce3c2e29a8693207917de036816102ed0b9e08e8b9923220b9a25ac4f508410b9e52884b50bee2e5c5cc811d21e645cc5c7860d213a407478590111ffa1b3c24682e709be01ec8278b6aa2e729448b98b988bef2e6408e85f72323052c8c1ce7d14a117de3a48b951732147c484890d14a212d487390f3171a139c87f881b20ee1fd48c185f702fe05e44ea807702a213740af815d157200848cd8665019a2e443209052a3072e5c5ca8b990a3e29448798b8d21fe2084428881f216a20743f784e7023a460c5c7860d213a437487291eb0a020e542e5842308360f6432780a907fe0eec30c89d5172211640888450a3072e64528811d22e7217c86f50f3896a047484e91eca1cf01b40b0817aa14f1acc339505180820eca81dc4df02f11fc62d383b68fc30ef488c44a58bd61b4a08ec4a5172a04743f087f117313e0628d84e3072e463a3f8c1371726146c27187f10cea45ca3f8c73514a206442f586d48fc304dc5c9851b09c645cc5c9867514a206442f5902b0da2207426f905b0fc11bf639a86fc8fc32e4c28d813709c6129c33a8909121a19f45288b6b032205040a385eb0da246d48d983511572062c314c1b707a7039c0768020823b2e4c8288b8d023a2e3c1cb8b950a36138c883881d20b6128c33a881f216a0f4c3f8411d823a12945ca8b930a36138c883881d20b63e0425386290d2a1f845b54f81823a129433a86298a6e1cd4879411d87a612948288b8d172a2e4c28d84e3173204745c78397220e206c40e90c320b618a4251411d87a612948288b951726138c28d910710362e645c68795023a2dec4ea903109c6146c883881b0fea41dc595815917361ca47b4845f172219961de91da8c532424486867d16d61e540bc8b7b0c52057c5cd858d964e2ae21e9c4a520a22e345ca8b930a36138c815881d103e416c85a866513aa16341e94efb82be0ff428a91b70885242e8f187048b1b1cd477d890b072a0e5c2c68b8f1f022e441de83dd00ca019c25485eb1f7705ec26f86d29f03117c81d490b8e6a0f7c48580670bd612a277dc7350b963bec5b58fbb0fc2129a485cefb16d6333c3f0cf8114a10f4e5cc8b9520a22e34252866513aa2e4c815882722b6207c85a881d20b6206c861851b09c6242448686ab043e17ac52881cd02be05ec032806d00ee241c5cd83d323060dbc5c787e11079241e39486b50da50f4e2a3902b103e42d440d90c30c8a14e436c90e70db20e6c1ce815f2056209c8ad881b2186207428d84e3091e14e44858909120e24341e9836f107a033408080a3232219d436886a70d7244943868b7b02b605542d88685214d464682d8195094d18a635a8628a307128c1ed86750776131c1de86d117221ad422f840708a22e6c30c91d48ccb2e4c815881b20ee06e45288ab90322460c3328b98905f18cc417518380f60d1c5b584e3121224340bd91b30c52058c5cd8b2b16f545e612b82fc8d5712d452845f780f605fa252c5f7094a2e548288b8d1726146c27190ff103a416c3558137199e129c2c686752079457630c861f1736452639386df22171ad438e46ab9726146c87f881b20ee1aac818c79f15711aae3ca8b7b098a060c52846658322060c03d86b08bef2e545c9851b20a22e3487f881d20b6206c86184a509c617dc55c815f02f204dc253902d221517de5ca9051171a2e5c2528b991726146c87f881b103a416c271881f216a1aac1cb8b8f023a2754410885120ee14e48d98a51068e2dac2fb8137094e48248a485cb0e9219948bc8b7a8bef060c27191b30f2a05e42fb8b7b02a22e6c874919b0dd60d4406b87250c822e4208ec11d14a22ae40c8815f1d6301ec0be46ab999e128c09b86750fe1047683b8b9309c629440c8807b02fa05fc0a881370d5604742308b908d57) (q (ReplayFast.packedGroup 6 0x499e4288820a4cb14d429b82bea4c7169c3405167a2ce293a930d15b104d497e0548106a4bb11742ad473f83921cfa3aec13d0eb93c6e16b8f1aa4b7020424552598032053a92bd0d7029d495601e814ea4a714b42af5251888a493e2749106a49b147488340e981de03a4010524b8082491a924c0fd1d95491e04680c484bb0a3c12e52458122031225bc043096d490e02180470961375e6eb9106a48310f4812523f96ee18345b751b5a36a207291ec51f220d13be3c187fb0f0214fc06b83bd0fd213bc22152038efe02a42949202a47713d422052398a0614141a0523784de0a0a5c8c3531722064291ac20f0b91103e2078020a467115c22a84dd0a2a06da918c0a91d5547d601e80410961417e1a091f5067506ce10682a082d306c40da81b302d2417a904c0dd01be00823c9c5d3102a1e4a0dfc1bf24112e4e0ac818306a62e4c0cf518d8fde4632917c513086548b60c581b2a4572e4c87452298e7a42ea913c6af063906c60c381650361489633e8836a2c3061c8b0522384de0a1a187c2df061d1d762718525220e207482d875ca44300d4062521f87fe111290ec26f067548660c682d0a42319c4168518b82d2462a78bc3ff077a3c5a905c347194d48261b280e1036947b61a38b14a24f14ec89351eb88fa15828f3c47b0ac1478e1b38722921b148c1cb890ca10342043b14201808616a410051db87ca13822ddc5bb0b7213828e9d1d308a5129e28d84a6a3a70a7c22851b58fde10828d9d1b3236941ee83d9106a3670b7c8d951b5a36a3d1a8ddc397199d46de045874aa36b0b6c78c51b385d63c4a8cbc35b208d46561378280a13f427c3d64e939d26389c07f8ebea32302047dc5183a2222ef25cac6b9172941ee83d881aa2f314dc2195173815220e28aec0f32099445690a8446a20717a41f950f3859a0b04352485d833e217425350e1807e030a84ec097004141c60798458a0631834210502f868e2dca77dc3590d720b04368831b05f60be402185a504a607f2750d1d7088d3a66280855a9cfb40ac6ebd1c3103535ce01d82be8e6309ec01047218e620d7c31887209737019c0824b998e8618ea5cbc7430dd12e563a18b2e972742948154b91867a1c4a5c7c11d0e3f1d14374c35b06fd1b9e39c863a87ab1c7c39183d50da61ba43738b8d8b6e16842c547bd8f7a1eec3bc8b7b90ee448255cc20b04b52946106825887ab1cb41ea49d58c822ed242fc0d724161112406c5ef0da51fe613e83408fb3035c080476f81ae06723b5c60d14a918ee1b0837e8c6b08dc7e243b98c7618d42c542e7872e04f43bd41918306458a08ec2e7023a42640c88b9923220ee2355c183033d0ee608e82e721321aac1dc472f879e1382355c11d0322179e296869b21b90646173811d032241c45cc8a511cfa179c08e82e70322157c2978b8f20e22e642b08b93028e1aac240847d172e2e341d9860d072e400a355c11d05ce157c2978b8f14a2445c4ea45e7823a0b9c0c8855f0a5e1fe20c8c2e7023a42643558b8f05ce2e642f38ab902be29440bc8e7d0322057c5c9852310be05f406d818900ca02044ea81af171a02a407484e5072e20245c845e79732294473e8b930d562e644068a51032204dc08e81470e5e2e442f38b8d07662e3c5cc82e7023a1dac3a08b968ed70e5c3068f5e8bcf118c04083c307ea179c1fc472f94a2060c5c78523091e0b9c08e83ff0e5e13943b58b8c8e5f14fc291848f023a1dbc5c68397232e333c30687ff172e1f4439787d88edf148c24782e7023a1dae040817d02c62dec3b5876e96d7035c8d7490d8946465421149098a4641548ca84a2901b1aac17387f9971e2e4c528819102fe01ec040807713aa031c5c683b301520e5c750476b8a7e1b644068b268d570b9c08e909905ce2e64355876b1572057c3fc918310bf24244868141028e2944010819100da05f23fcc15f05ce062407381ae8ed72e6408e8a510322060c1a38b6b0ed61dbe3958b9a8ed70474173852f0aba11745c890cd13aa035c2a68b8d077a11d45cb91110c3e2dec22391150ffa1e1c0d046ab97322e4c173903105ce04742a68b8d0a5e157422e8b91077a14ec272848f05ce04743ca872b16f62e6c0ac8b270d5e1fa443b458da0ee1fd4262d21103390b9e262858d23ba0b9a31bc3cb01e241a2262c11d05ce14c452881bd1572071c4ea8b93098a42bc39d8b8d164a156c5c780c708d202a41cb8b911d66035c1d98e97001635ca2abd02f0c921082262c637026e04745288b930a4a06f455c8183038e27545cb858d0d562e3c05481970eee41dc06382e703f213145bd86b91f1e1b3c2f785568d57047417385310ab62944292903f08ba2e345c884e50d561ffc3aec4a70e0f19d434046378b1a2e5c5c9811d14a2071c4ea8637171e031c0548e99023a29441738b93027a2dac358c53122b118de08e82e70a62156c52881bd1572060c0e389d5207e11745c68b9109ca035c31b46ab85ce04740de8ab9038e275483b87f52186375a31bc3bd22ba111c3fc87fd216a1e1c26286b116f601948e98f8e8b1b047439b82e78b1a479c173458d823a0b9c2968b9914a23bec86e4557971e2e4c5c683971d6613ee2d383b085cf04745288191173206f455c818305ce1d043b784a485cf0b9c33a8b99023a29440c88b930a5606f455c81830b1a) (ReplayFast.packedGroup 6 0x33c61c7839100fa0fd2676c38f0722440a672c49707221ae4671c16309c1217609e818310b9336e0f5826099b3256c1cb89629967261c4be83971329084e18d8211042615ac830833e976318642e58660957309bc14182f10675277629684b08fbb02a455e47c384160da4191473d895a0eda1bdc26f03ee0a02104c5dd23a100ce6b880330a16142426b84d9067e0bc4177817b25721b42019d2c706f60df46b885470e7a28943e180331ada12a4169850b0a120d0492087dd13ba3394676878f0411277607d80f9198206540ba8d308fbb344466d80ff032a32cc0ba8d028e7b4b1c1bd837d0f8600cc6b88d6d0952142c28485450fba060c39e85210a9e206c83b87f513ba035c0ce84c902b2111c22185fb07fe4aa45c5920d068249046858cdb2042347a4eec7dd0e7a14841bd8d710a9e206c83b85430a8a2edc0c890bd17011cf64ee87dd03064b1c1bd837f0f8603dc6b88d6d0952150439e92a917091cf62a085451782150c1a991111bd22efc39e848a93bb35c46b689db09511f766b88d6d09521f7452989db810217bc13047dd9ae20dec2a08a5b0a8a298493e881b20ee430c89090bd149d0dee3e180331ae235b425492c70fba0dec6718d511aba03ec92d8d070cba0a6412d47dd80664b1c6b885090a8a15042a384fd0fba2b245618a250a42277456084e3259e2b1c380867513b639b24eec033029635144edc19519fd1f763ee87c3006635c46b682d30a8615145308a5701ae0d446c68cff19e234946c18db7053e1e2470e843d0c424a2a3eed2c7070e1f0c0198dcd19fe03fc0ca8cd902ea35123e1cd711ada12a496385410f86277c0e292c28f8735c46b684a9258e135c2a284d90a8e1f0c0be8259209e07144ee89e51372082c4e98b2b2052278a3e1cd711ada12a42a185450a8e0194040807b13ae27944ed89b9077a139c4d585210306441c40d881f20ee42d48b183dd13a6172c55c40339ae235b425492c70a8a150426c8547259a0d443e18033258605e40be814b02121f744f28dfb13bd1f761a885430a8a151c5d88d91176e2afc5da87dd14ad36465d885450a8e36445648ac71582138c9674bb18a8615042a38ac31b222ec2019d2cd1ada4b1c6b8837b038a37346c680c70066381a6fdc9ab1372278c3eec521030637b2019c413039e150c2a0842d1c3237ec2cc803303ca1e443c587dd0f5a0e7c1e8907d09154b4e2a790a503411f0e6b88d6d09524b1c96687c306f61424969925b1ab91f0e28484fd0e051e3e3e1878ea5a71cf485d8387038a031a92dc5430a821364961925b02f94b3e1a8831d0d5e0d8455b52cda58e0df40e28d71259e00f4285850925994b3e963837f06fa35c46b684a905fa4b3c08992d18d960982967cd710a16142426c817b006a4b36061809106814aa610592a8a5971d0c1bf4d6d9ada32e496387bd255e0d8485e462d8c5e18b42c552c980ca041a963cd7102394b16177833ea587136475852c183ba076c1a143138d5e0c4a412c6050b1507460e88824a57f138c6eb52bd8226073295cc5a525714aee17a86d0a573095c01c81fca56f1b440bd92af84aa4aba959c50b0a12411a94ec27304e24ac494e821c9b7b09c40104d778b8608726b8c5090a16465c9594cc787fe1b6493c4cb9998e32e46b8823b198132e612082351971331e6de8d77046e331a95ac3f1010502ae05581e8a56709bc14392370a12142c137834305de150426c854725660734089817aa5671424285826f068648dc17784d902f1352e6a58d50a56315fc10c80209b2f16f410e4d9181ae341a6b6cd6d1b7a35c41118d909adb4ac46b682351b2d4ac611482211aed4abe2de92ad80aa0872955c5f904d9352e6a582291ab14aa626b84d906454a9e2fa8610a17b142c28490bca54b00dc041509fa13e0aca920c09724810cf619e8714a5470bc436852418a86151c1478259021a4902950c3d109054a7e2ee9081841e096a055d08101554a7600b858a9bdb1b647ca45b5809a16d267ec307212133de045826c8213150c2a3808d021133c669282931bd9337e2fe826c8213042492047938b26192c2d8879303c532c62d885d28b3b03dc062420983c2078c2ce8cfd0b2633dc2cf8cf1004a00bc658820919bd4a6e02a8020841312b41f7404f809e08222dac5b504114a6604680f4a52f013c2d98208a52b060c29081968f871f0c197529385e20d0a948c6d30d9e175c863526f8d3649ba947c2ef0685490602880f49bbb0abc92087aa9b0700ac0f047bd9b0637746de82391aed0c4e0ac83530f7a0c4a6c1cd831b8a08f46b84d83846a090c6c1508b847208fc72f40ad805a0e7c84580aca107018402d8452a043166481090830c2140860159020a51b0fb484a528b811209b2814c73920514a260e390cca50f07240bc5285838a0df2941c66f05a1491e01a8109248d47a629a91e8a5030eec30c845887df0fbc2d1803b076d49be0a590df24de4392486c4e5121902560968095004149fe273923ca4fb139c2a8527b8976132488390a5033d49e630f92770e1a12f42639107242a110293bc87910f61fec86a84410976441a93ac61f1e2e1abc8fc527389ce41ea938c5e50da149be35c81630da205ec936c03b0b460fbc1da4fef9fe23ef43268feea4d73dc479f864d1ed9032613f803f019149a608981190869))))) (q (q (q (ReplayFast.packedGroup 6 0x450274ace9501fe3b3a914c6e524514f3624d849905a1448638984c7224144ce2f59132a79709ec04f53c9880e4bca9e3c73922b140de3579036a78b0f0c22d83f8a7831a9c9acc5e30da1204633b867b102145d63fa907701ae068c0d084c922e90c963608377064a4d622f0c5e127814b7e1b4820b2412096418d825f05420b342d292dea7871ecc15853c18bb2162a9dfc17504bd04d6165813490d321a404152e183ba4b829dec06f02f54eee21b8439095a47f2251c51b09454b26964817aa4b7083492d53b980ca05ea9dbc4710cc543162a190c4875f0ebc25853b581ae48329d9c04304b14ec637b9010a5db03ac97653af89b6018a9d6c0d710bf217c2648446a7570aac0338e62a75320b43e753a780ce0f729d2c40708b63ff2927c78320ee1fec40d924f08854e8e28e9107103641dc3fa939e966f162c8308b36a74313b4883539f87fe131606b84c4a4a31e0c83b87fb10364942417c3c3105d4e7609b9056a3df47bc87f50578a42415c94a409389a60584049539b879213828fcc61f23f2446291dc4dd247601141fa53998b96193a8e3c56b238d4e5e8748b40a72b187c53d5393832a107a2fbc5f709620ebc0105391825e4e3e021814e8e7b011439e517d896245f486e538d877a49f49c5c81b0fea44629c4c36920954a2e0a0928aa70f09bc150404982920122192c1dd03b20c929c2d2670ca54ca61609328a70704ec8a6538183ea0a029bfc22b0b694df60ee81db06754dee34693588d431a8489b482f81ca20ba3f2c7e510414de6032813702fd4dde0ca8ea8a6eb2a149b9c34717c94dc61a38bdc87b70ef41ed536f854e4db602d821ca6d70d1c5eb53698ffa1e1c0ce51fb83d648da83cc3ff23f5017602e9078a6cf0144010477b81520e5c3bd528b831a4a2a9b2c077028e05fa9b1c42d20a14d8623b8568a38f471c01053518dd64d429afc60d178911d629784750ab94d763068b86a6b70dc490e532986d248728fad1f501890ea620d93290df101261d4886b23ea490c0245359a1924cb29abc06502ed10962128518a6ab11742ae535388fa15a2952c17d02f20c8c10a92a4a3df47bc40f53518c624cb29a7c44b09c14d36320932ca41f0eec9074ed184de48e2757ceaf1cd203e476852d781ae0ffc96b534b89321af4270534990d605ea9a3c6c106da241a9a2c3c308ce48ea34fc08102f51a3e34f868f0b154d0e43c87fb16d54d0609b82fca67f118c2ad52d7a5ae068a99ec619120d2dae1ff8b6aa67718344f153398786118c1fa533783ee0a0a666c39119994cd639d8702a6671da408253319db21564764532f877a47c2996c6c106ee1c92977c3c325dd4cae30686f8a6530e5433a8d90a64f11ac2b45325819a0a82991c69d0e094c861e5806289830ffc3fa87d10982446298fc03f25e94c761748f96a6370ca410e53199bee106470a531788b2196c229531589ea1072989c1630645486e023921aa4c7498c1d85311808607fa987c1f105f94c360f582fca61703c4031442383ae076c140421b83ba0b2c10d441f883e13a4211530983d60a021afc73306bd450e1f5914296c32d841558a18a493391c9248f42a60f0f1c03883f6a60b035c2215303841a097a980c21506453fee1e184589fef3f047fb864b1ff54bfe2d38041057d1c8e3608722a5fb082c15052fb878e0fe297cc675106d4bde13a8340a5eb16a40ff4b7b8f022dea979c3cb08b14bc613782a2a5df237422b92ed81e200821afc35f07014bae1b0837ca5d306740668458a5cf0e5c80052e580aa020a82ec39720ba441a971c45508b20f0c24652e183ae0bda96fc27d04f6086a96ec1f305f94b6e4358176a10f118c84352d987fe035c0ce92d7a3ae110a7ffd00f1e0612847ff44b589d612d296acfbd0ab23f12967c36921652ede5648bb701ae2792966cdc71c12192c70952c383d60962958c391092e1382954c0b7017a0082945c2c5026b057409a525d89a605e2405c80b0439496e0b08062a48307740ec8320a4770fe41fa913f8b460afa743c48f0a461faa456c8bf11820082305c8af115a00821ecce8707b10e66305839908353ac60b18eb0a0a70ddc3608163227d2376075905291b3236446e802091ef23dc47d8020a3a30dbc91651bb88c615728d2c60d1589463e235855ca2f3148c8dd479384721e4a89ac5211bad44c60ac91a49d131394744508b89ca44d2405c1d92561124e11e908a8253124c09444918922202a335c4910cd510161c684049c3b151470e473d8b4e1cf20f2c52f24b9032604880c8839f073c0f2512d89c6146c8c7510f82be443a100c2f50401395e1638e56a243187c91d8710881f115c22a83cb081d084e16081f303e2084a887c1bb221d440e1de8440a0fb1b04898485387fe149c4294cff884633fc815504f8316151c37285370a314026357870ea00f062c0d740db8372057c0be80db225939b61ff91ae9c3b125c1c88e198d6a1382703c3671d5937ee39c8de98d2a1a026dbc743070d245e48d89110c1a245a6c8c52d21ad36361c9839108d603942294d839226247430f89169adb1d14297855e99e311cc6784d5182e21382698d0071f9a19248044d25871e0e441fb419f8996067a681c4791a05347e372870290bb149442e4d118a8a125c1c88ce38d82338a681c38f072645e267fc7f31041) (ReplayFast.packedGroup 6 0x425aa48c18d2505523e5398521097e4662a46c0cd291a29cc290854f14e6060c40d907703420d44942548d81c22b8aa45c5bb0be15206137947886cf0d9ca40947886cf0d9c6095489a73e1dda1b3c3671882520e0e4835e86cf2b8c35a8c1306ce29cc29092850dd6241ca4189faa40b0d9c1ea5149a40a4522a43c3971f91521607091d0a907217c3208c32a90309bc5c3547f82ba05e2485c537121516462d48591067648e4178866f2172505aa3ec5a90b2151ee0ee81d9063551e60c586eb06e60d02a3bc7351a3d51d61bc80f30e4a144c28b845909ba06daa39c6b91f1e1b3c2d093fea0474f3481186710a3151c60ae814102f151be140811ca8db38744bb4e89a076485c09b80651d1151ae39c91dca8d31ce41c350f58e6e43d2047c08f0189519e0ee81db06894a960b192a4a63b057c0d741a589de0692835ce9d01f238e2671c54519c521960b08864815b106405640ab8b3202aa1e7c3e700ae0f3a049c15d012521a63a28f74882b3ee40b18179006e1ae42a0940f0e8241ac252841509fe21a20c4c189035d3bbe77782ed26393e2e1758f8aa8bf0b7c16d545d80de01e49aac0210ad64bda816c1b92059401e29b903c942f162c830868b058e429a503c15f037a401a4fbc7f5218644644f5c4c70e19270e35c831e9363058c18f489d8a5e4d5244dca07113a226c4d889eb13860d6416090b306764ca410b827d218e3bea4e1c9c313ed285629b93c6936326c450a8a16a1e71e547dc8037029d286635c835902c60c7c5948f8f0b4243ca50ac9c328ba27da4e1ca07221e270c4d8945f142a148471893f1143151962b885bd28c71a94368545f940e0724a2f89eb1362426450bc347142d51863599022a8bf281c3a28b2d140e37ec50b8e31143226c43a281c31386060c888863b13ed479e3a391e6a8bb1b9c503545b86c206ec1be4095812a06d21eac72d07a951560c59454a073062c37586b5207151660f5820904b5393635a872b1c99515e8d4858aa8ab0dbc82450b78d7242daa29d41910355146273865510aa43542a8544f82c201bc0be544d89a605ea8f7c4e7077a47ba435c86b22f90a160fb8285289702ec0608020904b125c24c850d0a1e2092a24d4491dca0b94775544985c60bb47aa4cf78bf233daa23c3eb0761511621e81d2a887099c10e805f09c151061ad921ca87f004c0068082a54f1924953543d801a09c40fe41e78446079a925d24b248e0fd2a1dc517036d068e0ac81a2a873071c2af5437999a008403783f4a86b0d4c93a51f1830e06ba261c60d07fe14ac30f86d90a7a0ef478b91f10fee130c3f787eb03261082a19c1c90abd4e7e3fa907703064e7a071c46b01c550c603e8533074a159c239804907ea050c66680b9236104fe093813ea85f0bcc811542d881a1162a15c64b0c9a406aa14c35b06f9509e40d94258c3e50628ccc1832332153aa11c097050d171e82b84bf0b8d50860c1922a8b8f060c2e39294a83f148494a8753103a153a8dac5272369507685c81ff0b4a0fda988ca73068e2f42969c18325a546d61ff860d236a153a96dd3a124c34984081409582fa05e4028803701293f8e01c8f978b4a07fa3ebc49b092a053a3cbc14925b506fe0af81be8b230bd498841d18b2207441cf87d70f2d3e360c586eb2071084e1ac821299fb08a467e42db85b63e341708fe285b70b5416d8f96a8371ae43e154198fea430c222541789621a92a0ac087015d504e7c18f93045a3deaa08c19514a91cbe194872ea7f718b433053f98fea41dc26253a18a3a153a9b4c84d10aa1fd486a854f0aa213a425d8440a10f17bc0409086a31f1b043924445888e111426391c881c7038c8c781c10a02141422984dd035d41d683a870f10ee21ec3f4877909e6069283ac4f909e241d40d24715a75a206c9fc93fa8893068c0d084c9099613dc27c844922361c5277ed17524a21db640d93a08aaf0ffc06b85290152060c0ce93690efe1e0c3f7876d0aad1c76375871c9ddf3bf41758eeea81f12048d3540d8a42441a87bc0c721ed3b2630f8ec8a817058c35c9404a2171b7c393864122154ba60a884dd25d1502607893c8a80f24e4920c1630d724902a02d04d274a0a7414f8322a35705cc0b791aa8cbf11c42f4865ea743068c0d084bf27414eb63fa9077275949463c192510ff612ec22353fb8a9e154427493faa807147c2a75305a2ea206c98248638d2e218a8c7c1c1231d129e27184a6826b063409a44a389c6128a42bc6bd10ad45e62729178a53b076494e421383ae084a173c4e505cd493e27380d7249d500620486049ccf1bdc73353ff8cde1a929fec2ab27db173408283dd019a47de1dd84c723ee116281bc159206d4c1606b93ed0aa213b427484bb0342475c98253fb897e4da29fcc4ed0a9d4da606b936908894fde35a93e4a7eb1ad49f9c64127c9217e06b93ed0a9e0d4440d872520ee1fd430c885ea7e3470c9ef524f877a493a9f7c5df0da14fb62a7917510354fae1b487c30646085404153e98c7e1162424c0d709ce43fc1de881b249e1fd442453e78c324f961b88906a7c716a435253e187922372747c0670b9a3a3a9efc81b0a9d4296852854ea7bb083c12f53db8bb61b4a9ecc2cb063d4f5e37686ef041241849eac6b70da14f4e1c9838f08754f4617286f884370b3410d53cf8dca)) (q (ReplayFast.packedGroup 6 0x1ccc3f1881d0ea6246c48c819d019a1164a168a5f0a02448c59a83a723c937665d58ac717762e745d08a5f03061d1c5df85210ace050c0a481370a660e940df89e3123624642a7941f1036028483b87f51bb211c422d8bc3176a1c5406b876f241a18640ac8bc7268e2e226ecd1b1286d2e763a38bbf24fa2e745d9cac71757443c08e4b9f829643925cec747177e06fc4f18a5f103e42d440d907709ce12540cc8ba5173a07345cf86b9283612a40338bab0b9617347c7874317852eae1ee8327077652945da4b9f903641dc48d8919171206449028bc6973b206c83b8b9d173d2e963a38bbf037e278c290815102c61ccc3558b8906a62f1a5cfc747177e06fc4f185210f2a05e45c4873303222f1a5cec747177e06fc29084e707a2052408e8e31178e375c5c481631f721ae49f549e186b24a124ecc16321e60b2c4e141bf823a06fc5c489d525d5275e942811c837f297c0df8ac710471d1c5df8521023a208c40d91c31c622f1a0dfc1bf023927560e2811c90471d1c2a78bbe8ffb052c619478782be06e48784747823a07243a38a5f104627523a3ca5f08ea503c5e190cd175a0f444eb872b178e1d1c3c38bb508d615a45dd83971eb652648288ee7032a3a8a3c3c3bd1e2e49d48fc87fd1712132c3c386ab21462b1a4ebd0cd175a11d41e8925317760e5ca548f6093ab278c2af852f222e2eb2434d0c30fea187c89047478e8e208e3a2811c8e8f1d1c41181c90239208e4f1855f0a5e2eb4063911314bd1d1e1a88747023a1d141c2474783960472399c4df02be2b1c37593e510be275223ac4750a9a047439f91e70e66295452f8a5d0c1a21a2399c54d1046031c39f91e70e8e275c399835f175d1cce0548ea91d4e1ccc9af8bc693af27644f289e10e663dd23a3c54d10461cfc8f3874713b2278499d88688e8f153439f8747221e46923a3c54d1046031c8f3873f0e8e058c8c8817d095201945cf89d717392e7e5cf87d917552e7e06b861f05564cca5cecba5173a2eca3a3d1e70a9a1d1c5c48bad17862e7c0ac855729112e7e4f18dd917592e7687b8bb4970f1fb42104823a6a6208a4ebc4631825208e2a6847d00fa05f491d817e8893187c22280d7089111d684c8ba1023a2e1c3a2852f173a11d44118b9e88eb1d04a07847513ae2e7488b8a52a2cf1ae43f150f78c1a43da7bad33b1ee91d1e0c180f7018e44445bf91671d521d1c9ae90f6a34b03dc0638ac70fba2af47548747234a3a9a60ecc1d170e14bc24341a589ca035c0d24ea1877a187c06b8ea10edd52262318bb49ae7060ca448b34965f447c23d85e9165e14b436a84db1ae552a6a4c91ad02fd529e0ec81d704b535ce1f983f90b4e35ca397c2bd0e5d0f662728397077a0f6287bc0f721ed50be337942ea49f140c302476d81ae493c8ba876ca94b150c27050a9a1520a9a1a2c27d0689447688e8f44a03f023480f438186b20e02a51c1c5135552861cb8a54a93f3e9c11c8f9ea93b067440d84bf220d481635a920490130e5c404549b846e3c3aa4cc0450765525e0e3940ea6674eb49995493885a450aa47c6b305a1514e0209338a7630f4c41e5187a10a43923e1c1630f8521f689c9187067d11163c3887d0f061fec06b861f08893a662318e991ff93a267449178896f011c25b51bd839a057c8de5311a31613823abc6b91f1e1d5c36741a582b21abc1a981a4888f0ef422352b7a8a640aa91ed1c91b8d3836324864d1c19472637b8dc8821709bc911810b054d440e8e49102a02b14dc68f4e898ffe1fd43f04c498d6a4762623d3b1202931060c58518987707ac8ca47d981524e7c3b487d898671a6c86f4c298026031260ec1c318271d142b04bd18a5202a482a4b878e8a157a571c1c7213129ce0a3807902f527ee0af836f2379251e34a9006928b1b5436785cb1d1112e660982850e3e31021b3c745070d0a1691e8c13050a0714539852129260d9c624910f15c60e1c1be873906a237b46234285970e524c4fd8a730a422f4460e90ff1036443c571835b0972523c41c8137050a430c4a2894704de0a9c15086190b864eb46198639187630a46234f9580ee05ea61dc367189225144a386d926221c3486386a7256d30a613792390676412481e818d0d1e4a0a332c0a124450a16a47815f15c60544539852113f62f4460e90ff103641dca4987f50cca30cc0ae816109ba12e4a4b87ef0a9225144a38839026e30a420384590c7218fc84b8c4726222e1c1378285142d30a660e8c29091a114c28083fd083a0e541cb84b118752f465e89097188d2f465398521292e1d4ca498367189214f44a289470db2443c5718f9506a2526461d848f068e1fac5e883fd293630cc82683c31852116459a86390c7e04dc5c390c705f60bf416381f70b15526ea49836718921b645398521221e2b8c7ca83510e2a18648258b86a9332e1c98891ff84de48e47fdc69b227912e6a4b8a730a42524c1b38c490a7a12fc25c84bd09ce138c60e8c3b23fe311c36c87eb0a9e0ff440d910f20ee430c571876f0e1a30cc30c8ffaa3ff29cc88691e90f7230a41ca813723fd525e40e8a73292b14842a7549394e6060c8878ae2a91b0ceca488340a47b304ca4689fb019a443c5719097188e48f4a47c0a124462e1a91eca730b8e04dca47923d2336209c0a8915b02f60194080509786b6) (ReplayFast.packedGroup 6 0xc3445e83850022007c00e801705e6035c18288d90736238c266830911e51336273855110361fd4861839d09d223f21cec6af09f90e6e45e82f301ae0c3400b8385060a160c2bf884b178e23cc465821d055613a447e86430c3e4da4793865304623d4a184cdb711c10c1600885770d7233940b18fb928360da49528d591aba0fc446590b71ac207fc11e8d4685e7005c1c2801d061a03d445e8d0719ca0bcc184830512a6341c6728ecb0e2a187c49d874309710c262a486b50dd6146c42f430585e6005c1c2801d061a03d46838ce5117a3b142a4857f060a122c5e3821d1d7a4c141838ec2860b3b2c3a1930506a625da179c017070a007418680f51a0e33940088585003e23643358e1d11fa0e742668c9b02f23b0c184830507363b0436a82f305a119ae00b8385003a0c3407a8d0719ca007c00888d902a21334274ce3111c1133600b8385003a03d468288bd0a7623f4357839d1096238c1de84e7099a44943fd881b235e13a487f439d91fa22f42c1857f11e6190c764439b90961cd447188fb09ce489a186c385117a43bc1c98497209e443c4b9910f02be51b488785490a36153c40d90c30a8e057c95886a717860e3c36c870f0e1a0d4430f91bd12d60334425830d116e258c754814b068e24aa186c93b09c6123c36c85490a36153c40d90c30e1a188c310870f0fea207c29d838910fe255c1de91af224a100c186815502b60e6c89691ef026e4ee21cdc39b073a1d648a688110cd522e630f86af0e19212e2388cec89fb187c8814385870a339427e81630d720e3c00883930aee0da43e190b703fe4a14425926919722402425c0110aee07fc67284fd071e007c6b490f321ae1b2c43089008c171734193438590961524008801f003a005c28d83851246232430583530d5e25e436c907b09ce22e24bcc5490a364afc4564923870a212c45e85830afe3b4c7668979129a340c32189229d9b26944bb8cf18e724052491c979124624ea4bcc18306a644d491584e719e225e2491c38f0022007c25c894d0c3e47a439c8537278e25040a78ecd12453b4e1c281830a92146c42588bd0b0615fc76986431e1a444425c893b06b6153c40d9207019a0a9c13789049e1b060c4a9854f02b2206c8cc9077019a43a41a88ee7854e09bc48e4ed3871e38ac48e838f1c56060c8888904870b152428d884b0f0e22f4008801f003a005c47e88d90d5e238476986d91dce23cc3a1898b11c6139c83d835107093b9e30f91d510f6435487f8cf111c53b4e47e88a7117a0e3c0088583003e15fc47d897b23d21ce429b8d03278e190c47988d5029e187c766c13d1e193aa629984b09097152428d8e31117a153c40d87f50d6a4f9430c838f19e2255c1de811d017e3aa4282884a9d530dc437585450726125c7688518870b07141c248b999e222e2753c0bf244524de290818301ae49449d6949c926324c430f89369c5711e405f84369c3f138c82e4dd9917a160c2bf86450c3e190c24490129aff1ad439691e285b70b6c7c582e505b5326e00880170bd617a4041817c978f02042f78d24973f1d0c1c3c1c5070d25ee1c78011003e007400b88eb23d223da28dc51b118614ac29288c692f30e3c4bc91e912f5146e28f851a972709041178fa4964b0714a34451b8a42146c456499182be38724c7c47b19d926363a08b24931711fc67648c7871e26648f48990915b0e3c008801f003a005c45691e9118d262635a872921a124b635c892c92bf1ae4958493f8dee106a473c69b173d22f64af88e7127e1b9c45e492d8a824ac2489c2571fc522f645e892c91cf22f448980110b0a007c2bb88e713161d140a7873f250e1a948a748e791ce38c44c748e79226262428d84e31bae443c47348bd917a263449f8359217a33924c6d10f11ce38c44c7891313122e4c38f898a92270e3c4c6869b21ae140c282919712252f0e35c8bc2931b0e3c8f4892d925a26325e1c54702d64ac2496c92d068e22f25dfc18324061aaa5ddc50f0a1213825dac4e7064d2ece50f8b2101ae326a5d6d261220d2e963a887ce974314d486b4b9d9da63b3411d8e2a818f045c0634b89902e1ea2395c72b0d99214e1de839710a52dde30c92e2958f028414347f381f6387a1edc3bd072e0ffc1ed8d7f088510763f9841c94bf052c0bc4a19846a3e924f1c5372189246630f89f690fb187c95b44a7894e06fa3a3c2231f7d1cce0b1941a894f1cfc08e43a78a2a10ca0dfc1bf1765092e1b9815f031640e40db41bf8e8e2efc1d3849d037e278c815881b20ee1fd43998b8904962ed408e84a7178e4ed43918bc290471af4166831e8e471d0c50c44a78e662e241d38747177e06fc4f1902b1036092c5da91750e2a186408e83510e5a1c8a125c733171204741ac83a70e8e2efc0df89e32056206c83b8a5f174a207c3cd881d20b612744118b77027a129c17282eb0cea286435c874328361b441918bc30952172c10182ab0495208e1ac90b305820cec89c8291051e1164289887c8e67208c52f43a7837e278c3a38bbf17562b1c6ec8bad2742206c1d38bb5273e297a1d3c747177e2eac5638dd9175a4e8440d8bbb173a2e8424a83a7178e470c5c4816322cd0e9e5d58ac7074e060c52f43a7837e278c5d58ac70e8e2efc6ec8bad2742206c83b8bbb173a2e841e1849519c62e2432081590a3a))) (q (q (ReplayFast.packedGroup 6 0x24bc9948914867b0d4c357833d032112f60858967064e23b445e8011003e231c4cc849d0e72230c2a8892f029e04f425e8ce5128605641a990150cd626022a8c739278e1a5483390290a6e453c4a1898102b20d4c2a881370cd72efc592889e8aa340ec0bd81c500ca1f6444f44bd8e723512193d0ed064d0e160e18db6864f042c887896685e72e5c4cb410b85e61e1c0854305a8324f7a0efc51d097a131c9c5910682170bcc0ef88bd0b0615fc18283850216260c1938643130e187c2a8881b2386506449e80cd271224422a8c54f0a4222ea193ce3112b5042e0ef82f3060a154408586b5117a0e3c1c88e3122964f9430c866b0c1a4e349b4832712ad19ae71889728aa3042c718896a8217042c4b58483838a50a2085c5830afe190c45e83850216120c28e854f10361fd490f80cd12ee470c49d93890239120e45e861f12ed0e0e03e817a8217160c2bf8643070a15441ad84830cd618346c189a502161ce41c1466b917a14742a7881d0fde0ffc21080a12446360a241c5830afe190c2a888bd071e0e44241938d134a25f4306900d26d23dc43278119239d154645e851d0612187c241854f103650648e180cd129a4e2448d44838a9222f41c783910e724da47bb90052026046408b84831d7610649cc83f6870b22f447288f311c238c447e8309164a23ea193c64f0b9601f41fb4305860a2e5c4704305917a077c179898b060a14ec5cb870f064e255c4ad897712760ef4273815906a61abc926881b20ee449427990e886bb090c11e8e48864f262c008857712ae256c2738ce502c64934a0d881f06d2240485a90b703fe32e43de830d80ca172c1934305860a2e7c4ad4305917a2e7c30c938d1316255a179c1df117a007400b82f3060a03d4186835d0aa20e1430c88bd0cd61ad439491d906a23bf447288fb243e4854a01466b8c3222f438a88e511f623f4274c6d909d10e161c288fb0eda4b2c4b94385870a19ac47e870f8d6a1ca438e466b8e1e4c14a01866b10351db61a893048e1f1f044c3466b86a24e7c45b87211dcd0e162a886d9070a4c14a01913106a2206c3fa866b20962dac4878905172a0472335cb9712b5154606b88e511f61f0447e86d909d218641c2c385119913a628e83ff24ee27dc386881b097a441a1c2c26f0022007c00e801727120a9c46c83510eb621ec86a940286bb0c3400b801d01ea0bcc2a488bd071e0e441ae84850bd20fdc032838501ae004400e80c5244623321c2c6f1070a23944bd851d09c6229c88380a9099b209c8ad8100870b1cd41c791e90de20e1445687d912fd0e16815881b275a1864330435d99da0d7406b8ec50e6a152437481cc86bb1bc41c78011003a23944bd88e3072e031440088a6861b22f4179835d070a0c341ae85490912005c00e80f5117a0bcc2c1857f09d23b6c39386431db2187c26688fc89d3152447984cd839a4072186c35d0a92122400b801d01ea22f4179830d0d6a1bac1c28ed7099a23cc4c1851d10bd13361c493050e2a0d4499e438991ca183447d438581ae2382186c5490912005c00e80f5117a0c341c2874910de3b6c06b88f286bb15242448017003a03d445e82f30b0615fc1ae8e310c860e2406b88e511e623f418488fa87133b5c76c8917071223cc4cf899d0db244c49c484b887131924767435d8e7215242448017003a03d445e82f31c623b6c06b88f31bb223f2182c1df117a0c140c5899107122e5c26686e503160d741a0833f0b0a007c6fd914505a113364d28985133a0ffc28e92790dae465c0df438983be264418288bd05e615241c78011072200744ad89730a3a47a44b180c5116e138c0549107103a209c3f7915b17a233644ab83890bd20fdc0328101019a0dbc1cdd1bd23a10e264bb88bd0b0615fc244864312d6187c75b4385934a1d246ec899c861b260c3a48dd9130d0c1637883050a9212241c78011003a26448878749200240440628eb90832256a182cb97117a262428f838f072215fc00b854f10361fd48618bc31276256c4bb875b0db227dc1a8811d0c3209bc15382a3019a087473685eb12ae0fdc128828285e7225488788990a3a429444c82f31142225445e8e31114a221c1868619070a0c144484385972a4e3444b430d86b6005c00e80f5054e09bc44442f3917a22642a4864509120bcc451860d061222947188f6513220732184c51d198d0bce2a4914b114a376439c889483bf0e140ef8895070a0bcc67888a285e70e1444a838505e6221c71888a5061222440b18ce50a160e4435c8bbb232e2222184cb2710f61de4182c19111050bce1c2910f1129077e45e83850a920e24008801d0aee005c18680f505e60c2418280d70a3607341cd88811192060c49b84cd260a153c8cc835b103605440ac815302ae4fe44a983570806339485b941b0f9e24c448181ff0ea2077c68544cd90961d0c4be8a370ed90e6e1c282f30a920c3418281cd06122e5c2a4851b117a035c1c887150c3e2314982919906a6054425c86b919ca2eec28591971b050c162a48385061a0bcc18488bd0022160c00f801d0afe005c47e830511e6190c30f93690736146c2a7881b104e1fd4861915b099a238c245839d1c02339446c44cd978e232c15586530b963494032810701424f4c46685030a0a465a1cdc54903990c2671881cc860b15245cb81cc85e7) (ReplayFast.packedGroup 6 0x84c14b811d1a2a0df407d94a28427076c30182131bb6126424b81eb03ee377c2c5864d0b863654116862d148d0c0e04482950049084e24c84970b6e16942c5404f8112009414885b30112009430181db0932125c027858b03e607dc2d288c50951013e044802505a6013c6958669032a00a43e687650f6e0a5c686404f8b6e23142d785b301120094169849711960a5c254885b032a0d2408e87c904261e645278cfd009e0c0c68b83311a25216e68080fb10b6013a465c08904de0092462c2290486366a2d9c0a1051616ca334c6691a55174e69e84191a6d16ce04480250c06076c17e82910166095624c8497171902ce12d82270951022605982630142174c04482f11a82143c27f8d3d0e0a0a1c0f340898b6602241698d2904aa1e2421e92ab1a7916ce2e98d34805700ac0148d28816716cc16980b31a6520a66f284a11ba9174e16980b28b67098c4624315845a360212ac02b046a0782017c0f701f6020c0288d00804b00946b785110a1e0c54947802f004a35bc18a85110a1e36c437b890e805f20a446583151b4a00946b7850f09fe36c46d4811d03d60954382870305e216cc3658daf048619345ab85d30b2632f40178b4c8ba736946d7864d004a35bc01f81d7092e125424d84cf00aa0084954808301760f4497f83f30ba6196c6d942559b4a00946b781d7092e126c5ac8243045209046d78d8f197a015445e92a91a1e095450648299a5a00946b7831512020bc46da8829122236ac25088cb1b4a075c287850d0932125c24a84cf09a613fc38281bf02f649740dd81c503d607dc45e8b1511362d7c68780d705563254651862d08b124460128d6f1196125490d842d1b59240e42087cb069520a66da86f71b610c06180909b1051240628785110685232e48088cb1b520a1c481490fa52636d2481cda5004a35bc95c84a9048636ba480c8cb19ce0c540128d6f09a207ac1288257120234b40ca92a31b1e36a426884d31b4e0c841818a4e920300946b784d12575232e18a80251ade2326288850f251e51322d9cda91b4e369426884d31b1e0c842c1c22906062d0218ac0251ade125424d938f09361264287851106860b4417f834106b20c546c7858319ce36a469682e3032a298a2c1cda51b5208a40128d6f1b6223244898daf0c9a16cc2c148c9804a35bc01f874d892a126c269814f02f5164e24a84cf07ee0fe4216921a855b125424d938e83c716a4368402f892a2322013c3d7004d00966d480251b1e369411a8593005e1e2c3d682ad1b4a09540f18d0e84ab03dc07d80fd19ce32f46d6803500aa095495a41e38532230a017cda5046a0b8401781e28b27369411a82e11b5e164c0f1878b0f5a1d346d848c987a20f5c6d593631b59231e28684cf0ab2121498b848c8f1f1344368402585c2088c3c78024918b144428782b70685079e37b81be804b0094017c5991b6100960f38025005e32f469681751a99230e2888aa6917b00d424b849b011a4d9a45dd09528fa435a456c4191bdd229e272912a9147315c1cb8c7485b7517c16d48a19dde0b8c17082e51de1227e22e81cc840b081485081d291331d2436587048ba7163c2d8882b237e174a055c02b015507461b98f8c804f009c0e84897811a508a44ac52123310f6629183d891131d04597488380da496a32fc7350cbd220628e8e1e8d631cdc358472b8d6a1caa43fcd8d0215218e29988628bef14cc2fb453b8a6a4eea260c53b0981215e28e8cfe909702fc14548018a624cd2223c70d2236111a3dec6b70b7a1b4a3bcc6b70bba1b4a3b6cf571e8609043a392af1c8d1d1e7a18f5704523ca238ec21706450ebe3768856847b14cc1d74233846608f472982430482396211ec2331caa3e7c1228fa6846708f4119822b045a39ca119c23d1cbe08cc7df423d845208c41178e62844f08f41139413045208c47c3423d8e3a527c11a823d1f451c767bd8f7904863df2113c221044e1d1a387d26b0e1e19243258f6a8e1f3cf43238f3a8b070abc85590908aff07d401044bd8a424b4a09dc64128e9029629280a50276065a1c4d1090e190cf686b82f509610c9e14b9478821712f45cb833d064e042c25e8e3111fa1d1445e85830afe23cc321861f071214bca19438991e61d1439f8388897b0c9c19e88e087130e2480d433d897a1c3c19e89768e1f12f408588bd1c6223240c1871d0e7e1c3c4c6898f130e25f41de92d9114a072ca07470f897a38c4085870f0e3b05440ac892d12a51c3e71884bd021623243a288bd286626944cf838f0a5a14bc4c3860d0aae22940e591eb19663d7a25ec10b0e3e12f2335c1cb23d512f608584bd0a5a258c45b8183117a14ec29889730db214bc4ad83ff1d0e21d43fb870f12d61d04a4b866a8e1f187c88c8551898e475225ec70902160c9c45e8583003a15fc00b84bd0aa21d044b586430c3e1c3c07a889501ae4cc2387c54119ca1e74944893b12ae50d44ad4551821650e425e85510cd722f444a80d7002e0c9c00e80f502160e3c335898d131e255c66c8ed48aa3042c2a888b68cd71c2445e85830afe25ac321861f1db915461c78d910d3624ac8f4834712e512f6085874528650cf6726810a8343060c0d042f38a6251da085c10b05e6266c718896685e7042c4b388bd067a187c179433d82160c9c47688c3097a1b6419e8943068e)) (q (ReplayFast.packedGroup 6 0x3d1a351cf45223a0b7416f8ee528fa3d52339cf4505c63b8a334c33b24220d022f9c5f31e2a0ba477245f385c20b8c76f45ed8a6e1c122e9d153230916ce0e2807302fd167e0b093bc86370b0410a831a8b330b1c33944cd8a66435a24bc497047609047c344979f7e08dc7c940958376057c04a90d28763133481543a389421be21cfc1bd0f3d0e2e17892f4862b165c016839e86071a1c33943018a6e10e2149c6d92261097635190dc84ab07640ed82a2833f51f40cf4207840e1a5c36642078b46168486b41e1837a157a0cfd0b90b52505a065c0431f2d02ce14081be815f07bc1414097833e4622044c36f0c51013e17282e3106d00be4568dfc8057081c169804b005e00ac05781e10f221d940278089004a076c050828b0952025c05980cb04ba095420c85d31bde065432e8a5c84bb12a424a85a304aa104c15883b11a7217b40ca8a5c84ab126424b90210be60822065c0a109fe143424a86491a7e37fc0ca830114aa02d421d80ff07de3352059c0a1051600ac24a8d3d032a37f405983ef0562334c20980ff016902ce24a8a590d9602aa04bc04b005e028414584a909fe0b4c01580af03c21e2c3d6804f011200940ed850d092e125424d80b31a7a384c70492cd04aa06543c98d1d14b2025c12e8051004200ec21d94a11be502ce025802f01420a2c25484ff040e0b4c01580af03c21e2c3d6804f011200940ed850d092e125424d84d30b32383412a811d019603dc05982fd04c20154146837d00ee1a7c01087f1012e10ec4638d1a840f013c169804b005e00ac0578089004a07843c887650f120cb46a18e1b032a1edc691828f0526368c6f582071bcd0c0624a8413083237d4158c5a3288d02be01780a1051602ba11cc28f04b502be017804f1b0e08e46c0864b1a5200ac0258089004a06540578d09051e02ca12ac0fb056102be07d80ae847300bc0278d871b0a192469480a1051606546c58a5d0cba35f20f4cb4316ba0d4c556402f805e013c0f48e0d259907a60f481eb005e012c02783010472297412a8660860307a40f5802f1a7638440ca8a5d04ab1d0c08e41e9805e012c02781e91a7638240ca8e0d04a907a6027804b005e07a412a8239832a34fc69e82390b62163c0f391bf0ebd095652386610e8628ea11cc4951a7e34f469b85b12436424c20983d1238107a632692cc815f1edc3b082b0815734f470a84a11be500be05082130096013c11c802f0ba6065405581e91be6513412b80ae83d310643248df48157291c0f58a5c805f013c02580a109fe1434109843b015600bc0ca8d3f196a34f432481e8847308e412b80a10426012c01785d3032a0954057c495148610641cb8dfd07e228f2017c2570072028427f850d042610ec025804f0156065469f8d3d1a6e349c2cb81e7005a20fc42190890eca0e7c1e8802f139e02bc08680871a0108e605084ff0a1a084c21d804b047232d46658cd3032a106405542398c8a028410981e9047209566f7865d1bf108e620c8dfd0cba385a0f4c0a109fe1434109843b0096013c05581951a7e34f40f48d370b2e079a0f4c0ff04d64f0a055ca3f03d62952025c04b04560884050850d092a13fc0f48d29015632dc6c283ef087635ec20c828b282107a6025822d045608a40278089004a076c0508497093634d46f18ddf198a376c014819500724ae41098dd50b2e079c42182710eca00843db80511a29012e0f4804b0142143424a84ff0472486c84982130872366c1f68245197508e60258d9d03d234ac014804f1b3e0b4c6cc85970832079c41f90890ee60e8c6d0819505e204fc6c941e9809635ac11a8d9483cf19242fa84190c2107562cb86108097012c0ea85bd03ce36041218d7483cf08d411c8dda83ab012c28881e7043e013c04480250a1e1344269828f051a1c940db81d5043a01540f4826f032a07f65278a6106a628920f4cd79046e33220eac04b05820bda025c089004a07a40f3821f03b60b4c0ca804b03aa0bc42d4943d04aa330c6628301051a33220eac19503b6126424b81d50b1650f412a8cd704e607f212ac497093600e494d41d589fe143c38281950142143424a85ab03ee10ec52c81bf14aa4c6425086f71be5049e37b8e0e809709041228255032a00a405082f11b9e376c0ea8127051e084c68a804b1ba9095612a8de48097021c02587b707162cc212ac4ff0a1e1c14050850d092a376c109843b1baa377c41486f708323232109c50d092a13fc90d909307d610e20f4c5bd03d209041228dda83d316f40f48cd1048633120fec495210a29642508cca83d315c410f8089004a076c24b849b007201546de81fc83cf0b4c044802503ce07a465a82411a6907a60ed8497093600e402a873083cf12540158d29047208dc69d8cb5051e0fbc6808d37010e03ec2cf81e90f221d942e980ae809f02240128213009e34a40f3822104a9079e109802b009e34a40f38d0105a607843c587ad1cfd09561488d2a83cf022414b8024809f02240128297009d02ae1108314809f02240128195009e079c1098089004a0b4c04380fb052235ac0558d9c83cf0a44686404f809e084c0158089004a076c30181e704420b4c0f0878b0f5a39fc68a41e7814234243db87630f32079c6c0822d252d079e28784ff04aa0a2c3828d8503ce3622109c04f060634d40448025032a) (q (ReplayFast.packedGroup 6 0x470c5ff457f82c618d4380824f0906226c9d080a9221e040c488941f026e209c8ad941b02f60194083857f068e328c1558b5e8aff2fec1558b3a820718d4380824f0906226c9d0881d20fe1fbc3a9881b218602a4887852925162604718810311d223ac5898b1515be2c5c8da860d0eb61b643578b0908422b041a886f923aa13dc33a861904de2cd4153813701d603c42bf82fc8207093c24189811c62060c31a87012742206c83b828512f20d6c3c6826f28820b1c0814285994e064461e41038e02226c054941f026e4b849d0881b273e208442885490a52040c0ac91c3112a32944ca8c97019a183497182a10c32170c31c86510b16431c96e8b6082071c0444d93a110422144413915b103a41fc2a48285187e30bc30686d90df219d417e81eb168a0aac0818651019a2dda4c0c16306b242da396c15903220d4c3578bbf0f020b7417190fa849f425c12743878e8a0e1a1b3c60d10ed093e718824f13021cb41b38c9e8e5b38c4127898106ce443c3968b109303443c4c0424f82c60d6485b89d90392093a4c2d2450505260e0b0817c93030724588872d193d0d1683083450b1516ce0a385b292ff002c614497d8c9a3d8a4bdc0a90a520ffc9cf8b86928302a496d478d8a2614548cb46358e3e18d2396cc39109e328232fc5b70da518d6209804b152a18d4678824f849e2fe231aca150826012c54a910f1622327c7188ca1109e30e49948bb887ab14dc8ac43638c3e111a127c347193d012e0258a7d00961c048878a2d0c6a226c1b18a6f06d2058c45f88c128361ae45cc83d514862a5c3738a9b05562a6436c94031036207c41390770fea430c85a915b276a2a3c2039405049e2a1a31ac36313c229ba1b1c363145a443c53e436394fa38c454d83530906226c98291c3151e206c93e8a87209a033489884eb0a9d093631a822683f30d8c3968c488097093432f804b15da1e347b9836902c61524a0d86b9216e1df4191829d268e07e43a4947283f351540fc478d95da1e343808bdd279e25024abc20b20b201ec16592df276645b205cc0b90816063c06e93ca8097093432f854900962bb4877878706de46f406680f30a42319c4ab94810239255e6398c77284e153a025c7010f824f3c2a4896112c62bb463a8c770a8e062c0af90ef0f0e0dbc8de889b019a03b40798c672806206c413941922b618644a08bdd251602240a3817b00ca01dc082810116a6012c98d92f10239197e126870112ae197a0f1c5a503c5255e2a4819902c60da485b86b9063e0b2c879897b0399197e1268701181e060c32f89570d6a4f9430c864118ce24dc44d897b9d4e047232fc65f229631da32fc5210d5e375c5c884e70c32314432f93a518e6187c63349799706460c0df4957981e31dc8888c7492830d1c63a424d849a1c02498c347037d245630c92f0918b1164085424d918a0d640b1910f216e270c16590f3049a2b3c37391ec849b058c1ac90b71c6209345ff86e72415093648a81c51136058c1ac86b90646080c85b85210f861b9c498854f1036207c41390770fea430c85a915b276a093436c834716762fcc1558407280a2f9c127c4e700ce4fb2126c5210a9e207c3cd8bfd192a2d7ca0282ab190e019c2e6824f05c20932498cca3068e2fea48ad2290e45232e203864124024f92462d10f1c62425c4658c3f132a2c5c4c98ca702b2060c4629403103641dc874819d06a20334942889b0ede2ef464b826f243a0a9c163892c918b38c446248cba12e443c5cb88cb2516245456f8b1511d223ac58986af0db20d6ca01881b218622e48ea8b090c322b041378917123524569458b97212e24541ad81fb12820a1461e92851136500c40d90770fea4ed46178b8304de48741638917125f246c496c63f125718e4491d3370b15246ea048dbb054d245e06093809197425c8878911172e425c46589158a421abc6eb884f1722139c65186190c3e321c9d28c9492232c541a38ace921f09cc14349018d6a1c92465cc3d068e2f32462c34717fd1c0662e88cb191a1c0454583471189232e3738701974e309462e88cb17da2404137835b24720cec37287390e02524482448cb84de0d6ca208ed1056e0d6c4658c8f278e323436c910f160244c418980cd04060a82480cc8d068e2a2a465ce3118b9231e9ec90f2918b2fb49948ba6917745dc45d84bb231922ee8bb920f20a922b6456833da12a0cf243bc6d90d5e05641a990b110ea21dc83f87bb0df24f4418743a98c3e1b64293860d07fe27dc3f688670751072e0e58e5c915b490c45d92f521b905de0de815f02ed229e29790c483f7076c0ee81fa90b7151c16893cd0ce23102421c03f1f2d20a61b7863324651fc66bb82a08f9b1b941a147ad8a02141404f479f84a616f49b647998c5a0a8a31ac7990c6a4abc3cf8fc504423ea23cfc22314311e667cc8f89048208a472892af1efd1e4e31a8f991f12090472846358c6a39ec11a8e688c6b08ec31a479187220e4c228810a8f170b144f6446d87220e4c085846d23e51dce29188a68c5b18cc085862c8ec31f5c6a8441f802a002c0a7416987a605a21b2c397083d02561b280948ebf0ca42dd82268e87003492c46878d0e1a442f593fa8d9b134c268831e8d7f03f474a463d8c7a1afc9f246a38a5e1572339c15911290b5635182d50ce60b841728f1328fa) (ReplayFast.packedGroup 6 0x32f602b906899771abc1b14cb98c7e48d265bc05300ae41ba50cc0f3143132ce0ac876e84e328f41388020996314b47fd4b618d5e2d82418c0d715b11f1641887c5065d329e2228190994b2bcc1a98c1496674d1c7b98619232520262918808947f4b84863416582ca47c2159c391072628fa0f3c5970c9203ec0f38b330565185e01694148c27107c87345658c26159430b4ca389be4eba048c09104fe4382650c6df2175327e1e8848c993700e497a43a78a0a0e9a341c5030d051c6e2ff85bf0e36190a64bc4291c4523162c28393081a231264ac17309c1323634486ce816b151c98840b1807e011c21d40018162000405a434f81ea32341a741af837a06ba647c8650105323602c80f4990f42b49bf48c5872223121dac3d1076930fe0288c3e97130fc45c440ad8b2e02b262ec3eb21292e2632c8b88989300d408a92b49883191c6584c3f821e020a5c4c5b704ae45ba4f5ccdf171240ca242c3d109091fde9ca8a84835f057c0d7477f95d2183457944c587fe13123b5ca5d0ed6129a3abc5290a56318a29fc3ff0c3e14f43f587f710ea27ac22044c58a7e1fac3bf87f709891c763de87568d871b0c38e4c3d825e495261ccbd9072e2f5a617cc55072e3182614c26f06d24bf45f347f18a86286a138c2710fe20a9a50dc23d150d24564cc8915062524464888a1a984b15ac010906125ed30061a9903697ff04f48bc4bfd8c3e487a5fdc4450c3e1dbc9da84cb0ff621e48ea4b9fa0c22e7a3bec45d22f51af635e82cd0ef92fe62d986d097e717049784915840624525f6c0a9169d1a7634e937a97cf0da413790490afe44124abc36912ad0b0e0a082c322c102260c5808897a3051c9874bcf83d6096a5e6c17504c12f0e80090511d7105de8d6949902ed2ef60668a06835f06bc0f04bb9a0f227725d3d32909712e7e1328340972b16dc978479183064b62207c791081d2e4634c9270905303cc41449c38a6e10ea376c39113850c5620c83148b331bb42cc4a7d812a29f2020c04129252e369be945c970715f4a324b77a6fa471a5b0c53d20e9024e26c809296bf1e4497747f39d2641ac07e87f296bb14b41458283012247d25a5cccd07f12d1607d8e2c968747ec5a54629a31618a2162c2c522c104d60a181348c57229c1e5856a850b18ac13b82849677150c361939a938715dc2c289c2868b0e441c988c486370da4a3d83af06d24b3c18d82170ad60d12543c56b150d2cc639b91dc965f18dc2b588a6964f071c9934b178d721ee40a1924102c647a4022838f0dca0da41918215238d0d1616092cf06d207641a24a8b8d36052c3fe88e702fe40ec545495f8216150c4af4b158d2e4fba589c62d21512c460a4817a8eb709bc3ad4b01868e2c024fbc07d0bd2438c4fb4a8f8d362a3a18fcd1124820c7a11ec14904792c2619d921906812c065e7884f18010c7e0b186b506da4d1c18f8323059a1ad42a284950c82432c20693590e5d2b7e1bb932d28f61032567c6890d2e2a6a560c69b227a239c35a86d10b461414281837128ce2ab2547d14f151d2ab672b8a9b881a4f92385c1dd0e1504ee35a813a952f1cbc9784a9589be3a2a01dc15f0d36052c473928b227a05ec1c78503007618a60c5836f0c512a3e34d814b11ce1ff40bd926d0da92a2e93686d08c53519c3144a87892a218c299906128ad29be0a1814907a5299635b90f920c246a2523ca47243d296686286ef20c243e49cd4a47a42a153a521c7270dbe436251fc453021528f60ec81db054128b686d85f0943306bc2ae43db89ca0f6a50ac10b2411263e4c782f88bbf490435c83af0da2177c2eb858b04ee16ca4fcc163220127de03e847f07f127b60e692a493b3037c90492a903ea46524e7c7351bd1271687c9290938718b41c99071021522264c68888936309bc0fa8282933b1ae44d849998d5e2e424cbc5c120c926568b584b893270dd418f8323058608549d8474f828e1d3a4c8c16100d205f2181c6e50d660b1c181474f83ea0bf21efc4e500ce17341cb925f0e9e0f7a4c7d15f05ed0ad622e82b49317062c1b7904692f303cc4fd491193f2213c4e248eb86d2231e0b186b9216e231a474c6b902c651cc18f48c1877a1fd48bb48bf8b9a0f7a3bdc4e50ef51d6e9b792f08e7f0ef484541b5828e3e520d8c52f08ba200a0b4c379036a06c40858168836b0de409d80f309be06d2390c035287e031231ac427085e14622d9c28310860a1a2bfc283263e0a1a206c64102164322193c6eb06f20c9c392439b826e06549644327864e0e6a0e8c6b503a106be28281ae870f04f4912424f86e60e6a081c26f0239025608188c1117e093c04a8a2c850b1034302424f8c6a1c04081824f0e7e2a5428e8e0715361b9c9f88a6e849f093c0818a99050a29bc2bf8a9b164e21ec86a83871b6d15fe390824e850b1c8c127c10315322a5c7188a9b049e226c1428a6f164e21ec86a9429070f040c31a870103924e8454a42858c6a1c040818e3115361b64306852702c61ae497581c9152a153ca0d881d1042290c83f885105561be432a867522fd093e0818a991c622a6c36c8a970c6a1c043068527038a0e1c54a8309151e4bac537835310ee1abc53292730b66093c5434103972e425c081424f80fa4d12081c24f221e18d438093a1103641dc08189111c6215fc1428347179a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c05d80f489fb441c413915b103e42d440d90c311b6235c55b878d09fa2b742a891fb155113f686187f510d249e427e840188020d5435686a9275118ee36c835b2516040c56d8af911c61abc45c870d15762bdc30c86168aa3019c9fe434585562e6a140c82722b6207c85a881b218605ec1cd80650c9a19242a883dc8167132c8cd405f81661ce41a2848300be0254290863b027a20dc027867505be0a043678eff28c23f9231dc7391c62138c4f78dd70c76279a059c095068a38c4241805f09c6148433d813d068e415c41b8a21014219d46eb893113fa09bc1ac86b924720cec05981630e661b44165891319da05ea33dc095068a38c4241805f09c614844f78dd713ce27442e8c6b904de1ccc2a5c57f17f10d1604a805f0206120c4dd813d068e272439c8707106d0a0639c8280861f0b9418743098aee231206cc0f10ba1017e5cb84831c62025427185210cf6060c815834501b2017c18489ff144248ac39c8a36861344d46fd89fc81b312e46eb8a1e80bf025427184830cf638c4290902b068a03644ff8159233603340c1922b06a2229440e905b0c12017c50889e5288209bc16382a1054e170c1848639218e162c1bd81f701424e7417e430994262b1c8da405f812a138c241867b1c621484815834501b227fc0ac919b019a060c9158351114a4a2c4f2944104de0a8448b91fb050609c4177805f00aa05ea06cc67b0a42138c81583452516207482d860920fe206c0c1848f0a9214e489a86d911221f444e983fd288209bc16380d913e6183418486f913ea19d4669854b0c324bb4971454b9042214440d90c323aa460489d40d989c644d481589d31036430c0c19077012e0d44448888f111a104c48b80d9125e27d206cc1830a4240ac40d8539091e1b643e8881d20fe0c9c82d90c309c6100c30f887d0802475406c854a868b207482d8609068919ee081867b1bf6272233dce310206272c4428887138e138c29086d9251626044de86af06b6441c40d90c3117247544e086191372185e13782a701e203ac4d88020868b0d6c8599329217e085c1488efb051e09f41a290c68c1307740eb898e85034be45944273828e07d40bd82fd006a431c13982808a971ab4354882d130a1d8c82b8617199d0c9e33d8608850b0a1467341038cfe443c193898912ee25d408189cf0e6a1bf45f2875d18ed0c9e19380f7221e15242a581d1049d19e634c82fc8a97443c33f897502b6152a305c0670c150c9e33f910f064e451c6664327a21e152433c86b5205a0c9a376c13d1f0119fe8878cd90e1219e6081836f26f917461e588828947019c45f430586a240220eac1e305f9056e8878cd88207040c8878d090f0e040c2a5910f0a421bb44fd8979019a056c53784a318da0c142a786191036209c3fa915b03aa17a42b385d118c50756887897918da12544fd80cd06de062c376815f0a8e315c73681d518c5128e0ad83470dda27ec53780cd12f2443c2908bdb0a9e0c1440d88270c321fd48ad84a30bd2159c5ec85d18152040403288ba8947443c4bc8bdb092a27ec066836f03161bb40af854717ae39b45ec81d58a66218c08e891b152d056e4fd80ed019a25e41b78645221e057c2a3852102b62f8c63a896d12e231b409e8837060a19d433f86790c32188c310882d0f461ebc08e902504de4bc401281d52636087c2f585d1055e3eba0eac6b910e21cba0add10f26e21b644fd80ed019a25e41b7818b0c8a443c0af854720560e1c40d8929124a2f6ca0c86190c4618845538bc90d5e05545eb811d04de4bc44c5905f0a1e1a7c98d4155a056207483f905b0ea6206c3fa84e3091e14848d78e6d224e13dc201815b02aa02943a88759107e204437c81d509452a9e4fd897906de062c887815f0a8e1ae43998323051e2a9c438857f02392a9e553872e8f0f040c887878713d2342e1a38a0c8207152c887815f25161bb4044814702f600e401a810328dd341609b93b90761152e887854b1a0a34269b98c829a0b443c6828be11a0f0d1c63f4d0593f603344bc910f292a206ca128bdb068e31b22a5d10f0a921d240af85470f0e4a2c0c589fb06de25e41e987f90216051c0bd80790072122c17e8e050a9628fa5d8ce8917621cfa4c2c1392705239e0a5869b11ce1ff48aa47d38d921f4a145c9850515340e87f85cd270933fe00f838f23d2053a67ecf1b1e9133c63238fd099db51f485c804324ad24c649889d08a0b4ddc776408f8a2a1414219808e99cf07bc2c54cd9a8aa0472646c6752681321e1158c86915b14b44564c418b1e3102142c6ef05092c4e0de921295db02545764a658d663232376c5890dd922ee28e88ba94b3150c52c4a3d947a2c4a48dc4d114c9095612a891a8d0f1cd4343462b872218aa1efc2ab07bd1d8601b8760913f045c44f454b8d6e152a5c1c6b71705291e28e8a4699ab166410486d087a703cc08583d299a707d417e803d05011fe637787f899a312cc639424d849a4ab43c94ccd8f0e283a556c6b515361a2c5564cc989423cda539c24304523c8a460c16314e5201646087ec883b201427b841c998f13ec6e986d4998b02a41b2c60d06c920262728808968b2d147124b6b877a2dac96b87fb099621e48c4486b82ea21aa661c6b902c60c825d1c6b902c61ccc1b4871d06452df65d18b7d109e06fa3fbc7f71501) (ReplayFast.packedGroup 6 0x34458684e30a42441c40d90c30d5e23ec1ad928b01aa2ac40f880d916ee23dc36b827b01d60e2206ac103002e025402f8b1f13022b940688b0d09c61484883882722b6206c86186af055607cc57d83c301aa13e43868619274a2c144a081bf019a1e3422c41f385560d6c2908d03068a06fc30c80cd2095035604a84e30a42017c883882110a2209c8ad881d20b6040c00b8b1f11f607ec1e181bf28521e341379441058e07a4582894122e6497c1cd90cf0b9646aa068c4e30a42441c4108851103a416c3a9881b21861fd408188f911ea187c43e88b9073a035406884f909ea1b7436d8afb08820f040f982ab037e2ac40f589da83e71944329858f0ade26143ea8ccf062a065a00bcb971c62005a019c2ab07b9005e019805f01ee025427181030a42441c40e905b0c12260412a835b002e12e44cf8bc502b209bca20919b058e03345d982a1054e170c4954017806609541ad852102060254271805f01ee441c40e905b130218240c18753014a206c83b801702aa07cc0ac919b0ede033414083c3209a2ebc4c3878d04de510422c82a1058e18fc31c858b06f607dc4bf89db04390a06945810b176e0a0464541f3971625444a78953185a09bca208357058e07a461b415589c61484883881d0fde05520f4c92d2749005e019825506b61524290809509c6017c07b9107103a416c4c086090fde206c83b81832516100c0ac922b23361dbc06681e9002e123415981f30f1a09bc9718453054218fc31c84db04ce431c66a41f396fa33145d740178066017c04a84e30a42441c40e905b0c12260412a81832516100c91581592336206c83b876f03d203341ad81f304de510415082c7054e170c31c801683e7017c04a84e30a42441c40e905b0c12060c91581592336206c83b876f03d203345be891d06b60aa430c863f0c72100486384a90dd20df466a86c921f24b740f98bcc8553101ca04845907920d6c945837f054e0aa413d821d03e200820f4c0cd06b6148402f80f7020632145db826f054e186420091fb03d1100e02f835b012a060c2718521220e20743a980a50fde206c5c58951129e30841378cc5185a245c1ab8c3708aa18642008b4286af41dc8ba93f90ede100c1ab815702a62e920aac0a90c1a12d40aa43dd80ce1734681928107b910061558d0284ab148404a84e300be441c4c0803310361fd483b81831bae1b6425c93b502aa095404a84e30a42441c40d90c320ee060c04b83510db2375c40e905b0c1210040598b7f127a510416384fd0c3218fc31c870d218e4f042c544fd84de0f0c27e44018c124a2c0858c2317020a06137840128810956019809500be060c36c852109c6441c40e905b1302375c25c81551036430c83b809706a2123c29c87eb07fa1824413915b103e42d4945828104aa09bca2089b1058e115430c863f0c721c34265919b019a0a8400bc923002e08740f5828288ab09bc97882a701d603c437e4255a5162df44828b7f0aa212a437480d903e200842b5827b0ff209541d1c6190c7e1c3486386a719a90a0604a805f03061b6429084e31bae12e40aa9107103a123c29c87eb07fa206c83b87f5276a430c04b835120b6182494580f70a92042c2458c2318322e041378ed1122e10e405080bb20ae008409b816121ce0a0c140859121263ffa059d3a5209a186406680b30e1905562718521220e207483f80a90c1a215c1d191728067017c04a84e302061484883881d103e1fbc82d90b50c1226041ad8033164223f4564826f28820b1c0aa8455125a0f0c0818ac904de13f615388dd0ba911560818ac904de23f429084e3220e207482d860925162c3c22a8401160d115605491b4880326c41aac283050e0bbc05d859f004105560818b21159209bc47e928b09c62bf46628b07122e24bc57e8b21161e182c8fd8ab28067260436c809509c61484883881d20b6206c861810302aa0d5425c86af0e1a1864479835b0c124a2c5628033285209bc97882a71362016c20085d486ab1b641ad8521012a138c02f9107103a416c304882110a241fc40d90c301ee040c19383550d5e22e4386861908aa0f0c9d288dd09fa1e3422c85d5a5164bc402d89b100422f1c40544fd89c61484883881d20fe1fbc0818abd0fba183442b84210df213dc250917288ab0d6c019928b02162afca14826f25e20a9c02d80f5001a10060468b771876143c6cb91ab26350d561e886d906b6430c94588db11ae2adc137827315ba0f0c1aa861925e20a9c46e805b136223621aac6d90e221c341aa86ad0d521f3c30a882d0c0e194432782ab0ba909ce861861f10d249e4200870c82ab1b641ad8521012a138c883881d20b6182440d90c32516040c31d827311e612e4357870d0c32055430b8ac482ab0254271852100be441c40d90c30db21abc3868619020623c4477835b1616188c3108155019a0a9c1378ac484e7017c04a84e30a42441c40d90c3103a41fc82d86090c761b641ad882722b6207c85a87ef01ee040c2a48327198a13f435788b90e1a186433d837f06b64a2c07b867f157a1234472878d25e21154228908301d613741e48273004119fe1ad928b080e50242a8867f04de4bc4153891701d61bf68fd880a8cff50241ad928b119a12a40f8873104a907c60f88bd100ee4b4233dc35b157e122c57f878d04de3b4415382a30872)) (q (ReplayFast.packedGroup 6 0xd6c0fd921d25960adc1848095011e32ac58d89151885023e082813903361d6c30c815311da2c645708b1d011e0aac3578b030ba647520a9c75b0c324874163818302a6213c4a184b9011e0aac5fd8c27186246141ef8639109a306c863858b2186178c83991d4833709bc35b92370b221b442de8b9482a731140ac8ca913364874163826f0eb6023c648855712563262047d21d058e4a2c13789171246243c1aa85730ff218e424583b7011d04a600b835b061104164888a1c818f031c068c6b926520342063c71f172e50a40dd8e31018e28bc5138a35146628c435786d92806206c1ad826f218622e48ea8a2b0c324bc43ad82a702520864075928b1362202a063ce3106220d6c137833b056e031c53a8aa5153a2a841a9831305564c141018fc715220a8422782a2818f0d6c137833b056e38c418880c714e22a7c18986d904064c9489840c786b609bc19d82b70f1a07ec71881050db2054c10181290626031c16388af097207cc04a84e32056206c40f8827104241dc3fa90c3216a456c42893b514da154453484fd03d218648c28a6a82a71b6415082a3019a18648988715097207cc536844f28063e847de882104624542082c51f04de2a8c0cd9403104e20848ad8851020a04a41938619053a1c54681865115262a248268152864f1d6c35b85bd15721b42094c26f06764acc094815517064db2082caa305420a8c0668619068a041438a86510ca62a240328a9302a6172c9e24311a85206ec4d389b5135a26cc4db8b2b06b60254184c0c702510aa63e9948a85031bac2b5834084e708c478e42558ac64882128c4dd02f907ce4d682ab0971066e4db82ab1545055e072810b13b105569e682a70542170c6bb9443002a523a0a9ca8d154618345524139868e2c0456840a596ca2abc5a38a45109e2d8a006c01d0026003400c80a4825309bc91c857f04de435c85c828281ab083c5f9409782961a6c4738097152a1a7a04bc2fd012e0bea063c35b23fd02ce72286f71c8102969be93548147042c0728308812f0bbc8c3405fa276499ca0140338fde04dc87283952725005e84b8009812a002409e84e3070e06fc00b866520ad005e04a8521001204f4271805f220e207482d8ccf072a0e1c0df881b218620dc33a82d3020638c4591835b0f1a09bc959833b2472005c57286af0066060427c90230cd21c34450801502ba18640bd92f104a22e0c10e403384de48e40818521220e20743a99173032e2c14050843a802f09bc39986b917f100265cb8e31002e002460380170012040c56a8521012a138c02f8dd717a6058c6019107103641dc3fa93b517ea209c8ad88eb0e661ae459f82ab03e62fa4a0283c30fc62fbc5dd85111b8202a48cb80c719d10026718809509c6148400b80a300122dd4602826f1bae054c25c4009812a017c0c1815509c61484883881d0ea602941ad881f216a206c894801701aa150c059800912662de449a8bf117aa1e34137942902b20cec8cd82b7279a033406980cf209a0a9c1508beb040600cc04b86850eb21efc3d3832f0e960c447d88fad0d4e112c07e8c951cb5025e09c8128801310fc04a805f0306138c2909107103a0d6c4108851103e41fc40d90c320ee123c29c8dd70db2025c5b48921123e0c9c3c68009019a034c067819b209647dc30c87e90d4e1ab43548157106e1be4303898482af19d437b93990da10026271919b02a20022059c0d5012a017c0c1815509c6005c399815716f22dbc36c84070165055e35c80d081671484883882722b6207c85a881b21862dbc25480b30aa22db206ac183012a138c290805f220e206c83b801701aa055c5fb8cb317a9055e883881b0fea41dc6eb93b51795035604a805f0306138c2909107103a1d4c052881b002e0bfc39980d527f22fec1c6893306ad035635c8b7101a309bc2a540a3802e040c56980a31c622b5a051c0170206148402f809509c6441c40d88d3119e1b6440e907f064e035455a835b04de0cec15b923925661e3446888d52186174456586af23aa186497882a704062e0c066936d014606043fc80af166d028e2718521220e206c86186af23aa186c30e86d9091e14e40aa87d101a2028c0ca8405102220da068c21f0a42138c883881d20fe0c9c40d9129175a034432481510df20c4433b87c482a71ccc35c854a81ab430c45c82728013138c29091071036060c29c848f0db21f440aa881d0ea60294861919b0996055c0a991d50bf60344051800881a3138c6828838802f38c45cb80d10306260400b928b00be02542718521220e206c83b8255195a2694625815923361dbc06680d3019e327406a8b6701b20a040f886e88503150c0fd835b16ee15ac01085030a261bbc13d809f054e028431f9057218e2cdc09b92dc81ab017c00b89a1134602542718521220e20743a980a5104e456c0f98c89209a324c06a917284ab0d6c1bf80171302148404a84e300be375c883881b20ee1fd425c93b5186a253486181fb06b64a2c12a8b4903e203645bb80210dae1bbc13d80eb07460a9a12ac0171302148404a84e300be375c883881b20ee1fd425c93b5186a25344a4894b030620743a980a5104e456c0fd82ab03e6307c0df826f28820b1c0f48c2b128245cc06980cf01ab0d2c09c875481a30d6c00b810316460dfc0818017012a017c58f898115ca) (ReplayFast.packedGroup 6 0x23c49381d703ba1a4c16d424d924e0d1c45942018cea0b6a0fdd35b0011042e047892703b60774459810b11be0d1c4b7818b0f99042e047892703ae077416d808f0402501c0ac88b3124e07f42c385790cea07ec08589610d4a071c09e885d0e6e224c2728bbf12aa40fc4ac41fb811e22cc493869303f508060ed81dd06a20cea0fec08f12c907ee1a3896e83ab108c00441c985060022085c5870af2426435240a3811e2f8200fc503245d007600881db21390046047801d0216028c23085890022007c0ea40a3814607f40e441d583f60aca051c1fd03aa028c3a48967003a042c4b5895b12ee22dc4b9886f0206119c470884f174624ea051c0a3003907f643f801c83ab11b400e41cb8dca2c220e4c38f23d2042c2a18ce512ce072c470893b12c60724885810a839725e4085408f811e00220e4ce7d12ed007600e81c5818606fe137800881870a1c004401d80220074062810b018625e42c2854319ca007c0e482d1039648741b881c519fe05fc0df8178838b004400e80c30b0a042c2a18ce5003e0724168921d06e225e40e241cb811e042c1c98391113e474c90e41c9821625e4008801d018a16242bb8aad128e0716008801d0186023c085854319ca22dc470893b12ee213c4b941c38cfa22020dfc15f021605cc44e851b0a863394047896712ee23849f8893a83770a24004411d881210ca06dcaad012f1a640ea401786d242fa004cb8f0012005c5b981c31782036c08e81fd170a443c0e58ac2802f2e3c00481c31782047416981c928d606ea004c09701b6047400b946b037e38c4004409781b6047404b801683771b9c5c780db023a005c5c28b730e722cb4372830901b604f408e8739171e005c0dd81c51586277c0ac8353177e42ec5d441fd930204720e5c84f1bf606fa004c009068e040c55a8b79109e2da20e4c1bf171e40bc06d41c39c62047206dc0db06a2275c0e140db823a38c408e81cb14a6036c0df87390401036e0e48a5b0a3e093418481cb14a6298408e8009149e0c940fe8a5d038622ac45480db151650c45128a4d06ce2952126c1cb14a604740e48a5b0012293c53086af09c6080439c831d037d0806192811d038601f490b817f225e072452d8009101a031c8a784a9040209320e5c11d0392296c0048a4f14c21abc0e184e7063a2c940df41c9864a07f452e811d0386072c3a284751ada304c184866b14aa1dac23583972006295c27d82b103921cac530432593aa070a0fec11d038607146db811c8393129c1d4861f10a60c220e1c1c314c22e3c52d81c9144a04740048a4f2386206c19241c3a7ea070a0e4c979038704741a281c9038611d41e88385183907261a28a57135607241af8475077a289406b8a6108ea28943a28e5d07020c2452781fd09ca05645b041c983920d1652b89ab14b604740048bab144a1c5498286191afe07f2192d02b280649f49d08309037e294c8868a54862718649a3427b84f618a2184c095023907e60fc8d3084cb34440b186df04ca344436f869d0dbe44da15bc535264509962c38579064909260ed826484073f346788fce83f3192c806403382921ee2004c6e70012023c0df400993c21bc40198009011e26ac0b18033012a40ac40f879b0de200240478359130229349128137009e0ba439186b928362974191817b09520aac1018065049104d679a82451c7500ce5cc945b130207e415b83131302023c18481830de20d6435c81630646085441186c312be1ccc09a947b011e0d1c1a286d106222dbc91f9403103a120c3a98033166a27421a2c6970b16418413e923916ee0c9e0a493488627023c1a38ab486130d1c5ba42b7811e2894047836128f6058c4af86c30d720c8c10a83090cea1a244f089ab14ba2984a01881b103a41dc3fa907f276a0adc3f88a568613023c512836102c61b0c35c832304161b4404785cb042a51ec4f083088623218c516430982c6257c4d58a5d14c212a41559403075e206c41090770fea21449da865514ae18342a18a1b14a90ade28f8a5d14c2295436c932a8547063c13a87cc81b721140a180da811f120c04742198d3613320fdc0e5142907ce28f8dec8147162405141f18bba4f720f4c6b70cbd023e84b808e8337143c28485bb0dc1054e3708702828b13ac60040d581ae2ff2068c773191a3e02052ceaf168a03f407f8e96811f034405280d5011d04e62be85dd0d6e518a094c07125f50416036898281ab1ae4105836126250346047835b243a0b1c37481fb285235c40f880d521ce4c3436286cb0d32336c5e78173041e034206ac6e9285207c41ad921d058e07ec0f58d7102ea05bc9618cdb14a2083c2f286c901a34ac42b58b9e814b2e5c718808f28520d6c0fd80a4815f0bf409782f8814b487413793cd015e0b442be858501a2029414140d18b0215f406c820d0c864bc2057c01f25664874137818d02ba04bc16780af0ff205ec5cf90f901aa3252052d37d03de07b4612408f81a2023c0528b49149204145b381290e3e2d8a094c52102064fc45584105a906023c0528a4902522d8a052d429039250a408281bb011e38c409480a4820b023ca1489a9147229140dd851f1446500c9f881591036292c83b826f0c7a0d6c37583410eb60604320876f148103c607580f10289023e38f910f011d031e35b93da811f034406381291c62))) (q (q (ReplayFast.packedGroup 6 0x46848d18be517c6213c5e4871f837e0da491c4403811e0e6e08581bf08062f8c39a839b0afe1a02201c1bf011e1f045f28a6302062b34388810b109e2f2420183af8afe0eba388c08f13d115e61b485570aee08542bc80f487371cd41cd86808e171c9c6504203837e080a383c0cd09f913ce1b492fc86e70dcc916437b8dfa0dea253c15909e50c8e37e83228023076c008416d82da129a37fc0df03651826304810a8d1f076434746fd8e16042a374d2e102150cfe1b4937d05660cfc3fc82cd050d07760ee866f050d17de8b585f68c57133c31543a389ae0e8a373d21b20a209ba370c3970fda1ffc49f877287b70e5c1ed80ff01fa201482a46df82b2139427943db87b603ec40444f38dbe13cc2788c008dbf14f435787e916f5082e105879903de07222eac52d131a120423d833d0ba916160df82a480c7018c010456f8b0a424c2b746dd868e2d62101c36928f6129c101833a8d0b367437b8da0824f143c28681270d091afe1a38acc8d5b014400e469f9e723b1407e8e3c8d3b4dd464140f981f200122b6c06700050aee26e90e3064e188a15ccd0b135d088671a8e39044238ca136c1031475001e21e86ff05720aec003856d04d91a3e046805b00411a1e1ad83428d0b382c70485188cff07c4192467d9822040c533467b9412040c4d7467780a232f2335c6410c4112ee83b881b0f061fec92684bb22ed19a6a3e8c9b02f50b5e6a38d5905ae354a325ccfd1ead0b6632586691f823ed416c8ef68cd319a433582d91df2191c77a466b9f7e191c7e146699f6e191c7d9464b8c9619243268f071fd20b647fc464b9fee19a416c8f050c963c22334cfe70c963faa332c6b5159d197e44d8a01072e280a274c2351cc509165428a8314f229fc2748a7a847f125c122823f1f0519460258c708c77150c9a7407f80fe4ab2122c245092d18e679c8ea301f63b1218ec31d27c918a631882a68c47050c010435986b212ba310c6b5120d04e62b881388c2f040c53140f98d7e3a5407c8eaa84070b2c01041f9840607e43268d308c0f0e4c83645fb8bd6198a25cc10318f5120ea2182a486371adc187c3550e09013e047848317c22a04683848317c22a0464086e50bf612e4357831b02062bc40c1815922c60d4c3c087bb009e436463984e3061e21722fdc48317c22a0430386750d2631cc09e85fa8c0f120c0278b288bf731cc41b831a89072a0464085fb15e2120c18d818305f212e41a9922b19a10a8e35c82a28bf72a04081831a85f31ae434a82a385820be2004c2a3001109261248008850b0a14004444b88960022145c28b00110036006800884e309c400445f7985200222f8cbe7001117863ad80088bbf4e1c00445d596ba00222e9d309001117463a780088b8b262c00443af875e00222d9cea70011055e0ab80088b3f16cc004457f8afe00222c8c90f0011162e48b80088b134c340044587a58600222c2ce2b00110e361c6800887130e240044579912e00222bbd2f1001115be42580088ad748dc0044557a71200222a8ced10011152e8fd800886bf0d7c0044535a53a002228dd2b300111426824800889fb412c00441ed83da00220fac1f5001109fe13f800881830304004427784ee002213cc279001102ee05d800883d707ac00441ef83de00220fbc1f7001102de05b8008817b02f4004427584ea0022241cc8118fe1b645408483030630044ca44fb837e0cea275c73720290c6e047848d063631fc23ac5310dca1cdc381431b8906023c6408a81030611d40049111174d031e7c78b29018e16840a94217842e0d1217cc2f905f6078c021831a817f02fc00444b58ee221ec38944a986d20e14253c3692601013e047804f0e6e31fc23a8a80809f023c051804f0e4e31fc1a38a80809f023c63c87491502023c2418c81009e3c2c639404f8a421b9405184e3205604f489a9057103a013c41b84b920b619d40b186b9199e21cc2f68c2f18c210646f08ff11bbe476a241c461090611b4081848d811e31e2241d0ed08d911d61a380a288db023c5784461811e2a021e9c15f036a05e4082814107a606260c4802086470e4c368427b8d72059c1914011802209ea0cdc0110335054e008815284930044124445580224bb2078c01101e10a16008828488970044a2540e9802203a2220c011132509c600882708847004451f40b5802202d2202c0111389100e00889568637004418d4401802228f21eec011150d0f060088b2e877300449d843af8022177a1d1c01112350e760088a58873700443434393802243e2044c01101110e46008868e871f00448c5438d80222e32049c01101250e260089458870b00445bb43818022285a1bfc01127f50df600885e086f700449eb436780222cda1b0c0110bed086e008821a86bf004495441678022059a104c01104110d6e008856a86b300448a4435780220ee21aac0110dc10d1600890c6864b00443c2431d8022448a184c01121d50ace00890608563004441e42898022418a143c0110b15008600880208503004414042838b46007a137c1bf0375093617082e51f3502661e885f080b3004426c84d300b215ac04c8020840336fc2e28d2e8217023c085824d12dd042e04792411272249c08581d703ba22cc08188df02b209bc4b084e3050625d4756835104022172141c8b309c6040c89a88de84df) (ReplayFast.packedGroup 6 0x5a2025c8370095084e22a840e8403316c06b8ae881e718cc0798456827f3294641412983b609f418e412782f6137c36840c98a02493a063c1cd015709b45aa409190623032035c60d1219010e30181c8805f0a540e4402b811e26ba014c0510041009629880c6800f001c24a802907de0094093827f119242e2014c007024e125490d81d70936112c0378592804b00943788007092a16ac24c84d103d61a947454025892a001c2d5849909a600a401283ef0192001c24a921b0a1e1b2c85d40258052001c24a921b03ae143424d80ab004a0c0422581290d2a4c7a012c029000e16ac24c84950d4a0b4c26780ab07f2486c0eb849b011e049c0358091004a00ac0178c7e805700ac0218e08824f001c24a921b0156143427f8438815700a424a80070b56126426983ed0156032606486a48157001c1f684d30156032617a817a81571254003921b07da10b40eb90b90b2219fa017c62d276d00ae6e0864d1bf900a600385110a1e1e3c0148341000e00a424a921b07de011c2d581d7042602ec2ed8825053e0a6c031402984fe084a003c5110a1e155c156802905ea0bbc047802b000e00bc6df91c918c61064674827f068500be2ab82ad05a600a417a82ef0056001c05581f703ae144424c84ff005e032412182410452049c34285bd050e080409f82771049080637b8cd6827f4abc14d86cc819300bc00382ad03d6023c01482f50aae13445a7860d10e22d5a017c557055a0b4c01482f503d600ac00380ab011e00bc13f8043004900be6318b59048609040648cef1be2332c1f8802e819310646798cf507e232ba055c08f1baa379437b8043004a09fc675841918c5010e1a594450f8d00ae28782ad00520bd46aa4007855a00a417784d109a600ac3668321000e0a3401240079bbe0ab401482ef00560b4c17f8dd1000e1efc195402b855a00a417785110a1e0d0c15681f703d6023c01482ef0086371c6ef8dd10056160c6ce402b8932126c29a402980560ab405582f105a60f441008025019234bc6df8db91b8e33a40ca8029062a1f6c3ba813e84030ab405582f10a22143c131834280570ab405582f10a22143c1a1944d055a00ac0648ceb19f20ab40f58cf3011e0fc467a864d04862d5c51d847f08f62d546708103039902ae269817b015615e406480251b9238540eb88bd1a4233dc21e87ab1c060fc4707864d1bca090c15740ab81560804047850f092a13fc38286171b8d02ae2bc80c9004a00fc15681d70a1e13fc055808f03d61c146f985950dee0df4201859b206a20ec21e8cf7094234622cdca0d05562d62250c49b117a1a3c66585fd1b3102ae2cd85790192009401f82ad03ae143c27f808f03d60df438280ab09421bdc2fc84030c5222f46808cf70f5209ac307864d1a720fc469d4629893632d450680fd1a021a3c69585fd84562d62201c49b099e01ac1fa8117080503262ab80c886fb15e415681d70a1e125424d84ff011e09fc0f581f70e0a17f4035889b0c520df41f8878e86fb143c2868499099e0fcc1be86050cae3812035c06b06bd17f60478495099e0fdc1fa85fd0c52226c08b86171ac518a65a982ab18e5185e37b8c748af30ab4287849509fe1c1404786bb0c2e1c8c37b8c750af2143c27f8705092a18a463a472399f2065469e46bb855a155c28784ff0e0a125435d870115321c8c67c802b1b8d1c8e39184190dee37da391c6f719f51aee15686bb0af218a415646bb99f618a601582008af333742508cee855b0ab448980390af2075c24d862919364c1c010863184ea030a314c2ad12261e3a30bcd41032a33ea156c2ad28990dae288850f0932126c1a0834306d60b422fec6590bb220922e3c5590da515e601f84cf0af20fdc2f7941c8af3020401f81ff09a2078a2abc50d09fe10ec0eb849b09a6112c037817b04fe1444287849509364a3c92a44c5806e008216dc4bb015e04bc16d810086bb091c1ae44bb85fa228408044039ab6349c2508d64877f1bdc7aa406389a6133c24d8062812b02545ee4101811e04021cdc1bd159904061df8735073604045ec898d17ca2f7c5318103159a2f8c4278bc90d72042c0df80c3018202ec0b3820287371bac318935127ca0dc435d81bf1611040608083bf0e822f7a080c1010c2e2b32080ca630806040406686332742206c83b81830aae2f240c890e917ca0d440df8628820306641cd93a1104e456c2a480f714c6073405485c726f20402201c39b2742206c5ed939f14c50efe1cd8a6308062f7c0818acd03060efc5ed80d7098a2f649d184bb097e1dba262ca6308062f7c081839b01ee07342628bd708e23da2262ca6308062f7c0818acd07360efc5ed89370c3203dc290884902b215e45e443bf873603dc2018a6317be040c0e683bf08ca3da21dfcbd708062f7c53181030736148487f881f216a139c319843f01ee073432281bf1e663ddc7a1888b0bfa1ea421e88170f56189c81982af077e4e9a201ca63073626345ec80a9080611a431988591d322f7461c8bc288072f6c201898d17b20e6c531911f215e140c2968be317ba123c26285c515991316294818312f61bd4262440397b626345ec8a6317ae100c8768acc88070ef41cd87d91ae61e44032813702a205ea1cdc08f08060e6c5ef44038806503c38844038e22023c2018bdf090207045318acd0f82)) (q (ReplayFast.packedGroup 6 0x2d344e6867b0e120b4c6588b53198e0e5c1568eb31fda04dc4bf8721065e45b47dd8e810f7e15d46cb832d0b6a3eaa223c08f169e2d3484c8b590c1a0d1c59c8cb116a652a41cb8f5e83c3023c32f867b0e12078439b8b59068e2ce436c855908ba2d4430f8b4d084215042618b410aea1abc5558bbd088d130e04789cd1f721e5435c92a5028e0d446478c3f0892144498e8aaa83c3023c33d845d16a2187c29787090c8a10844e681e1155615d422486b90e3a0d44989442195c6023c210852f08ee1a3c2ae4421811e197c5ac867b169e130c35991a716ae0ae45a880e30d090ae6047860d0db214ac1ff891907521fb45a982b90841130e047867b0cbe11f42358481169a2d442618b568d67023c347c1c10d0b2aac047865f0cf62d6433fc84f068e185c8b58b388cf7023c7268b5a8cef1d0425245d58a5a17542ae46739e82332477044b9811e12e4541459b811e166a146c08f257906de14681b68cd7023c36e865f811e28ea252c4a50ad5191e0df859e894b042c32385eb03de0dfc35984a48c8f06fc2bf859f0da918f613a81ba8c530a440e440db8d6a036a311c569115a04541374617811e2d02168c16302ba0b42303c08f14f2040c62f42bd82c20af2301c15d028205ea2fec6d50da61adc1a245f99fa6402c326900e8b5b4efc0b783288b37314c0818a768b2b040c634459383160dbc1a0458382ba00822bcc3c9197115d651d8b5b13322d022b3c103106e29f21f7ca6302062f7a183c3ef186649b2102c307040900960478e4d0049155e1e8873c89db0764a53822711fd0df60b0886502f508fe11f837c89a739d473784191c41129e90a927c806b17e41218ddc805300d404680288943427c67b42398942406480b86491fb506de0af8239036d1286a158fdd0c8e19347ef449980ce3a12249c57d0aea121e1aa85ec883b17942d6440f8ef20c92201c2d104ea07d401043d9950a299c1a98a28879b31b46318c7b271a315a1e0c2ef27210eb6082832a8737060c659437d9ce6124c725431d863a15920a2d3f109da05121b1c06d04b10cae0a486228643165c20c8611063b42340004315825a4952051c10101450c4e2468a0b18d61c54578431197da27320f2cc7b1506040c57981e518da035c18881e518da31fc5418c7b02062bcc49b861f0626320a0f2c0f703ca0c7418a8c14863b31ec541852103ca315c87f881b20ee040c5798183032243a464183510cd50c565418c7b0206073418a86c106ee414c95243158e922e8a0f2cc7b18fe2a0c0818af3030603dc0e6852127ea320c3a493f1292a3da460a881d104e116c0b191910ea6456c6318b59166a02a40f2813726ae041a188c67318290ae624781930a7d0276085802125061ae40b6409b81360272035c0a900d50ab605485290ef645e41cb841c852b1a6c08586890d2e181c1e6828683cb0aac02c419b83ae076c0e4415786e24df4375878b0c7a15148b581bf09f60d04163851127ee10340fb819b02ae09bc150835f041a1ad4a21419b8dd617140478e4d0399054e15c805913e239347568a0906a2290c44d89af052a50844df405980b2226c0cd815324de27a20cdc295137e009450489af0a42283c9f889f082a726bc02c889b162e342a02cc025141240ac40d9077093a283c4d78295039a26fc0c888eb13e1009602c80251662226a012c9af052a26fc50788930e6e054c502819b140242bc505861f133200944f8419b82a6281414a8737137e283c44984e5077a129c4f88b291f1e058c33a86910b96066c1ec90bb1405054e598889b0a6215044498737267e079450092630cbe280c6fc82ad13e22ca47c781630d2216ec0a942ad852a26fc4d78a0f23861ffc3589179027a27a20b4c45525e6008202cc9af141a0d1c4f48169141e28344d78059052b43b433d4169a2d627c2074d28b020a4d941c24059909e26fa024c52d0202028c531805917b603a43ce804913d20a541568bd904da2b340de909917c60ea40b48be4855b15342378567074a436c0ba86cb07f50a5602c8bdb0a5a03a43ce89e914c6078481f8acd17b209b629480a91ae64e7c09b87ed177103a6598805917b62f5c08080a314c62f8c07481c726c22f64261826c81d32f8c5eb805917b6298c296829501d22f241568acd109e09b2156cbe30202028c7268be50db21abc50380cd06c50a564f48bdb0202028c5ec84870c1a15744bd839a81d308f44f48be300b22f6c08080a314c603a40de8acd03062fec136ce4d17c903a67dc86b9196e1ccc0414059966209b408580e9159a12542a08295047a0ab40ba81730cee409c02c8bc916761a241ee42ad852a08f40748acd055a01648b68bc880b32f8c531852d092a042c2a0884f17ca1bac35a862b114e41a4270818d00b10ab659389e904da0a54156823d08ba15040b790fd075a12b4188849502160dec1e043118202028c5eb8495167217340338e830b760c42156c567074a05d499c429597c62c9c4f48a630a5a04040518bd90152183414a84630786012475a80c52496158a14aca63164e27a40748acd17c609b4296886b17ae060c0808e4d17ca44445e4873317462ce42ac856c84db298c59380e9159a060c29691bb21322f8c7268be522222f240b186b91f721e5c9f540e9821614b40de815f237622743cb917d028603a450341698216) (q (ReplayFast.packedGroup 6 0x32c0bd407187f200ca02cc071006500ae1e18032804b0094015805882a71f8c01940e9955a154412e402b83a207343ed85450f5e1e1401581830d6a093c3c381530e222a2c44d922b06a21bac07480db037e051c140834102c2513c2888c8f02f9093e35a81d1039a1e547dc803706da2674989812f00aa1bac1c241d183a2093a10dc27704ea086a3eac7d508c3118430bc04f1d5a0dc4027446188c21fc40d7804e88c3028c3a4834708c117de726804e8497092c02742558786492c12a4469837e07240e2898d08d2185c280803f233a03ac2fb4595837a1572047c08f0b2913b604784ec87df023c1f741e5811e079209fc08f027d0f3604783cc8627023c1894651811e19421ecc08f07b10806047820082a7023c0a94091811e0242024c08f00912046047896e8cfb023c33e480d811e298a402c08f1905091604782448d7f023c35f469d811e1a723fbc08f15dd1fc604789688fd7023c3fb47e5811e2bca3eec08f11451f6e04789be8fab023c505477f811e1dfa3abc08f0ead093e047824e8fa7023c44c47cf811e501a3e3c08f258d073604781cc8f8b023c4b847bf811e25b23ddc08f12b91ebe04788928f57023c46f47a7811e305a3cdc08f18291e660478c648f2f023c62d4791811e2f623c7c08f15d11e360478c0a8f17023c62f4787811e27c23c2c08f14111e0e0478a7a8f03023c6334775811e2f6a3b9c08f18d51dc60478c6e8ed7023c5a84763811e2baa3aec08f18191d6e0478c688eb3023c63b4755811e303a3a7c08f18e11d2e0478c6c8e93023c63f4745811e31ea39ec08f18e91ce60478c628e63023c59c472f811e29fa395c08f14cd1c9e0478a788e47023c5414721811e2a1238ec08f11691c0e04788b08dff023c5f146dd811e2f7a366c08f17911aee04787488d67023c4ba468f811e28a2342c08f15b119fe0478af48cf7023c566466f811e2f92335c08f18f9197e0478c108c2f11a48d145f781ca031202cc08f00b117560a185330656112c84745b58cde4ffc16881dd0b8241b22cdc29104b10bb631785d70cc5001e24a800721250ba61748f1905da3b7a174c2eb05d23baa2bac07d0065153611782411f4114ae1fd80328993140428987028103020401944c38a9a00ca0cec1830a4249440ce84bf09924454883407580ea4712210cffd00650d7e11380aa842706fc375837109f61bfc1a0813305020d7c109432f81524e7c1cb87ed20a90cb60f581c885f31f945da421383da06ea0f8c1eb0ba607c417e82770845070682980aa83230dbc27d417786f22402019c08f032200cc53b91a11c9a426462c82f318aa084c0e0846b02222b9c0bb861f133217dc6044213811e00cc0c882f31c9a316439b8a771402084c5eb815b202a2b9c6268ba30e5a3022109c0330d620646047819115ce43b40194191811e315c53b834717ae023c0198e4d18b229dc04784208067023c4aa803303223022019c033042645ac2524213974600ce047832f0d72166c10987490dca0da44fc82f90e66058c165832d095200cc039844782f630f41e0826e8427023c35c821314ee166c57381830a42255439a872918ae31646f683510e6645ac1968bd7040e0e1c62841498e660522210c84f22d63022197c08f12aa29dc1ac837718ae0d1c8608bd6865b023c4f64191811e0cbc83b859b14ee2b9c0c8832d18b10cbe047881b0426525453b432d811e1ad42cd8a7715ce0564355835127e63ab40bb8c57073628040d7936a862317ac15cc1eb04c109b64e787350949084e0478c5282ef023c62740c78b9a4e9a055c08f147605dc0558aab03062d540639495103641dc1098ead06a20ddc9cb4213811e031c35a817716aa28ec29080ab1556084c4e686eb27e6217c5a84213811e2d6447f8a3b018e0d1c59c81af8dd60dc406d81570f16051c4c88384818f023c0bb8b55147623fc06381af22d62ce41038b53070e17c45ac420793f20b2c0b183690d861ae401981e1095201cc58841e1811e140c1598b150e92081a019c1630dca00cc25441af811e2d6c0bb80ab155606bc5aa40c7811e05dc0558aab16aa2d6c47f80c7029206be0a28b408293058c3ca86b906d223ac361814302924a94254850323c20aca0bbc08f03c22d5c0bb82f316b105de047865f0cf605dc33f8aaa82ef023c32f81bd04262d3421081e116ae26341888b4f068e2ce42ea8b5302ee0e5c3a0839f035e407c7594213811e197c0f08b57215e2d6423d867b234e1d042f481bd1f1e2aac4278b4083c3023c0f0826d0426153415c832d16b10ae619791a08427023c5a7832f04da0ae45a88213155606f40af8a188427023c210826d169e0ae45a883c3065e19ec38488ff2516111c2ba86192086084c92581f504dd111e94588c1002e4b3c1488b5e8573023c33d870905710cbe047826d0cf61c24231846f16a22d3c15cc61f05722aac8b585748573023c32f867b0572455c5ac426d811e197c21089cd167219ac197846308de2d445a784c304da111a261c08f0cbe2d4459c8421139a2d4c09e8d73088f056c555432f811e2ce48d0866a83c30784047865f23422d641a38b39065a15742978446865b023c33d865f037a2aac427916b0c2d0786047865f0842273433d864503c22d3c22381bd0ab22aac1968b390e5a2e8c30b432d811e108432f8311169e) (ReplayFast.packedGroup 6 0xe0c1aa80f10a4216cc19e93df03060ffc383858c870703c405c831f064e0c4c027818300fa0784290882f01ca00cc273940d103641dc167835109f90b3e6f690e90f4d03c605c831f064e0c4c0c1807d03c21484078828586a237b43d390a521d103c601280b9063e0c9c18981e101e2186414281bf0aee030c153805b25310a1601280f10c324df402781bf09f615dc91c82a700b6150c24a856b2486115409882cf06520a1498d40f1a6fa013c03e871506aa18cc1a380a3037e1a6c2a882a701e243721aac771109e1d72189c54906e21f0423086210c3219041894327817211b418f807d0a921afc0a58a8b11ce27dc0e6431f8172290c136804e81730c7c05c91e90f721a4c09b900702920c9ca0f40b9863e02e432285490d762a3c03e831f0172060c0f0834703390cf63cc884f0f19067636691110cdd02e6375837114861ad49be890100fa199430c833d068e4fcc03e83710dd61514290877510be067401280cd01720d4c3c840b9a6fa125405c90df06560af42ef4353a36a0d3e05081c4867b0dc49be8aad03ee15aa18fc33d063e2b0433d433d867a152432282a30d762a3c33d433d8a9247a43dc8693072a04dc803823d02924e8440e91cb064f0284137431f94860a8a0f0cb170a9206fc1b484fb059605b635c836924724df40b183270d8612a40b6828103c10b9e03e834722d619ea15dc357268d0ad6301802085470d1c03e428b8cea097e2c480aa84ab17bc019423d8c0e1e3a10bc03308fa00920c9c60d07fe14a436c853f1232064c5c3421388f600ca103c67d0d0901ee03d802483cb1d6c047875d09ce44d43b141c78dae1b64400807c80932cc4658807d068e01220d5c46f0065052690d8693008e16ac9328705212a06ac2d581d7029106ae90d80470b5649940eb81aa835f0a3c07cc0f9023f047c01241ab8d260c6c368401d8186007408d41a98a1a001c21941a787f600cc1eb8e60827f069c09f414d8466097c05541498bb60d5209fc1a903560ac2071c66f06a61b32062c76306a61dc203ec0c509721f943a281af100a038c09f80251022005c0a48739029a01f4a1889f902c6111a0a6c0c5035e04fc0128811002e27e410394730ade1aea0a4c723102203140d7813f004a05340a48032829b031440881af027e009403e89f9040e058c0bd83c10ad505263a2820722d61cf437686fe827f03140d788050e8a12e43f2881101ee07340a480e3828a1e6a062c1af029a1d240e380e3037e0312071c0e3027e118c0f28213208214043ce40c581c604fc23181e50426158c061825528a60312109c3c301ca0a5c92580c283cb038c23183c30e4604fc39c814d0e92411407280252496421c05582ab246104fe071813f0fca45740a68749035e071a09fc1af029a1d2409f81c7842e1d2a09fc0e3035e201439193a50c322664a05879a81c707943a5821301c606bc59381c7047a0d44463813e847b07943a5821308d6071c2ae850100662c9c39e84e5091e038c3f281af100a14f4072919f11d6114c30c879b07761abc0ac84b484271c8c87687e5030607943a58033035e201429e881104260a2c3cd86af02b22dec4cc8c010c3213c436b82b5077618ac3f4823d09ca1cf2145c1e50e96084c22e802500661ccc1b486b922d602ac98986ff0932473497242138e4643b43f2814d006600940d788050eae1ce40548213051614b4658886b0dfe1cb43cd8ba30e66156424c80aa8517060c019873d0fba0b9c37f916b0f36470c60087ed2629084e01287230e721d5c0c1814d0e9206bc40287c50f7e20440a4879b238626643968c010fda187430d834b09ea1b6c3e48399105907960a68749035e085a0a6c72308d226343a0874b0eae1ce4444803303ca0094252814d0e7a1f7437383db1f9507964c687390066120442c81e50e7a06545d8414d931a14b42f3911f029a0cf414541e58e7221643ee8bc2835f0dc43918e4d0e8a06bc25c87e505461bac2a288110f8224040f286190c8200943a5819d019a13ec0df821302a90a8e3758e4d0d820ddc9a8932d269a079430c802505460f3405f93130522030a151ce4d0e461d1429081af26a2153c40e875303ca00941bb84b90fca060c0b1899d070604dc0cb80a1063e4e4413741af8f82393440881e5035e009210bc723100a085c01282a30f36329c87687e4854745ac15183690e4613ec16581bf0e3e085c01288050c3e150421f881102c643b43f28183088a035c9da876f0ff6132c43c870d0dae00341a0838d0a221ae4a0d8fb909c20d3c055817b02da0aec67694730ab22e72151c723042e0094402861f00660ef487687e503064eb475087df097e031c1514217838e188a00bd2cf042e005a311c77f0f363ac4311477f900a187c391948513321f92311d0cd11d63ee49a986228e63118c0194711838e0092151c733015509f622581b0842f0a8c13e82168c731b4443994608bfb0f2c985437f894a1b542fe86990b020dfa274c1f70391125e0eb85a50bae0e02238c6cb047d0d7613b81c8847f0984055823f06ba125c2748e4e86bf3d947b386491e71096e12d835e87f30a1c1848689214d0f5e7e483d71f990fde1fb8032870b11c4019425d81460aac3984121824218e4012411b82361fcc012416582be0592127c77f08d9062623f803282cb05940c441d19226))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9c324804f0cba3ca2048c22f04563cd2046c221011a08941158f10811b016ca4d8f1c807300e4048808d22d23c52048c039011a016c78f408d80b6023478e82351e1d023611482231e2100e602d80391a92353c1148d568117016c3a340398062244c02d80390f2a0bbc66140398062087c48985a50f8e022ca388039013215f42dc85bb10ca05c40ed82fb0d961db201cc03104fe00e448994710d5a048432e876c811700c448987c704fe00e42d2828502421ab4046812b011502360188913007209fc14281210d5a023409882fb0d963da2046c03112261f1c2d2808b80620a1410f838305523da202dc0310ad6023410f80310ad6022c08d827f00b6024411b8f2d048238da048c21f006215ac045811b108609fc01f805b0b4a16f40ec82c707160a1c048829b01920c3c03e80b304820efc7a84091806216f410f856b0116046c42182c1007e0e2c163827f00aa07642d2805b054e48e4200840d061e013c04c82ab042e1aec3b6408b806216f410f828f05324db485f859e80b700c42b5821f0122016c75f811b04fe210c79e8f2b05a6022c95587a50f960d2c01886f71e861b2c7a0405b806215ac2d285bd03b2087c02d828f05324db419d9239067e0b3416085f106b6032c85c819f096e51243398094812315ac018808da55e45ac48940558d3e048a025c26d009d00c604680311e763cd41238e3900aa012a046c08d14e63d3c1168f1e811b3cec1398f3480ab00c44308039043e06fc79a8f2b00aa0cec1c58f4105ca3cf40e986f71679015610f803900aa020c795829905363afc79f82690f46185479f8f3b0b623cf4387847a809721840188f3b1e6a091c71c803904623c7402a821f011a1c3c0188f3b1e6a091c71c821f04623c7402a8861007202340fc81151d3a3cf479f85f5009e0fd4198928d1e6e09b4190841900fa06543c586f7001a012a046c0911aed00c6430821f08f200c4121822d0c9a04d478f808d03ce0a741488ec309423cb20f3c04f03f23d4c087811507ea3b0c74f928d03ce3d2a046c861043e00c41218135007208b478f80551aae356423c864d0b1e020c04685710afa16bc2e183291ea6058c0ae880b0a6a02147968cdf0f46080e30a85ce811b087c018824310c204d41168f1f00aa08740b1817928fa21ca018c47910c23d3c12082291c7e3c8c02a8031043a0234155816302f251f47b782e522d6028a046c039011a024614d82910676030c18c8317016e080a046c70f03f23db4046804e806300e42e1870f03f23db40278031011b043c08a83f51d8e3a9494681e71eb900c62e18f6d0bea1c3c02781f90b5e15f42b880551abe358404183c704260f347ae83290b2e058c0af815d02e2202c29a8ee9010a030c798803119be02343d187a91d8e0a9c844826b102e02441a883a10c1e189c312849f01ae489c3fb447b8b1e173a23ccf5104863daa16ad28b004107e60fc8476846f0cec1b4829b053207642de92af1b2e002c16a8479048208dc78a8f970b4a0a2415985150c0a0e0223cce27236e1e943e5834b01661b2c72344778cc6013a239c02b07860f82237c61f223111b61c1804e834744cc02740d581ae03548eb81a288d706ac2ad4451835615721abc35708a1059e0b3845288af039422b446783be1382232c0550105118e4c6804e877301bc1dc439990ca13840418398857f486c33c82be88af00ac1e1845688c30624295427183ea07ac13843f38e220fcc351445b809e0cc48d3445383c21382223c837225a19d41ca890a888b1f04027444180f605f2125c02b00e103de038913f07c1013e12587d5009e1ad42fb848d0c2e1d2428f804f08da1bac9f9885f0ee5020e07b8082882303dc242440381ee327a1f1c0f707c5073607b848881eb03dc07a412581ee0732012c1250049048e0918024878b0f1401243c3878600920c4c18900490fee2ba8024817f02fc01243f588f200921f9c47700490fc62358024822304440124117822e0092198c4810049043e0878024823304640124115822a0092072c0e500490386070802481bf037c01240b7816e009205ec0bd0049044e089802480d301a401241b983720092039c0730049037606e8024821b0434012421b8662086a06dc6e901b5076e0ed840287db13544cb43eb8a4e1b82197c529065d03c635c80f087d31bbc20843e78a3a201a1edc52307b50a069be8280802300442c9400d820600320d4c4ff03510f960eb84ec87a318fc9f0408387a2020a1f1c3d109150ede1e883b687670f441d9403387e600ca1f0c3f500650f5e22d8032879b119401943c987d600ca1e3c3ed00650e961d28032878b11cc01943c388ce00ca1d5c3e700650e661f18032871b0f8401943838bd200ca1aac5d900650cf61d58032864f176c019431f87d200ca189c5e300650bd61f28032850b0fc4019406f80de00ca03cc079006507861e3803283bf0f14019416b82160a1a078c16b088102e61e493e880ff06fc1a1407582f60bd4623400d8a42078405c831f00fa0c9c0c18313009e03c414286190c6618bc1aa8383067a0ffc523938d03be49dc2a780cd0066475440d847f0d6641dc3fa84c1059e446436b81bf06a20eec1a0800d0bbe01d40c6807f0bd22d2a1c1c5b301e10a1605c831f064e0c4c0c1807d03c2148414281e1063e01f419380b90626) (ReplayFast.packedGroup 6 0x60c44a92e902b205f40bc86cd0d721d82009d47101a1002e063801302ea05cc0058077008601f41a386dd0f8e07f400c81f503ee020c086811300c601cc061808984ea09dc0108345050e0b2417d40738d6e0ca427085c10b09018e24d850d0a224f2c010401982ea05cc05587c705fa0bdc1ae869903ba1d7c24d80190042020c13a80b70375006628780730b8a0492009c0770156010c03e83470dba004c00ac14703ea1e4c23882fc8027010c03e83470dba180c00580c703fa008400c81b90fee060c0ab916b0cd6444432f400b818e004c0b08015001607f403180688027058400a800b018e010c03e83470dba07f400982150cbe018c0dc87f7109e055c3354013801a010c03e83470dba05840bd8137002a002c03b80ab018e1f1c0fe85fd04661d6c2e5873f0f16004c031c0890249004e009800b01be02fc6518063023e16ec1fa826f03c6026203bc0c7008601f41a386dd00ee0394036820d0b0d01de0a381b500ee057c09280bd03e10396063804300fa0d1c36e80e5003209d405b85d2803300640fe812501d3057c04440e5808601f41a386dd03fa0b52063c04300fa0d1c36e81fd28e2031c01280ab26ca0386082802081a3010c010844b028e141481d93f30d75031e018804300fa0d1c36e82750659027e063809f01a201ec01840d181ba02dc08d40c782c201a40be409fa8e200840a3807302fd010e8a580e100861a5404f9007017345ac094409f80860384081800d09c640ac40d90c3103a207c85a905b0a4a1824136804f013e060c181916b037e1b9434a87f520ee4414030850906a21aac0d0927b21d2132c06687a70e2611bc30c875d0c0a02e422c8287005607dc068409fa2d606fc94586950ba209b4027867f040e1abc2a5910500c202ac28483510e26186430f876308aa05a422c809f077600ac06380b681c3010c33580e50cbe038434a85d104da013c0fe800d1332186430f928b0eb61154030845907761b7c01540e5a2d6010a030c50123f9010e0068525008604f41f786dd0cf619bc2718dd7026a1b32021c26d009e003407480ff008619ac0ad87f7024a048409a878b0cbe470c4cc87ff0c32187c5ff84570eb5010e07f80e904da013c0068103205644b4092881b103a0e5482d8121026a04a437683fb01da03941a8847302ca0334021832703be0fda021c473037e010c152821d00c205c61f081170185010e3218573008607fc05e81c482cb040c25e867f284a1d8a072c1bf0a3613ec0e581550afa160407286430bc103fe00683ef0dba19ec271834f20ad03a60068525093a03a41f786dd0cf619bc2718dd711d61b32074c0e9001a1274081902b106e206c33a90c311d6401c09480ff030213e40c185090cfe0c141034129801a138c292823d0f32375c3c640ff801a40ac40e905b0ea603fc01840e9801a149424e866b02b606fc47587f70cbe060c8e18777032e0284061400d801a07f43a7816502e203a437581d304ca0adc89b868d081a0dc40948b0883b3058422941d381d2067e15186dc81d3052c0b881fd06e203a20b8c1710dba0d1c785807c82e312cc35d8a8e82cb00343a781650fee00ec36e815b05450596006874f04da1f0403e866b068e213c36e926f0cbd04c606e8020824302fc0e2400d8206003457681210eb204c403e81450eaa45ac09ac7330be104c600681210eb2040c57681830de2213c0f9875506a245ac39981bf11d20ebc35d4121801a19443e0914b0d6a013c03e93f306a61e0207fc13d0dda2cd41fd80ed89c6148409e86ed106e333c12a8675072a1b4426d83f681c709b403e83470a960402070c15b0fed032e12a823e818b0d440df84fd09e61904071408f81c2474201bc0370eea023c1a384750e95023e04780c50ee1023e04787630eb6049400688eb0f0239f43ae40c5806e1dd43dd8359068e1d2a01bc0370ec6060c065875b024a148454587812056206c40e882120ee1d4c42880ed018a04dc59a8197106e1e5c050867501fe111c3d087c10e96172c12a804f0dee1954155876a818b1d8c0bc879502a21d7435580db018903b601b80cb024a04843ca81e501b61dc2065c0370ec63934358877101da1d2a01bc7bb011e06f458980cb073e00dc0b2806f02430484876808e8243052c3c081370ec60ab43cb80ff1c9a1f041f18115824a00d207fc77101da251c3a540ed909e45ac3ae40cb837a03b40738b13073e51c426240c984260e0c33340b3a1c601c2048c05d01e9023611c8661009d022e174812f2365016e1fd8fb880ab17ac055404d8aba1aea01ac1bf006a072201cc1e110ca01c201acf39006206fc7978f650072095c7b1897d006a3d3201cc1bf1e5e00e401280551c7a0a7c14e8f591e4201341028f4c80733ce401881eb1ece0d7c0fc80a304ae094c7428c871e4100c60558025804a016c018822b04823c7a018c02500b63c741178f34804b0094018821f0072013c04580910392030c2d2808d022a312415580531a9e0aa47a1408d80b6023479c409180b6352a046cf4d04523c82045c05b011500e602d8039011738e471a82291c7500e60458031004a087c2cf80c30336195c02d82a528e200a2012c05b006200e4046827f0236009471c8e411c7a0a5c7218649009e19747234025807200c402d808d04fe046c0488f1d1d3603fc0128f25052e)) (q (ReplayFast.packedGroup 6 0x11ac0d58541001a1b2c364832706261bf40df83810566162c204859106ba10cc04981a9071a1382006c09700d6002c001852f08a206ac2a083e5001a02ac8b581bf0b16005400784cf0066001c0e4401589ba05cc038400fa51600340078227046607dc037835b089600841d1840b073210d2007d31b04ce01bc0384003801601ac0648002801b020415c4003809e02a405580250006002c2ac8555012e02ac155806b25aa00340ef83270d6e1ef40f485c8801b025c05582ab001a3f6c7c78247046239a49568fa4801b002c04b80ab0556372c035800d0a820c4c14283811cd200541f4916b172616749b680a4800702a40558025001601ac001807902ea003c0158049057e02f4019400f815202ac012800302ea019402780970556003c77981951d56041c92387691d9e430c1008097001e002c72686b1006e1f6406340bd809e025c05480ab055637040128003001601ac2a0831f192a1b247ea4003809e025c05480ab0556002c03580031f7a153411d8f8503ea012407b916b04cd02a603581eb0102032a039c39303b101ae035814b00e601ae04b800f001601ac57684e5017a11a44c687630f1e02a41cb890910120ab433a8067026e097a05ec00f00d61eac05e80ab03d60d7406d85e50bba0e0206dc7ab01a2051c0a081eb04c201b40108275039103460f5835d0b121a2c2118209210102f600580d1009e173404b800f00d62bb4272800b0de2393433f80bd109a215486187e70c164e9c25180370776131c1cb91d50efa1e3a05ec00b1c9a003c33f804f012e0aac2e68067043e1954329824f0c3e00dc22e81b10c6e000c060808280d7002c068854b01b601ac05580e5012e038c05e40e5812e019c00587d9006e11a402783df22d61d5205ec06b0179038e05580670306002c4c6852f009e2fec01b845d0c6e039206dc06b001639348b587a6818b18dc13e406b8016393404b806b018a013c06d87990eb214bc27280e3006e117431b854b0156019c072c0030106030440140e38016393406d86b3012e05641de839b01ae13bc8dc86a7216a182c05581eb17220d7494f8380818b060c005898d018a1c040d2879880d7036c0058e4d012e060c3ac832f0ef61ac401b813700fa11a4027806b07be0a2a06dc00b109e0342062c00b08d20312064c74101910346358807c818f01f433f82e70db222e4342409780161c4404b40c5931a1e5a05ed16b0f19025e2a5803080f70dc4140407788d2013a039c5e70015010e726800a8037056c03e40198e6e0f52009c06f0041003e876800a801b006c007859d03a9002e00580770f9e0034081867d00261b74078814700310036005800d093a01cc021816311d627e409282cb07f605ec0df9255078206ea021c077008601f403d800c80e7002c06380770f9e005c32f8207030601cc06d800d0a4a010c03e902b103641dc167835109c64a2c0bd81bf02a205848cd81c9019a09c203dc6cd070e197a03bc0c5017a01dc03d86e90016003494580d10cfe19ac0c1815909c648ac8cd835101c60fec03c806f024a035c1ad8021207600dc3fc809707a20e02071c0bd01a219ac062867f02b20034271919b019a01ec0c1922b06a201dc17f800b02f606fc0b082a7054235dc12a82b881a301ec94580c500ee1ba4021807d001a1abc068817b02fe06fc4278161024a1fdc271902b244e206c1a890c323aa072430c81f502620a9a068c0c50016031e1fd8081024a00c2062c07700f61ba4005815f02f601e416280e8817b01ec03b80da80f702f403d83ee817b0bfc005804300fa003403d86dd0cf6138c0c18159284206748cd83510a8a1ad437580cd017313ec0df948d02aa027e12a86d080f7010c03e800d070e01ea03bc00b008601f403b81fd00f6051c0a080e90fee213c3358aad0d320c4c3d0407b8086067a03bc13705fe002c021807d001a14942478539020640ac41b8387225a206c40e83950ea61bcc039867b0306508494a819d037e1f441a880a10d6a1bac9f983fd082e48e43ba879110be0f1421a4073801a04dc8968395008620dc33a8103001601cc1fd80770706118203bc00d026e010c0058103106e19d4896839500e60fec0df86fd013e055c35d86cf09b605c2039c12500e6020401840738dfa09440be921707ee453c2cc838306262a6c35d401982be45b4161837500f20ee2009c0430545002e006800b008601f41a3902b103a1fbc0098019009e01cc0e280a1017e0d943c8407380160064009800d2056207482d84e50086149424e8609013e071405f80bd022e0ecc0ab86bb25ce02e200cc01300160034272804300fa0d1c080902b103a416c2928609013e0064081828d03890066009800d09ca010c03e834702020064055800b2056207482d85250c121f043018063002a00840b080df02f604dc7c0916b025202fc1fa811e80c709d405b80c2803301ec18840138016040c09280250156038c00684e5001640ac40e905b0a4a040c092802501561824082803507c6100c00c947103d6004c225863c803300640058103024a00d420183e30016040c006804300fa0d1c33d8183004a02ac815881b20ee149424e88eb1196031416740198016040c092803508060f8c2038543008601f400684e52056207482d8525004a02ac3048105103641dc1a380cd01d6113422780130cf6) (ReplayFast.packedGroup 6 0x494a38403f808216ac0eb82b30046077c28b85030f8e001c01f84c307460c9c00a84e0807f16ac01f85ab03ae0acc0118326807f1b94375803e8083008c2d586e50dd60f241c281ab007f1aec28b850303ae0e8c369402d9cce3992011c5ab008e1ff41db400384660a6c0fc40019cbe00040118e771ce239d432480e3009d0006738823f1ce600b40018e5f043e39d4326804f0b1e39ec32d8e770b6200fc1c280011056080c41f40018b6239d42c7864d0dee39e42e78833106a10f440992a7000239ac17890b9263e134a000d47d1c5e000416e888b04ba396c0fa869b04fe0afc269403f9cea397c326804f1cf6196c73b85f50b62000410f858f007e104421f8627108e204c3078e750dee39e4a3e8e2f0dea204c95385f51cf600043948049008a025402c880f24fe2204354881b00d6124434d82dd04b900fe73a85f50826184442087cb007e0b4c052403f9cea002403e81bf0dee15fc73c402d9cbe39cc73a864d047e02ac0f781ed009e00040018e7b0cb639dc016803f08220ed403c843f09a609fc2ce8e5b010a27aa01fc5f50b1e19342098611107e18543da402d9cea39dc72f864d188220543d982ae8007027473d40019cea397c000804f0c92193473b80231ce50006000814d0c8a021c73a80991c4200fc0014001805a396c02080991cf6000432e81ae80030264710808700021d9c135802d1cb6010473a8e7b1cbe39cc2c792a71cee196c0d740878082026420984d31ce216ac02383b50311010604c826e807f1bdc0438e7a805b39c401f82630185008e0118e710cb2013c01680ad008239bc7258e5f0556073c3c4843d1cbe0aac0558259053a0a4471491b71cb502b60118099807e39c2016ce71004600b401fc1171c7500b60118e7504fe39c432c804f007e00b404c409d8ab238ea04cce5b0b3a01e4042860d25561e943e5809c805b39c432c804f0046397c73a80bf1cf60aac055802d03d6002403e86f7010f1b2c73c402d8b360722011ce5f1c4239d4061826f1ce216942db8659052e38a407d80870132008c62e87651cde1ec401680ac813303ec20983c5000202643b2821f0f6239fa016c099043e39fa011c02d016239bc011914281c7197473d40db8426013a016c02d0161000e001831c8197000c1ec40c780062032062c003048902f600187ea815b000c05640b180061eda054c003103102960018348813b000c1a640018006000204bc0030f050256001872e80ff000c395407980061c9a035c00314f9016600187208093000c38e404580061c0a021c0030d1d004e38b86ba801f071400182ed009e004c2ee81f90b8620347f7825b05c6003c7818f010c9a3bca007c0130012010c2ee81f90b82003c13f857d0ae21a9429986b70af6155c00f83a708660d0c28385b48087004c2be857b021608249ea4013809215c406081ff0ad5003e0048033074a04e2004c26d00b2004c80386910f7200248d0870b0a6e042c30980430a1a141c2898515080e102420584c90fa60e4c007853703da00840ae807880871ee429b83010866030422583b702ba02040bd40138a6e40f402280c10fae004c02c80090e1614dc34986fb0d8a1b2c18a8043218a01ac219850700f31384037c3ed03f101ae21485570a32020426a8070808b004c004810b0a7610dc1808743083e011428685070812018401083250d8a155c0ae846680b300240248537207a4c7c2b540138012042c85d86810dc61a0c00f86930d220c9492a8557072605740094049886e42e42b5400f8006203400481c911421b2c0fc829104b500260df8537021607240048059092617b4371800f03de012487a826d02160c3c1f1831b041215e2007c0030a6e072402c8061016200240078f972172270c05f880d0156002c03582ab009501ae7ec82df1f6501662bf8003039216a402c800903da0edc024800f0a6e042c03586fb0d961cdc39a86c507c6013c203843b101a184c049844b0936431431d831505b101ae08590bb0dc6103a02cc693174210b40614049817e030a004c38503560724007853702161b94803901500121f3428a818d0162008497a81e100b2030c21683f703f61f4a021c12b029d003e00790148027077c5dd400f8ad6071480386fb001e0f1427580bb0182004c34983c1008618d424d809c8087151c26c812502f1004e06080bb0216144428581332506112c35c8166801f401c29b810b001e14540999283031e0cdc19981c901624bd41ad821104f5003e3729007001e1a4c80385a7076e011c2b5400fa00e0124001880d200e13ac29b8691001e14349e6843b017e030410d836b024a349c1718d56801f450427589e307c60482005c5cd0095000e005800f00de004c00186f1008601aa009c00b001e2634027800302160fcc02190ed002601f434e83470d7e060c8888bfb0d9a1dd416580c480df13ac03e406b868e1a740c884fb0d7e0da442786cc8093142403f8369285d003e00780490015003e001800f009e01ac03780950f22123c021866f03261dd4001866f012a002c87686bf030601e488886cd0e6623ac05583df0e2101e60058003037e1504015884f0d9a058c1b486b917761384288834080df0d1c035c01300f900de01f859c8027002c39b800b0a62347a007c003001604041a382f300f9003603c8012800701ac00580030a5e))) (q (q (ReplayFast.packedGroup 6 0x27e32283ec8133101402740938416013a048c5fb009d022632280bc810720a40274067882a013a02bc64520c9015622f804e80a71cec02740418cba013a01cc657009d00b62f5804e8053175c02740278c8a190a00cc6450d75004e0e2807d001a11740008055009e02ac0cd842f0242179472680130abe2c4c04b8059015211245fd80cb03020e8c3e14013801a071400080ab0336030405d855902fa04142c1400d80020154055812107c617940e280010156066c060842f01760364010849b02ba06341ce400b801207ac0238391083a121a000c1210826003400086f100120b4c00580190c8a0e1432e806700263a4200cc00d0002002c00487c70242071400c819b0182013c155802700ce0f8c65f8e690d92180c225845502c20af49904027801a0004005819b00121a541938313090d002e00480470016013c01385cd07ee136c34a86d0804f04840e2819b018202ec02393ab00720fda005c00905a61bc409084130c8a0e14033800b1d1a004e4818564800304840e2800d0032066c06080bb00fa004c22f838500ce009c2e5837f0052090c0004029843e066c6608cbf005a1b1411f8233263e0af415a402780ce0222009c121009e0aac0e28019043e066c06080bb008e104c009802900823a3c7348fdb1f1e3f2c1fb802704ce3e92020c6bb0d8a151411f947d263e51341be82b48053004c00c8086802704840e28019009e0aac03e819b018210bc05d801300ce0f5c18982f5064e00a402086bb0612024c91e805080833f7437b8fe080531b2c3638dcd1b9602d4048812524910066090898d0356013c03385cd05564eac275807d002700b43658e68801b003403e800900320714006807d02b60a34012400d8ad6087c3788013038a066c060812104fe00342328083054a014c02b8b890052196c1bf4029809e0aac2e68dc31fae3f6c6e280410d8a1382006c1c50de2066c05d8121070a06ac1d5804f0556003424d815d00521aec028c5451c3100a610f8fdd0dee3f84945931e802707140cd80c1084e10bc05d81210052042445e805102ba020c624838503560f5c1d5804f01ea13840c3809900261c6c11c409d9976016204dc15d28fe050c2708139079d02662688098811b263422e85590c86023204cc4d70c69022604b809505f249fa03dc1bf00f60dc40d9408587f60f82039c437000e09ba037c0e704ea0a9a02ec3110201011e003856a8077100c1f180ef2791008e02c80790752025a00ec35b051100560928547027e1462003c015000e10b40e2400780de008c85c80070102095404f84db00e1001e01190b9002a003c037801d0b56011c01d81d7076e14cc86f81430baa01b40828085000e1604039827f017e049402e862d0bf5017603e8c4728f21aea003c533004600ec85c85ab000e075c0b583930646299402e85eb0d7603e41fc80bf0852049435e885a810b151c2838125017e10e2037c023002a003c00e90b9008e16ac0eb806f076e155c299868921ce01cc05f844b28fe04942a383dc80df008c85c8015008e00ec00383a5010209549f180710cda135412890e3029e04b464b93bf03f20a7407c401d802a011c01190b9000e26342978e4d003a0e9404081ab04aa092c03880b3029e04b4037401d802a007435185ab008e0edc04290df02de05d429785950ab626341f98e4d004615040eb85d50076013c03e80c7217216ac00380890d92017427080f9079610a41bd809700861a7428c818117f502262fc82e51fdd021600a85ab008e00741db8541004642e40eb84ad0d12439c00783dc80e7003c0398438803b00542d58047076e008c85c854103ae10b400e84ad0d12439c04285590ef20f72042c1d728fe18c41b0401d83ae437c0a18085075a041400e8257018609e419140858ab229943bc8249018501ce204816a802b008c85c804723be021401190b90b56011c1da8081002a180436a86d100e6136c2ac8070802b02040bf817b09be171c00a4085804642e42d58047076a020490d803b000e075c12a8085010e180434484ab02f6439c7dd82d109b2057401086bb0dd6026c34340878daa1e8435d4085804642e42d58047076a09540428081010e05ec30086390da2136c038818903220492043c15f002a04940c44085804642e42d58047076a01ce0408255242e1b44300817e807700240a440238046486c34d8ffb19622a2c0a585ab008e0ed40eb803b024a0fec0bd8603024e05841938021011202dc06e87ac8077008c01d921a80831bdc7ec403f9c9a016201cc1e10569008e0eb80472516001c3e38023010e00840f585ab024200fc04280c304ee010401c80728083075c02380210b561f1c0038040810b02ac02782ab251602140eb804700421f1c003842d0862325c0c581250ab602740ba800d060e026204ec7c7000e00e40ec81e10d9201c204cc5cd1f9900fe945803f010a021e05d8630810b16ac02381d7004205840be800d14be0eda01fc98d008e4a2c2d5812100461f1c00381d7024a062c64b80c304ee09d4010803f0856109201fc7c703ae00fc020c39310c900fe01f81ad01f100fe0af818b258a05ea01cc04f01560aac02385ab076e019c73286a10d36399c03e40238072008c1e280bf0d0500e62d581d70566008c0ef87c7008e001c020803f131a0d5434180bb03f216fc01c80b50896) (ReplayFast.packedGroup 6 0xc2c03e4031888200c2011c3c30841000ea288002800300040118002807b40c4001403b8002039400140398006000406e40378006000405e402f81aa000a016c00101ed00a602f8002804f022400140259232000a010d13b0005007e4298002803b0aac00140198c1a000a00ac64f0005004e2e68002801f000403c400d8032000a005c65500070004001844500f201640058013012e003403f800f01ce036c00a8043268642c200ad0ed001f1114001800d002a010c007861906de007200dc6d90035003e0258001088a0164006807f0d5e01e4009809707fe002c03e80c50db24cbc06d400d80060034007812522d602fa007c4450026025c00f8003001e18641ba801d80de06fc00e401f837a003685180670019004e03b8979001b11140cd8003024a009400380130155002e001800d0016025c03b802b015a0452005c00d0006002c0648114801743b4222800f0c32002a007c001087e056c062400b800201e404a800f13f60dbc0df8577019a07243cf800a801f000403c809502be066c4fd916b037e004c06681c903a2002a006c003001e04540418097000201e40078095000604548b8800c801f0004001844500b2066c03c8077012e007c029804700fa0084035852d0ad227742ca80a902de05d45b5856d037e0d44065800f015500861ed9486803f000403b809700f2000c42c8fd507b601aa00ec001039200dc0614013837e0da40b1800f9046024a004c4e70025000e0018009011e010a004c00f0012111400ac199000d004e93e881f216a206c3fa800d0fc2033430c8123061a07e2007c00308b500362538e6c8013000c22d80950002066c03c8fb900d20fec3ca81371f0201ac031832a800b22040354003801245ac00482d3000a012c03e81bf09d2013c055856b03ae07d4031928b0042037c0b0817b05de13ec00180990b22045c03a400383ae001400482d3009e06fc27487c70186045c001802900721b2441284828017291c30c84768013001422280090e2206e42b580070346058c3348872801300b4323400780b2010c04a814500fd001608981c4800300340028001000e002c00940018002004c002800a80030004004827f074e0052004c01d08c614bc2a08013000a00240008121001e02ac155802f000e06a41d381a721fa007c38c804d00ae027c2df8c94803f00047ea400f80260a6c14f800504b60074231852f00260304000800703d6047487e800f00f6009a00ec001024200741b78114803b00040908115031606fc00ac00106820724003801e8027000400281f88023055c0634005824200142318011024a009401680aa8023062c000801500221ba437e92c10aae007a008c005003a004401d800100e6007c009827f2802024405a88428027001400881c9002609dc0518029070100ee0c585470002001c03981c9085210c413b802906cd004600280010b4a16842d180b30162007c21b803d0021007600085b70336171414182b2802b001423640138002004c7fa8f9105d61b2c7f9401380020b8412686cb1f3900160df81c900260b4c004800d00fa0004090800704fe0e9c2d28913003e003c1a08005002a03f419f85c506e201fc021829300b100560008fbd1faa0b943658fd280270024006807d0182000409080c70ad6001c13f83a703d6007c1a180ab07160aac7e986f71f9d00360008072801718a412d40098002002429b804708661a54030400180160004055400b801a118c0d5845d001604840098e4d00fa025c34e86d91c9a43b4399804300fe035c04e40138016003400a85591c9a066c3bc81eb035603441ae81750026023200ac1c5018202eca38810503360082006c0470082086408584cd092a005400681c5085e02ec090832b075a05d40b08125003a151c01d8295031617fa020c121038a01040928015026e002c03e80c10176066c04a806b106e489433a80c703d602bc0704041802a04dc00681c5001601f406080bb0242066c04a806b0ace489433a80c703d602bc043802104aa0364071401d84aa07841fb4015801a071421780a1018202ec0238121002a0494258815f0dd205ec87380650102008409f80e309364584862809500d60ec40668335056100560e280c1017605e40ae81610dd20082006c1c50176066c0068015003a05fc1d6925502ba05f200ec015003a00b4130401d838a09fc0f780c1033602ec0908125071e151c00a800d0e9a00b40bd85ad0082107c61e801c80830714060819b01760e3c0bd9303065500560e2800d0336002c213842f018202ec023812100da008424d8041024a05d400a84b122c20ce433881c927c607bc1bd4041838a02ec060800d00aa002c0cd806d0042031c02081ef04fe066c010815d02f20eb409781390039010624d808b0be604bc32582d70d8a026a006c1eb039207140cd80c102420104092800d00da04fc01681b704b500360f580b7001a0982020c1eb039207140cd8055017604841e9805d0082071405d80c1033601b4a38802080bb0a3c1b180f4808309840209248801700240f5835d0336002c2be820f0711013e02e804e8077191401d40878c8a021a073c1c7009d0396322840281c719141f140dd8c8a4a82064c0c9009d02fe33b804e817b19140e6404d8c8a013205bc385009d02d624b804e81670b6c02740b18976013a056c0f3009d)) (q (ReplayFast.packedGroup 5 0x25400180130381004600e81c0800f000402c8e4d001e001c03e80190016000402c819b012a4e8440d881d0fea1fbc00a812507f6058c008809707ce0e541bb80170776446430c86eb231d005e360854526962eec1fb831315bd00460b186c10a8a00ac8368010802b000402c813b001e002c0008059012e0ffc599401182c60fec2a2802b078611cc671934b005a0cf428683568017000402c8e4d0016000402c8545012a0054008801700fa1ad400f801b205601ac0af906c803f003c008800100b21ad404b809527ce4e3200dc00f0032025c04a881d0fde0f9c1ca882110a2000402c801b00660fdc01b810f02320dca00dc00f000201640cd85cb064e0c4c01083090c3205da00bc15b0015005600783bb09b6137404a800b000201649d0881b0fea004404b83ff08864464066861906f250ec392401192f2002e006800b09b6000402c801127e6025a008c0950776136c007800100b24e8440d87f527ce4462006c001007d002e00080591c9a02540058015001a003c002807d0032000402c8ff11bfa01440b78f0305c60042002c00100b20014257400d8002016435a800c802b002c00080590d6a00d4006d3f30071002e007800700fa02549d0881d0fde000402c86b5001600d400693f3006d00360078019000201641fd83c3012e0f9c1ca93e507ee18642e580288017003c003807d003202549d0800100b21ad43758545024a002c088837102ae02e2005c00f07f62084428881d0fde025428e808500e20e542e5841b07ce00541fe80970c32008a003c00122960162000c00100fa005c38490ef2132001c58b88ea8003003c00b90ef0de2006429386d90086003400d80350aa600041f8800b0df219d400f804721ad007e007801721de010c006803500021cc403588eb00fe44448e184f707d500060078017001a00d487780430e12009c04b800100d623ac00f807f019600bc10b401b801e003400b90ef00861b6429380190ac2494c03588eb00fe42c443a907f0df219d436a914f128a0a140be400d8de2005c8778709001a00d46b3800702c61ae4018803b02a600da00bc01b08ea006c054871103360124022807d0016005c012807e802f003c03e80190a4e1b6437c867502c6005c3998b2910e6031c2ac81d127a24592012c00f0a4e006443b82932222470c05280cf01a613dc0c287ed0f9200f405387508017003c03e86d90032219c43691c3004a214403f809702c60da435c8733015600740df800b1186004c0a9401b801e02549d0881b009a006c4bc804a809b1c24003916b037e27e416587330be200340b69472800b003c33a86930009012e01280968083) (q (ReplayFast.packedGroup 2 0x3404a80030002016400586c127e6025c007843f000a016c01c8008800b00dc08a4003801e001c005800100b2066c0b180030e2202549d0882110a2001403e907d268e0db441180c70c32070c010938d00d6172c04b88730d2e0aea001c00f0016000402c800300320102001c00100b2002c0088007001a) (ReplayFast.packedGroup 0 0x1800b0002428c02140018332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32466 : (runProg 6 (evenMask 217) (s32466,get4 s32466 0) p32466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h40 h64 h76 h78 h87 h88 h92 h93 h118 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32466 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R (R Z7822 u40 40) u64 64),(R u1 Z4 1)⟩,⟨Z934,(R Z4859 u32 32),Z934,Z934⟩,⟨(R u45 Z1904 45),Z5646,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2719 113),(R Z6664 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3970,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5153 u32 32) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2095,(R Z5785 u32 32),Z2095,Z2095⟩,⟨(R Z2968 u60 60),(R Z6868 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4276 u32 32),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1361,Z5286,Z1361,Z1361⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3207 u94 94),(R Z7278 u40 40),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z5447 u22 22),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u113 Z2515 113),Z6330,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,(R Z7413 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,Z4903,Z990,Z990⟩,⟨(R Z1967 u40 40),Z5679,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2801,(R Z6721 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5188 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2175,Z5856,Z2175,Z2175⟩,⟨Z2991,(R Z6925 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R Z403 u88 88),Z4423,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1410 u92 92),Z5309,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2333 45),Z6162,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,(R (R Z7314 u16 16) u40 40),Z3261,Z3261⟩⟩,⟨⟨(R Z748 u16 16),Z4729,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R Z5479 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6394,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3519,(R (R Z7506 u40 40) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,(R Z5081 u78 78),Z1006,Z1006⟩,⟨(R Z2017 u40 40),Z5698,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u87 Z2833 87),(R (R Z6775 u16 16) u118 118),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z292,(R Z4168 u78 78),Z292,Z292⟩,⟨(R u93 Z1281 93),(R Z5216 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2216 43),(R Z5984 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),(R Z7057 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u76 Z488 76),Z4492,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5353 u32 32),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6226,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3307 124),(R (R Z7341 u16 16) u88 88),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z812,Z4777,Z812,Z812⟩,⟨(R u43 Z1801 43),(R Z5502 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2613 113),(R (R Z6470 u40 40) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3582,(R (R (R Z7648 u88 88) u92 92) u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5101 u22 22) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2079,(R Z5764 u32 32),Z2079,Z2079⟩,⟨(R (R Z2888 u88 88) u118 118),(R (R Z6823 u40 40) u88 88),(R (R Z2888 u88 88) u118 118),(R (R Z2888 u88 88) u118 118)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4216 u32 32),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1318 30),Z5253,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6038 u16 16),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u109 Z3137 109),(R (R Z7176 u16 16) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4566 u32 32),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u87 Z1603 87),Z5407,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2486 u108 108),(R Z6276 u16 16),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3373,(R (R Z7382 u16 16) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z904 u22 22),(R Z4809 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1866,(R Z5613 u32 32),Z1866,Z1866⟩,⟨Z2666,(R (R Z6556 u92 92) u118 118),Z2666,Z2666⟩,⟨Z3653,(R (R Z7687 u64 64) u88 88),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7834 u40 40),(R u1 Z18 1)⟩,⟨(R Z959 u23 23),(R Z4863 u32 32),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1924 109),(R Z5663 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2745,(R Z6674 u118 118),Z2745,Z2745⟩⟩,⟨⟨(R u1 Z200 1),(R Z3992 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z5164 u78 78),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2099,Z5816,Z2099,Z2099⟩,⟨(R u124 Z2975 124),(R Z6872 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z380,(R (R Z4330 u22 22) u32 32),Z380,Z380⟩,⟨Z1366,Z5292,Z1366,Z1366⟩,⟨(R u109 Z2320 109),Z6110,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7287 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z659 109),Z4652,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1678,(R Z5452 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2520 113),Z6342,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,(R (R Z7433 u64 64) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z994,(R (R Z5063 u32 32) u78 78),Z994,Z994⟩,⟨Z1976,Z5683,Z1976,Z1976⟩,⟨Z2815,(R Z6738 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z262,(R (R Z4130 u22 22) u78 78),Z262,Z262⟩,⟨(R (R u87 Z1199 87) u88 88),Z5196,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2180,Z5865,Z2180,Z2180⟩,⟨(R u43 Z3011 43),(R (R Z6931 u16 16) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z429,(R Z4431 u32 32),Z429,Z429⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R Z5317 u22 22) u32 32),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2338 45),Z6174,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3295 124),(R (R Z7319 u16 16) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z752,(R Z4752 u78 78),Z752,Z752⟩,⟨Z1772,(R Z5483 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R Z6410 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3525,(R (R Z7530 u64 64) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z1010,(R Z5086 u78 78),Z1010,Z1010⟩,⟨Z2022,Z5704,Z2022,Z2022⟩,⟨Z2844,(R Z6781 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R Z298 u78 78),(R Z4188 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1290,(R Z5221 u22 22),Z1290,Z1290⟩,⟨(R u43 Z2223 43),Z5998,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3083 124),(R Z7065 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u76 Z500 76),Z4505,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R u30 (R (R Z1540 u22 22) u29 29) 30) u32 32),Z5361,(R (R u30 (R (R Z1540 u22 22) u29 29) 30) u32 32),(R (R u30 (R (R Z1540 u22 22) u29 29) 30) u32 32)⟩,⟨Z2435,(R Z6238 u16 16),Z2435,Z2435⟩,⟨Z3314,(R (R Z7352 u16 16) u64 64),Z3314,Z3314⟩⟩,⟨⟨(R u76 Z822 76),Z4782,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1827 107),(R Z5588 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R Z6486 u88 88),Z2626,Z2626⟩,⟨Z3601,(R (R Z7667 u40 40) u88 88),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3874,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5129 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2083,(R Z5769 u32 32),Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z341,Z4230,Z341,Z341⟩,⟨(R u30 Z1324 30),(R Z5269 u32 32),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2299 45),(R Z6054 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),(R Z7183 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4574 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z5431 u22 22),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u49 Z2495 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3392,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z908 u22 22),(R Z4828 u32 32),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1873,Z5623,Z1873,Z1873⟩,⟨(R u124 Z2671 124),(R Z6608 u40 40),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3668,Z7724,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R (R Z7839 u40 40) u64 64) u118 118),(R u65 Z23 65)⟩,⟨Z970,Z4882,Z970,Z970⟩,⟨(R u109 Z1936 109),(R Z5667 u32 32),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2757 u22 22),(R Z6686 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z4004,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1187 87),(R Z5176 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5831,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z2983 124),(R (R Z6880 u64 64) u118 118),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z388,(R Z4340 u22 22),Z388,Z388⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R u109 Z2324 109),(R Z6124 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R (R Z7295 u16 16) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u30 Z677 30),Z4676,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5466 u22 22) u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6356 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,(R (R Z7447 u40 40) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,(R Z5069 u78 78),Z998,Z998⟩,⟨Z1987,Z5688,Z1987,Z1987⟩,⟨(R u87 Z2822 87),(R Z6758 u40 40),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4149 u32 32) u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1224 u22 22) u23 23),Z5206,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R Z2203 u108 108),Z5956,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u43 Z3019 43),(R Z7016 u40 40),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1503 93),(R Z5322 u22 22),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2358 109),(R Z6188 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3299,(R Z7327 u16 16),Z3299,Z3299⟩⟩,⟨⟨Z773,(R Z4762 u78 78),Z773,Z773⟩,⟨Z1778,(R Z5489 u22 22),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z6434 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3550,(R (R Z7591 u40 40) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R (R (R Z5092 u22 22) u32 32) u78 78),Z1018,Z1018⟩,⟨Z2043,(R Z5755 u32 32),Z2043,Z2043⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6792 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z304,Z4202,Z304,Z304⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨(R u107 Z2233 107),Z6010,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7117 u64 64) u88 88),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z512,Z4511,Z512,Z512⟩,⟨Z1572,(R Z5375 u32 32),Z1572,Z1572⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6248 u16 16) u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3321,(R (R (R Z7358 u16 16) u92 92) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4800 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5594,Z1837,Z1837⟩,⟨(R Z2650 u60 60),(R Z6518 u118 118),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3613,(R (R Z7675 u40 40) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3880,Z177,Z177⟩,⟨(R u87 Z1071 87),(R Z5133 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2087,(R Z5774 u32 32),Z2087,Z2087⟩,⟨(R u113 Z2937 113),(R (R Z6842 u40 40) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4239,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1342,(R Z5273 u32 32),Z1342,Z1342⟩,⟨(R u45 Z2307 45),Z6076,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3158,Z7200,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z593 76),(R Z4583 u32 32),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z5436 u22 22),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2506 113),(R Z6304 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3403,(R (R Z7392 u16 16) u118 118),Z3403,Z3403⟩⟩,⟨⟨Z923,(R Z4839 u32 32),Z923,Z923⟩,⟨Z1882,Z5631,Z1882,Z1882⟩,⟨Z2677,Z6634,Z2677,Z2677⟩,⟨Z3674,(R (R (R Z7755 u40 40) u92 92) u118 118),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7847 u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z981 87),Z4893,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1962,Z5673,Z1962,Z1962⟩,⟨Z2787,(R (R Z6700 u64 64) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),Z4020,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1191 87),(R Z5181 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5846,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2987 124),(R Z6916 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z397,(R Z4362 u22 22),Z397,Z397⟩,⟨Z1401,Z5303,Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z6142,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3246,(R Z7305 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨Z1743,(R (R Z5471 u22 22) u32 32),Z1743,Z1743⟩,⟨(R u49 Z2529 49),Z6374,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R (R Z7452 u64 64) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R Z5076 u78 78),Z1002,Z1002⟩,⟨(R Z1993 u118 118),Z5693,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u87 Z2829 87),(R (R Z6767 u16 16) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z277,(R Z4156 u78 78),Z277,Z277⟩,⟨(R Z1275 u29 29),(R (R Z5212 u22 22) u32 32),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2210 43),Z5972,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7026 u40 40) u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z466,(R Z4474 u32 32),Z466,Z466⟩,⟨(R u93 Z1510 93),(R Z5342 u32 32),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6210 u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3303 124),(R (R (R Z7337 u16 16) u40 40) u88 88),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u76 Z808 76),(R Z4769 u22 22),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1782,(R Z5494 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R Z6450 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,(R (R Z7644 u88 88) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5096 u22 22) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2048,(R Z5760 u32 32),Z2048,Z2048⟩,⟨Z2872,Z6801,Z2872,Z2872⟩⟩,⟨⟨Z318,Z4206,Z318,Z318⟩,⟨Z1310,(R Z5248 u32 32),Z1310,Z1310⟩,⟨(R u107 Z2237 107),(R Z6028 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3108 45),(R Z7160 u40 40),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4558 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1599 93),(R Z5380 u32 32),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2481,(R (R Z6256 u16 16) u92 92),Z2481,Z2481⟩,⟨Z3325,(R (R Z7371 u16 16) u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4805 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1858 u40 40),(R Z5609 u32 32),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2660,(R (R Z6548 u40 40) u92 92),Z2660,Z2660⟩,⟨Z3635,(R Z7680 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3884,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1078,(R (R Z5149 u32 32) u78 78),Z1078,Z1078⟩,⟨Z2091,(R Z5779 u32 32),Z2091,Z2091⟩,⟨Z2956,(R Z6846 u92 92),Z2956,Z2956⟩⟩,⟨⟨Z354,Z4247,Z354,Z354⟩,⟨(R (R Z1355 u92 92) u94 94),Z5281,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2311 45),(R Z6086 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3179 u64 64),(R Z7235 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4600,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R u87 Z1618 87),(R Z5442 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),Z6318,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R Z7399 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z930,Z4844,Z930,Z930⟩,⟨(R Z1888 u108 108),Z5638,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u49 Z2688 49),(R Z6650 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3683,(R Z7760 u92 92),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R (R Z7829 u64 64) u118 118),(R u1 Z8 1)⟩,⟨Z936,(R Z4860 u32 32),Z936,Z936⟩,⟨(R u45 Z1905 45),Z5648,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),(R Z6666 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z190,(R Z3980 u78 78),Z190,Z190⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R Z5155 u32 32) u78 78),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨Z2096,(R Z5788 u32 32),Z2096,Z2096⟩,⟨Z2971,(R Z6869 u40 40),Z2971,Z2971⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4312,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1362,Z5287,Z1362,Z1362⟩,⟨(R u109 Z2316 109),Z6104,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3208 u94 94) u118 118),(R (R Z7279 u40 40) u118 118),(R (R Z3208 u94 94) u118 118),(R (R Z3208 u94 94) u118 118)⟩⟩,⟨⟨(R u45 Z622 45),Z4636,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z5448 u22 22),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2516 113),Z6332,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,(R (R Z7424 u88 88) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z991,(R Z5057 u78 78),Z991,Z991⟩,⟨(R Z1969 u40 40),Z5680,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2804,(R Z6725 u40 40),Z2804,Z2804⟩⟩,⟨⟨Z249,Z4044,Z249,Z249⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5189 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2176,Z5858,Z2176,Z2176⟩,⟨Z2992,(R (R Z6926 u16 16) u40 40),Z2992,Z2992⟩⟩,⟨⟨(R Z404 u88 88),Z4424,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1411 u92 92),Z5312,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2334 45),(R Z6166 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3262,(R Z7315 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R Z749 u16 16),Z4731,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R Z5480 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6398 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3521,(R Z7507 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1007,(R Z5082 u78 78),Z1007,Z1007⟩,⟨(R Z2018 u40 40),Z5700,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2834,(R Z6776 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z294 u78 78),(R Z4172 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1283,(R Z5217 u22 22),Z1283,Z1283⟩,⟨(R u43 Z2217 43),Z5986,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),(R (R Z7058 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z489 76),Z4496,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5356,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6230 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3308 124),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z813,Z4778,Z813,Z813⟩,⟨(R u107 Z1815 107),(R Z5504 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z6474 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3585,(R (R Z7649 u88 88) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1042,(R (R Z5117 u32 32) u78 78),Z1042,Z1042⟩,⟨Z2080,(R Z5766 u32 32),Z2080,Z2080⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z6824 u88 88),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨Z335,Z4220,Z335,Z335⟩,⟨(R u30 Z1319 30),Z5254,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2243 43),(R Z6040 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3139 109),(R Z7177 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4568 u32 32),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1605,Z5410,Z1605,Z1605⟩,⟨(R u49 Z2490 49),(R (R Z6278 u16 16) u118 118),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R (R Z7383 u16 16) u40 40),Z3375,Z3375⟩⟩,⟨⟨(R Z905 u22 22),(R Z4811 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1867,(R Z5615 u32 32),Z1867,Z1867⟩,⟨(R u124 Z2668 124),(R Z6558 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3654,(R Z7695 u92 92),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7835 u40 40),(R u65 Z19 65)⟩,⟨(R u87 Z967 87),(R Z4864 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 Z1925 109),(R Z5664 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2746,(R Z6676 u118 118),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z206 1),Z3997,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z5166 u78 78),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨Z2100,Z5822,Z2100,Z2100⟩,⟨(R u124 Z2976 124),(R (R Z6873 u40 40) u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z381,(R (R Z4331 u22 22) u32 32),Z381,Z381⟩,⟨Z1371,Z5294,Z1371,Z1371⟩,⟨(R u109 Z2321 109),Z6112,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3229,(R (R Z7289 u64 64) u118 118),Z3229,Z3229⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4656,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5453 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6346 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R Z7434 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,(R Z5066 u78 78),Z995,Z995⟩,⟨Z1980,Z5685,Z1980,Z1980⟩,⟨Z2816,(R Z6742 u40 40),Z2816,Z2816⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4132 u22 22) u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1220,(R Z5198 u32 32),Z1220,Z1220⟩,⟨Z2198,Z5868,Z2198,Z2198⟩,⟨(R u43 Z3015 43),(R (R Z6976 u40 40) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4432 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1436 u12 12) u32 32) u60 60),(R Z5318 u22 22),(R (R (R Z1436 u12 12) u32 32) u60 60),(R (R (R Z1436 u12 12) u32 32) u60 60)⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3296 124),(R (R Z7320 u16 16) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z753,(R (R Z4753 u22 22) u78 78),Z753,Z753⟩,⟨Z1773,(R Z5484 u22 22),Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3545,(R Z7551 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1011,(R Z5087 u78 78),Z1011,Z1011⟩,⟨Z2028,Z5707,Z2028,Z2028⟩,⟨Z2847,(R Z6783 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R Z299 u78 78),Z4192,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1292 93),Z5235,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2224 43),Z6002,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3089 124),(R (R Z7067 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4507,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R u30 (R (R Z1541 u22 22) u29 29) 30) u32 32),Z5362,(R (R u30 (R (R Z1541 u22 22) u29 29) 30) u32 32),(R (R u30 (R (R Z1541 u22 22) u29 29) 30) u32 32)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6240 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3317,(R (R Z7355 u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z823,Z4783,Z823,Z823⟩,⟨(R u107 Z1828 107),Z5591,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R (R Z6490 u64 64) u88 88),Z2628,Z2628⟩,⟨Z3602,(R (R Z7672 u64 64) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z174,Z3875,Z174,Z174⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5130 u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2084,(R Z5770 u32 32),Z2084,Z2084⟩,⟨Z2916,(R Z6829 u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u87 Z342 87),Z4232,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1325 30),(R Z5270 u32 32),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2300 45),(R Z6062 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7186 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4576 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1610 93),(R (R Z5433 u22 22) u32 32),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2496 49),Z6294,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3394,(R (R Z7388 u16 16) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z920,Z4832,Z920,Z920⟩,⟨Z1875,Z5624,Z1875,Z1875⟩,⟨(R u124 Z2672 124),(R Z6626 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3670,(R Z7727 u118 118),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7841 u40 40) u64 64),(R u65 Z24 65)⟩,⟨Z971,Z4888,Z971,Z971⟩,⟨Z1943,(R Z5668 u32 32),Z1943,Z1943⟩,⟨(R Z2758 u22 22),(R Z6690 u118 118),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4010 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1188 87),(R Z5177 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5837,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z2984 124),(R Z6885 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z390,(R Z4344 u22 22),Z390,Z390⟩,⟨Z1386,Z5299,Z1386,Z1386⟩,⟨(R u109 Z2325 109),Z6126,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),(R Z7296 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u30 Z679 30),Z4690,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5467 u22 22) u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z6358,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,(R Z7448 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z5071 u78 78),Z999,Z999⟩,⟨(R Z1990 u118 118),Z5689,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u87 Z2823 87),(R Z6764 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4150 u32 32) u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),Z5207,(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R Z2204 u108 108),Z5960,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7021 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4465,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1504 93),(R Z5323 u22 22),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2360 109),Z6190,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3300,(R (R Z7331 u16 16) u64 64),Z3300,Z3300⟩⟩,⟨⟨Z774,(R Z4763 u78 78),Z774,Z774⟩,⟨Z1779,(R Z5490 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z6438,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3551,(R Z7638 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,(R (R Z5093 u22 22) u78 78),Z1019,Z1019⟩,⟨Z2044,(R Z5756 u32 32),Z2044,Z2044⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6794 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z305,Z4203,Z305,Z305⟩,⟨Z1307,Z5243,Z1307,Z1307⟩,⟨(R u107 Z2234 107),(R Z6014 u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7131 u40 40) u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u43 Z525 43),Z4512,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,(R Z5376 u32 32),Z1591,Z1591⟩,⟨Z2475,(R Z6252 u16 16),Z2475,Z2475⟩,⟨Z3322,(R (R Z7359 u16 16) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4801 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,Z5596,Z1840,Z1840⟩,⟨Z2651,(R Z6538 u92 92),Z2651,Z2651⟩,⟨Z3620,(R (R Z7676 u40 40) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3881,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u87 Z1072 87),(R Z5134 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2088,(R Z5775 u32 32),Z2088,Z2088⟩,⟨Z2942,(R Z6843 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z346 87),Z4240,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1343,(R Z5275 u32 32),Z1343,Z1343⟩,⟨(R u45 Z2308 45),(R Z6078 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u30 Z3165 30),(R (R Z7232 u40 40) u88 88),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4584 u32 32),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1614 93),(R Z5438 u22 22),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2507 113),(R Z6309 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3415,(R (R Z7393 u16 16) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z924,Z4841,Z924,Z924⟩,⟨(R Z1884 u108 108),Z5632,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2681,(R Z6638 u118 118),Z2681,Z2681⟩,⟨Z3675,(R (R Z7757 u40 40) u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7850 u64 64) u118 118),(R u65 Z29 65)⟩,⟨Z982,Z4896,Z982,Z982⟩,⟨(R Z1964 u40 40),Z5675,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2789,(R Z6706 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1192 87),(R Z5182 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5849,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2988 124),(R Z6918 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4364 u22 22),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1407 u92 92),Z5305,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2330 45),(R Z6146 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3248,(R (R Z7306 u16 16) u64 64),Z3248,Z3248⟩⟩,⟨⟨Z741,Z4708,Z741,Z741⟩,⟨Z1745,(R (R Z5472 u22 22) u32 32),Z1745,Z1745⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3510,(R Z7477 u40 40),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R (R Z5078 u32 32) u78 78),Z1003,Z1003⟩,⟨(R Z1994 u118 118),Z5694,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2830,(R (R Z6769 u16 16) u92 92),Z2830,Z2830⟩⟩,⟨⟨Z283,(R Z4160 u78 78),Z283,Z283⟩,⟨(R Z1276 u29 29),(R Z5213 u22 22),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2212 43),Z5974,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),(R Z7035 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z477,(R Z4476 u32 32),Z477,Z477⟩,⟨(R (R u93 Z1513 93) u94 94),Z5346,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6214,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3304,(R (R Z7338 u16 16) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u76 Z809 76),Z4771,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1784,(R Z5497 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R (R Z6453 u88 88) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R (R Z7645 u88 88) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5097 u22 22) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2076,(R Z5761 u32 32),Z2076,Z2076⟩,⟨Z2874,(R Z6808 u92 92),Z2874,Z2874⟩⟩,⟨⟨Z328,Z4207,Z328,Z328⟩,⟨(R u30 Z1312 30),Z5249,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2238 107),Z6032,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3117 45),(R (R Z7162 u40 40) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4560 u32 32),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5381 u32 32),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R Z2482 u108 108),(R Z6266 u16 16),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3327,(R (R Z7377 u16 16) u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4806 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1859 u40 40),(R Z5610 u32 32),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u124 Z2662 124),(R Z6550 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3637,(R (R Z7681 u64 64) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3885,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5150 u32 32) u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2092,(R Z5781 u32 32),Z2092,Z2092⟩,⟨Z2963,(R (R Z6847 u64 64) u92 92),Z2963,Z2963⟩⟩,⟨⟨Z356,Z4248,Z356,Z356⟩,⟨(R (R Z1356 u92 92) u94 94),Z5283,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2312 45),Z6094,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3185,(R (R Z7237 u64 64) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4616,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1661,(R (R Z5444 u22 22) u32 32),Z1661,Z1661⟩,⟨(R u113 Z2511 113),Z6322,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,(R Z7401 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z931,Z4845,Z931,Z931⟩,⟨(R Z1889 u108 108),Z5639,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u49 Z2693 49),(R Z6652 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3684,(R (R Z7763 u92 92) u118 118),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R Z7831 u64 64),(R u1 Z9 1)⟩,⟨(R Z957 u23 23),(R Z4861 u32 32),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1913,Z5649,Z1913,Z1913⟩,⟨(R Z2731 u118 118),(R (R Z6670 u40 40) u64 64),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z194,Z3982,Z194,Z194⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z5156 u32 32) u78 78),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2097,Z5801,Z2097,Z2097⟩,⟨(R Z2972 u60 60),(R (R Z6870 u40 40) u118 118),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4324 u22 22),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1363,Z5290,Z1363,Z1363⟩,⟨(R u109 Z2317 109),(R Z6105 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3209 u94 94) u118 118),(R Z7283 u118 118),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨(R u45 Z631 45),Z4644,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5449 u22 22),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u113 Z2518 113),(R Z6334 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,(R (R Z7428 u40 40) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R (R Z5058 u22 22) u78 78),Z992,Z992⟩,⟨Z1970,Z5681,Z1970,Z1970⟩,⟨(R Z2809 u23 23),(R Z6730 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z258,Z4048,Z258,Z258⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5192 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2177,Z5859,Z2177,Z2177⟩,⟨Z2997,(R Z6927 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z405 u88 88),(R Z4429 u32 32),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1412,(R Z5314 u22 22),Z1412,Z1412⟩,⟨(R u45 Z2336 45),(R Z6168 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,(R (R Z7316 u16 16) u118 118),Z3263,Z3263⟩⟩,⟨⟨Z750,Z4732,Z750,Z750⟩,⟨Z1768,(R Z5481 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2552 113),(R Z6402 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3522,(R (R Z7511 u64 64) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,(R Z5083 u78 78),Z1008,Z1008⟩,⟨(R Z2020 u40 40),Z5701,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2840,(R Z6777 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z295 u78 78),(R Z4176 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R Z5218 u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2218 43),(R Z5990 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3079 124),(R (R Z7062 u16 16) u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z495,Z4498,Z495,Z495⟩,⟨(R u93 Z1518 93),Z5357,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6232 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3309 124),(R (R Z7343 u16 16) u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u76 Z820 76),Z4779,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u107 Z1818 107),(R Z5505 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z6476 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3587,(R (R (R Z7651 u64 64) u88 88) u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5121 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2081,(R Z5767 u32 32),Z2081,Z2081⟩,⟨(R Z2891 u88 88),(R (R Z6825 u88 88) u118 118),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u87 Z336 87),Z4224,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1320 30),Z5256,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2244 43),Z6044,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7178 u16 16) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4570 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1606 87),Z5411,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2491 49),(R Z6286 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3378,(R (R (R Z7384 u16 16) u40 40) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z906 u22 22),(R Z4812 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1869,(R Z5616 u32 32),Z1869,Z1869⟩,⟨(R u124 Z2669 124),(R Z6562 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3656,(R (R Z7696 u64 64) u92 92),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R (R Z7837 u40 40) u118 118),(R u65 Z20 65)⟩,⟨(R u87 Z968 87),(R Z4866 u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1930 109),(R Z5665 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,Z6678,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z4001,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1185 87),(R Z5171 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2101,Z5826,Z2101,Z2101⟩,⟨Z2978,(R Z6874 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z384,(R (R Z4332 u22 22) u32 32),Z384,Z384⟩,⟨Z1372,Z5296,Z1372,Z1372⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),(R Z7291 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4668,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5464 u22 22) u32 32),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R Z6348 u64 64),Z2522,Z2522⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z996,(R Z5067 u78 78),Z996,Z996⟩,⟨Z1982,Z5686,Z1982,Z1982⟩,⟨(R u87 Z2817 87),(R Z6747 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z269,(R Z4142 u78 78),Z269,Z269⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),Z5201,(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨Z2201,Z5871,Z2201,Z2201⟩,⟨(R u43 Z3016 43),(R (R Z6978 u88 88) u118 118),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4444,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),(R Z5319 u22 22),(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3297 124),(R (R Z7322 u16 16) u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z758,(R Z4756 u78 78),Z758,Z758⟩,⟨Z1774,(R Z5486 u22 22),Z1774,Z1774⟩,⟨(R Z2574 u118 118),(R Z6426 u40 40),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3546,(R (R Z7568 u88 88) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1012,(R (R Z5089 u22 22) u78 78),Z1012,Z1012⟩,⟨Z2029,(R Z5753 u32 32),Z2029,Z2029⟩,⟨Z2853,(R Z6787 u40 40),Z2853,Z2853⟩⟩,⟨⟨Z300,(R Z4196 u22 22),Z300,Z300⟩,⟨(R u93 Z1293 93),(R Z5237 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2225 43),(R Z6006 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7076 u40 40),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z505,Z4508,Z505,Z505⟩,⟨(R (R u30 (R (R Z1543 u22 22) u29 29) 30) u32 32),(R Z5373 u32 32),(R (R u30 (R (R Z1543 u22 22) u29 29) 30) u32 32),(R (R u30 (R (R Z1543 u22 22) u29 29) 30) u32 32)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6242 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R (R (R Z7356 u16 16) u40 40) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z827 u78 78),(R Z4789 u32 32),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1830 107),Z5592,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2647,(R (R Z6492 u64 64) u88 88),Z2647,Z2647⟩,⟨Z3603,(R (R Z7673 u40 40) u88 88),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3877,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5131 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2085,(R Z5772 u32 32),Z2085,Z2085⟩,⟨(R u113 Z2924 113),(R Z6833 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4236,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1326 30),(R Z5271 u32 32),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2301 45),(R Z6064 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7187 u16 16) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4581 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1611 93),(R Z5434 u22 22),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2499 49),Z6296,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,(R Z7389 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z921,Z4834,Z921,Z921⟩,⟨Z1876,Z5626,Z1876,Z1876⟩,⟨Z2673,(R Z6628 u64 64),Z2673,Z2673⟩,⟨Z3671,(R (R Z7753 u64 64) u92 92),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R (R Z7842 u40 40) u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z979 87),Z4889,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1949,(R Z5670 u32 32),Z1949,Z1949⟩,⟨(R Z2759 u22 22),(R Z6694 u118 118),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4012 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1189 87),(R Z5178 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5841,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2985 124),(R Z6895 u40 40),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z392,(R Z4352 u22 22),Z392,Z392⟩,⟨Z1397,Z5301,Z1397,Z1397⟩,⟨(R u109 Z2326 109),(R Z6130 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,(R (R Z7297 u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u30 Z688 30),Z4692,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1731,(R (R Z5468 u22 22) u32 32),Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R Z6362 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R Z7450 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1000,(R Z5072 u78 78),Z1000,Z1000⟩,⟨Z1991,Z5691,Z1991,Z1991⟩,⟨Z2827,(R Z6765 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4151 u32 32) u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z5209 u22 22),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R Z2205 u108 108),Z5962,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7023 u40 40) u118 118),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z455,Z4467,Z455,Z455⟩,⟨(R u93 Z1505 93),(R Z5325 u22 22),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2361 109),(R Z6194 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3301 124),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z775,(R Z4766 u78 78),Z775,Z775⟩,⟨Z1780,(R Z5492 u22 22),Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z6442,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3553,(R (R Z7639 u88 88) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z5094 u22 22) u78 78),Z1025,Z1025⟩,⟨Z2046,(R Z5757 u32 32),Z2046,Z2046⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6796 u92 92),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z307,Z4204,Z307,Z307⟩,⟨(R u30 Z1308 30),Z5245,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2235 107),Z6018,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7157 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4554 u32 32),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),(R Z5377 u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨Z2476,(R (R Z6253 u16 16) u92 92),Z2476,Z2476⟩,⟨Z3323,(R (R Z7360 u16 16) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4803 u22 22) u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1841,Z5597,Z1841,Z1841⟩,⟨(R Z2652 u60 60),(R Z6542 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3632,(R (R (R Z7677 u40 40) u64 64) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z180,Z3882,Z180,Z180⟩,⟨(R u93 Z1076 93),(R Z5136 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2089,(R Z5777 u32 32),Z2089,Z2089⟩,⟨Z2946,(R (R Z6844 u92 92) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z348,Z4245,Z348,Z348⟩,⟨Z1353,(R Z5276 u32 32),Z1353,Z1353⟩,⟨(R u45 Z2309 45),Z6082,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u30 Z3167 30),(R Z7233 u88 88),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4586 u32 32),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u87 Z1615 87),(R Z5439 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2508 113),(R Z6310 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,(R (R (R Z7394 u16 16) u64 64) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z926,Z4842,Z926,Z926⟩,⟨(R Z1885 u108 108),Z5636,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2682 49),Z6642,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3680,(R (R (R Z7758 u40 40) u64 64) u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7851 u64 64) u118 118),(R u65 Z30 65)⟩,⟨Z986,Z4897,Z986,Z986⟩,⟨(R Z1965 u40 40),Z5676,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2792,(R Z6708 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z239 65),Z4028,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1193 87),(R Z5185 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,Z5852,Z2155,Z2155⟩,⟨Z2989,(R (R Z6920 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z401,(R Z4368 u22 22),Z401,Z401⟩,⟨(R Z1408 u92 92),Z5306,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6154 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R (R Z7308 u16 16) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z746 u16 16),Z4716,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1746,(R Z5473 u22 22),Z1746,Z1746⟩,⟨(R u49 Z2531 49),(R Z6386 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3514,(R (R Z7478 u40 40) u64 64),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,(R Z5079 u78 78),Z1004,Z1004⟩,⟨(R Z1995 u118 118),Z5696,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u87 Z2831 87),(R (R Z6773 u16 16) u40 40),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z285,(R Z4164 u78 78),Z285,Z285⟩,⟨Z1278,(R Z5214 u22 22),Z1278,Z1278⟩,⟨(R u43 Z2213 43),Z5978,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R Z7054 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z478,Z4484,Z478,Z478⟩,⟨(R (R u93 Z1514 93) u94 94),Z5348,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6218 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3305,(R (R (R Z7339 u16 16) u88 88) u118 118),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z810 76),Z4772,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u43 Z1789 43),(R Z5498 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3578,(R (R (R Z7646 u40 40) u88 88) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),(R (R Z5098 u22 22) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2077,(R Z5762 u32 32),Z2077,Z2077⟩,⟨Z2883,(R Z6812 u40 40),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z329 87),Z4208,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1313 30),Z5251,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2239 107),Z6034,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3119 45),(R Z7171 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4562 u32 32),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1601 93),Z5402,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2483 u108 108),(R (R Z6272 u16 16) u40 40),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3328,(R Z7378 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4807 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1862 u40 40),(R Z5611 u32 32),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u124 Z2663 124),(R Z6552 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3639,(R (R (R Z7684 u64 64) u88 88) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3886,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z5151 u32 32) u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2093,(R Z5782 u32 32),Z2093,Z2093⟩,⟨Z2965,(R Z6857 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z359,Z4252,Z359,Z359⟩,⟨(R (R Z1359 u92 92) u94 94),Z5284,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2313 109),Z6096,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3205 u118 118),(R Z7255 u92 92),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4620,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5445 u22 22),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2512 113),(R Z6326 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7406,Z3460,Z3460⟩⟩,⟨⟨Z932,Z4847,Z932,Z932⟩,⟨Z1890,Z5641,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R (R Z6658 u40 40) u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3688,(R (R (R Z7765 u64 64) u92 92) u118 118),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R (R Z7833 u40 40) u118 118),(R u1 Z12 1)⟩,⟨(R Z958 u23 23),(R Z4862 u32 32),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1918 109),Z5652,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2736,(R (R Z6672 u40 40) u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z195 1),Z3984,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z5159 u78 78),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨Z2098,Z5805,Z2098,Z2098⟩,⟨(R u124 Z2973 124),(R Z6871 u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4329 u22 22) u32 32),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1365,Z5291,Z1365,Z1365⟩,⟨(R u109 Z2319 109),(R Z6108 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3210 u94 94) u118 118),Z7284,(R (R Z3210 u94 94) u118 118),(R (R Z3210 u94 94) u118 118)⟩⟩,⟨⟨(R u109 Z657 109),Z4648,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R Z5450 u22 22),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2519 113),Z6338,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R Z7429 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,(R Z5061 u78 78),Z993,Z993⟩,⟨Z1973,Z5682,Z1973,Z1973⟩,⟨(R Z2810 u23 23),(R Z6732 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z260,(R Z4124 u78 78),Z260,Z260⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5193 u22 22),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2178,Z5862,Z2178,Z2178⟩,⟨Z2999,(R (R Z6928 u16 16) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),(R Z4430 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1415,(R Z5315 u22 22),Z1415,Z1415⟩,⟨(R u45 Z2337 45),(R Z6170 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3291 124),(R Z7317 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z751,(R Z4751 u78 78),Z751,Z751⟩,⟨Z1771,(R Z5482 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z6406,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3524,(R Z7526 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R Z5084 u78 78),Z1009,Z1009⟩,⟨(R Z2021 u40 40),Z5703,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2841,(R (R Z6778 u16 16) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z297 u78 78),(R Z4184 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5220 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2222 43),(R Z5992 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3080 124),(R Z7063 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4500,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u30 Z1538 30),Z5358,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3310,(R Z7351 u16 16),Z3310,Z3310⟩⟩,⟨⟨(R u76 Z821 76),Z4780,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1819 107),(R Z5508 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R (R Z6478 u88 88) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3598,(R (R Z7661 u40 40) u88 88),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5128 u32 32) u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2082,(R Z5768 u32 32),Z2082,Z2082⟩,⟨(R (R Z2892 u88 88) u118 118),(R Z6827 u88 88),(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R u87 Z340 87),Z4228,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1323,(R Z5268 u32 32),Z1323,Z1323⟩,⟨(R u43 Z2247 43),Z6050,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),(R (R Z7182 u16 16) u40 40),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4572 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1607 87),Z5417,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2492 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3380,(R (R Z7385 u16 16) u40 40),Z3380,Z3380⟩⟩,⟨⟨Z907,Z4826,Z907,Z907⟩,⟨Z1870,Z5619,Z1870,Z1870⟩,⟨Z2670,(R (R Z6566 u64 64) u92 92),Z2670,Z2670⟩,⟨Z3658,(R Z7723 u118 118),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R (R Z7838 u40 40) u118 118),(R u65 Z22 65)⟩,⟨(R u87 Z969 87),(R Z4867 u32 32),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1931 109),(R Z5666 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2756 u22 22),Z6682,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z4003,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1186 87),(R Z5172 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5827,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2979,(R Z6877 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z386,(R Z4336 u22 22),Z386,Z386⟩,⟨Z1383,Z5297,Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z6118,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R Z7293 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4672,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5465 u22 22) u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,(R Z7445 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,(R Z5068 u78 78),Z997,Z997⟩,⟨Z1984,Z5687,Z1984,Z1984⟩,⟨(R u87 Z2820 87),(R Z6754 u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4144 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),Z5203,(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨(R Z2202 u108 108),Z5954,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u43 Z3018 43),(R (R Z6981 u64 64) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),(R Z5321 u22 22),(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2357 109),(R Z6186 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3298,(R (R Z7326 u16 16) u40 40),Z3298,Z3298⟩⟩,⟨⟨Z772,(R (R Z4758 u32 32) u78 78),Z772,Z772⟩,⟨Z1775,(R Z5487 u22 22),Z1775,Z1775⟩,⟨Z2575,Z6430,Z2575,Z2575⟩,⟨Z3547,(R Z7573 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1014,(R (R Z5090 u22 22) u78 78),Z1014,Z1014⟩,⟨Z2032,(R Z5754 u32 32),Z2032,Z2032⟩,⟨(R (R Z2861 u40 40) u64 64),Z6788,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z302,Z4201,Z302,Z302⟩,⟨(R u93 Z1299 93),Z5241,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2232 107),(R Z6008 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7112 u40 40) u88 88),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4509,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u32 32),(R Z5374 u32 32),(R (R u30 (R Z1545 u22 22) 30) u32 32),(R (R u30 (R Z1545 u22 22) 30) u32 32)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6246 u16 16) u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3320,(R (R Z7357 u16 16) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4791,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5593,Z1833,Z1833⟩,⟨(R Z2649 u60 60),(R Z6494 u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3609,(R (R (R Z7674 u40 40) u88 88) u118 118),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3878,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5132 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2086,(R Z5773 u32 32),Z2086,Z2086⟩,⟨(R u113 Z2928 113),(R Z6841 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z344,Z4237,Z344,Z344⟩,⟨Z1341,(R Z5272 u32 32),Z1341,Z1341⟩,⟨(R u45 Z2306 45),Z6074,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7192 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4582 u32 32),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5435 u22 22),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2505 49),Z6298,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7390 u16 16),Z3399,Z3399⟩⟩,⟨⟨Z922,Z4837,Z922,Z922⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨(R u124 Z2674 124),(R Z6630 u40 40),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3672,(R (R Z7754 u40 40) u92 92),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7845 u64 64) u118 118),(R u65 Z27 65)⟩,⟨(R u87 Z980 87),Z4892,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1950,(R Z5671 u32 32),Z1950,Z1950⟩,⟨(R Z2760 u22 22),(R (R Z6698 u64 64) u118 118),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z4016,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),(R Z5179 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5842,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),(R Z6900 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z394,(R Z4356 u22 22),Z394,Z394⟩,⟨Z1400,Z5302,Z1400,Z1400⟩,⟨(R u109 Z2327 109),Z6138,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3238,(R Z7302 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R Z693 u16 16),Z4696,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1742,(R (R Z5469 u22 22) u32 32),Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z6364 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R Z7451 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,(R (R Z5073 u22 22) u78 78),Z1001,Z1001⟩,⟨(R Z1992 u118 118),Z5692,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u87 Z2828 87),(R Z6766 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z276,(R (R Z4152 u32 32) u78 78),Z276,Z276⟩,⟨Z1254,(R Z5210 u22 22),Z1254,Z1254⟩,⟨Z2206,Z5970,Z2206,Z2206⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7024 u40 40),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z459,Z4468,Z459,Z459⟩,⟨(R u93 Z1509 93),(R Z5326 u22 22),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2363 109),Z6206,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3302 124),(R (R Z7336 u16 16) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z776,(R Z4767 u78 78),Z776,Z776⟩,⟨Z1781,(R Z5493 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z6448 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3557,(R Z7640 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z5095 u22 22) u78 78),Z1031,Z1031⟩,⟨Z2047,(R Z5759 u32 32),Z2047,Z2047⟩,⟨Z2871,(R Z6800 u40 40),Z2871,Z2871⟩⟩,⟨⟨Z309,Z4205,Z309,Z309⟩,⟨Z1309,Z5246,Z1309,Z1309⟩,⟨(R u107 Z2236 107),Z6022,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R (R Z7159 u40 40) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u43 Z530 43),(R Z4556 u32 32),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1594 u23 23) u29 29) u32 32),(R Z5378 u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32)⟩,⟨Z2477,(R (R Z6254 u16 16) u92 92),Z2477,Z2477⟩,⟨Z3324,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4804 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R Z5608 u32 32),Z1853,Z1853⟩,⟨(R u124 Z2659 124),(R (R Z6546 u40 40) u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3633,(R (R Z7678 u88 88) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3883,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1077 93),(R (R Z5148 u32 32) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2090,(R Z5778 u32 32),Z2090,Z2090⟩,⟨Z2952,(R Z6845 u92 92),Z2952,Z2952⟩⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨(R (R Z1354 u92 92) u94 94),Z5278,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2310 45),Z6084,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u30 Z3176 30),(R (R Z7234 u88 88) u118 118),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4588 u32 32),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u87 Z1616 87),(R Z5441 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2509 113),(R Z6312 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,(R (R Z7396 u16 16) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z927,Z4843,Z927,Z927⟩,⟨(R Z1887 u108 108),Z5637,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2687 49),Z6646,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3682,(R (R Z7759 u92 92) u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4900,Z989,Z989⟩,⟨(R Z1966 u40 40),Z5678,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2795,(R Z6715 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z244,Z4032,Z244,Z244⟩,⟨(R u87 Z1194 87),(R Z5186 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2170,Z5855,Z2170,Z2170⟩,⟨Z2990,(R (R Z6922 u16 16) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z402 u88 88),Z4421,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1409 u92 92),Z5308,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2332 45),(R Z6156 u118 118),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,(R (R Z7310 u16 16) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z747 u16 16),Z4720,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R Z5477 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6390,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3517,(R (R Z7502 u88 88) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R Z5080 u78 78),Z1005,Z1005⟩,⟨Z1996,Z5697,Z1996,Z1996⟩,⟨(R u87 Z2832 87),(R Z6774 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z289,(R Z4166 u78 78),Z289,Z289⟩,⟨(R Z1279 u29 29),(R Z5215 u22 22),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2214 43),(R Z5982 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R (R Z7056 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z480 u12 12),Z4488,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5350,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6222,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3306,(R (R Z7340 u16 16) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z811,(R Z4774 u32 32),Z811,Z811⟩,⟨(R u43 Z1792 43),(R Z5501 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2612 113),(R Z6466 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3581,(R (R Z7647 u88 88) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5100 u22 22) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2078,(R Z5763 u32 32),Z2078,Z2078⟩,⟨(R Z2887 u118 118),(R (R Z6819 u88 88) u92 92),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4214 u32 32),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1314 30),Z5252,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2240 107),Z6036,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3134 109),(R Z7173 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4564 u32 32),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1602 93),Z5406,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2484 u108 108),(R Z6274 u16 16),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3372,(R (R Z7379 u16 16) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z897,(R Z4808 u22 22),Z897,Z897⟩,⟨(R Z1863 u40 40),(R Z5612 u32 32),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u124 Z2665 124),(R (R Z6554 u92 92) u118 118),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3652,(R (R Z7686 u64 64) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z186,(R Z3934 u32 32),Z186,Z186⟩,⟨Z1127,(R (R Z5152 u32 32) u78 78),Z1127,Z1127⟩,⟨Z2094,(R Z5784 u32 32),Z2094,Z2094⟩,⟨Z2966,(R Z6863 u40 40),Z2966,Z2966⟩⟩,⟨⟨Z365,(R Z4274 u32 32),Z365,Z365⟩,⟨Z1360,Z5285,Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z6100 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3206 u94 94) u118 118),(R (R Z7256 u64 64) u92 92),(R (R Z3206 u94 94) u118 118),(R (R Z3206 u94 94) u118 118)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4628,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z5446 u22 22),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2513 113),(R Z6328 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,(R Z7410 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z933,Z4848,Z933,Z933⟩,⟨(R u45 Z1892 45),Z5642,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z6662 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3707,(R (R Z7819 u40 40) u118 118),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32466 ok32466)
