import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s20001 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175226662940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 8707664920497642422284) (lf 59926672416805) (lf 59926672416805)) (lf 1007709) (lf 3424597)) (node (node (lf 9597722763) (lf 954849988058808350) (lf 9597722763) (lf 9597722763)) (node (lf 581699) (lf 17181212708) (lf 581699) (lf 581699)) (lf 7852564549) (lf 1008913529116033048)) (node (node (lf 3422724115) (lf 927851479636181056) (lf 3422724115) (lf 3422724115)) (node (lf 44535388872717) (lf 936849888569327652) (lf 44535388872717) (lf 44535388872717)) (lf 7315529777) (lf 139646432993344)) (node (node (lf 10551960982613777399830) (lf 8707493781512778776584) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 123709085556937) (lf 9003074065242245660740) (lf 123709085556937) (lf 123709085556937)) (lf 3211535) (lf 7822338300747308433424))) (node (node (node (lf 2483101701) (lf 123151745187868) (lf 2483101701) (lf 2483101701)) (node (lf 1071953479747289230) (lf 96766553096206) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 6510321693) (lf 3195235)) (node (node (lf 112709673787531) (lf 9371900839435329765406) (lf 112709673787531) (lf 112709673787531)) (node (lf 117111747289221) (lf 97868346441776) (lf 117111747289221) (lf 117111747289221)) (lf 16577798375) (lf 116561319460892)) (node (node (lf 117108257235077) (lf 9371864833728054919240) (lf 117108257235077) (lf 117108257235077)) (node (lf 130306960629901) (lf 7231916403891613597738) (lf 130306960629901) (lf 130306960629901)) (lf 7852433461) (lf 7379382255796850196496)) (node (node (lf 1466531) (lf 1044936277747367944) (lf 1466531) (lf 1466531)) (lf 64327135043605) (lf 3359007) (lf 6198817661073102192664))) (node (node (node (lf 7231862348606289805445) (lf 1144026463994478620) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 1153011674492731412) (lf 29140480991253) (lf 29140480991253)) (lf 2089183) (lf 3219847)) (node (node (lf 9731956871) (lf 4295393324) (lf 9731956871) (lf 9731956871)) (node (lf 1646665) (lf 13154844740) (lf 1646665) (lf 1646665)) (lf 7315742763) (lf 927848736225869854)) (node (node (lf 10671546503) (lf 14966620196) (lf 10671546503) (lf 10671546503)) (node (lf 114912858300559) (lf 8707664940288851722288) (lf 114912858300559) (lf 114912858300559)) (lf 2105589) (lf 6198817656675055681552)) (node (node (lf 26940786663433) (lf 12349177868) (lf 26940786663433) (lf 26940786663433)) (lf 12617996333166321254422) (lf 3506487) (lf 927825091356885016))) (node (node (node (lf 92918464454791) (lf 900806791724892190) (lf 92918464454791) (lf 92918464454791)) (node (lf 104465551409306) (lf 8707745989688981749780) (lf 104465551409306) (lf 104465551409306)) (lf 1990885) (lf 1008913528579162128)) (node (node (lf 10035389090457605750796) (lf 1008922871206674476) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8560262142083443769540) (lf 134156257230956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960527) (lf 109955995164736)) (node (node (lf 972878684850651272) (lf 2097375) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 53331750412305) (lf 1153052358302613552) (lf 53331750412305) (lf 53331750412305)) (lf 9445881518900173848766) (lf 954842291477250064)) (node (node (lf 101716705222793) (lf 6272640659568023879692) (lf 101716705222793) (lf 101716705222793)) (lf 729173) (lf 3424585) (lf 8265042148516679974936)))) (node (node (node (node (lf 1335429) (lf 1008898681950502940) (lf 1335429) (lf 1335429)) (node (lf 11879669903) (lf 140749837533196) (lf 11879669903) (lf 11879669903)) (lf 679963) (lf 3424599)) (node (node (lf 13624270987) (lf 7600959365160463040542) (lf 13624270987) (lf 13624270987)) (node (lf 1613893) (lf 12349390886) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 10939105308)) (node (node (lf 12013723795) (lf 927853678659469376) (lf 12013723795) (lf 12013723795)) (node (lf 100344827885064449117683724) (lf 140749837729828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657385142991847472) (lf 1008918479804039244)) (node (node (lf 999886538786652302) (lf 90169080578056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1008921229322191048) (lf 1153052360450097232) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293461) (lf 8265096187314162008080))) (node (node (node (lf 2483200005) (lf 113254932676636) (lf 2483200005) (lf 2483200005)) (node (lf 4362477613) (lf 17181032462) (lf 4362477613) (lf 4362477613)) (lf 15101305045) (lf 3457393)) (node (node (lf 918813498284261508) (lf 954855485616783400) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1630279) (lf 114361021104176) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 123158389325852)) (node (node (lf 116558232961156) (lf 9371900864724097204300) (lf 116558232961156) (lf 116558232961156)) (node (lf 8707854109071898132620) (lf 828760199379959850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134706416615636) (lf 8264825971336519286800)) (node (node (lf 88255274414891845003001860) (lf 81373255860236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 119311307415701) (lf 3490079) (lf 7379409281792660979736))) (node (node (node (lf 4764852231) (lf 1008922871206674460) (lf 4764852231) (lf 4764852231)) (node (lf 4228276263) (lf 828759098391920660) (lf 4228276263) (lf 4228276263)) (lf 12986944728738600517712) (lf 3408255)) (node (node (lf 13892722831) (lf 112155286831148) (lf 13892722831) (lf 13892722831)) (node (lf 44535120437257) (lf 16376070260) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819) (lf 1008913529518686238)) (node (node (lf 1261056275853262868) (lf 14161428530) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8191291231262545068174) (lf 1062950678941237296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007261) (lf 7379409277394614468624)) (node (node (lf 57727112224777) (lf 127552744914956) (lf 57727112224777) (lf 57727112224777)) (lf 2023641) (lf 3440961) (lf 83567179104280))) (node (node (node (lf 110510650499205) (lf 1008893184392396830) (lf 110510650499205) (lf 110510650499205)) (node (lf 69823350956063) (lf 91270471270436) (lf 69823350956063) (lf 69823350956063)) (lf 1892547) (lf 878288798956634136)) (node (node (lf 97316511015053) (lf 116553870213172) (lf 97316511015053) (lf 97316511015053)) (node (lf 8560262142083443769480) (lf 1153012775078117412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114718443) (lf 113260637044800)) (node (node (lf 10671579275) (lf 140751649767472) (lf 10671579275) (lf 10671579275)) (node (lf 53331750395921) (lf 1098979476094484530) (lf 53331750395921) (lf 53331750395921)) (lf 3162371) (lf 927820693310439440)) (node (node (lf 6789194545579406164104) (lf 6567806579146423091212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6510288921) (lf 3391821) (lf 8265096191712208519192)))) (node (node (node (node (lf 1597575) (lf 113254932512796) (lf 1597575) (lf 1597575)) (node (lf 16040468647) (lf 8707908114877520871436) (lf 16040468647) (lf 16040468647)) (lf 104576584825608356753915930) (lf 3318163)) (node (node (lf 15944059559947) (lf 7600977379558972555294) (lf 15944059559947) (lf 15944059559947)) (node (lf 97926681079912863791333380) (lf 12349423658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 4496818204)) (node (node (lf 46732801122323) (lf 954876376337989696) (lf 46732801122323) (lf 46732801122323)) (node (lf 114912724082885) (lf 6494019617145101828134) (lf 114912724082885) (lf 114912724082885)) (lf 16443662515) (lf 1008922875703066708)) (node (node (lf 8191210140077751713934) (lf 114358336749576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 696403) (lf 3473689) (lf 83566373601304))) (node (node (node (lf 11074084997) (lf 918844280247222300) (lf 11074084997) (lf 11074084997)) (node (lf 3288670225) (lf 97866467393556) (lf 3288670225) (lf 3288670225)) (lf 1810645) (lf 3375481)) (node (node (lf 1171471) (lf 918826688061014056) (lf 1171471) (lf 1171471)) (node (lf 6912860231) (lf 134152230699056) (lf 6912860231) (lf 6912860231)) (lf 860201) (lf 89620801290270)) (node (node (lf 2080579607) (lf 140751649472524) (lf 2080579607) (lf 2080579607)) (node (lf 44535523106831) (lf 1098979475557613610) (lf 44535523106831) (lf 44535523106831)) (lf 206715971502168) (lf 79168327090192)) (node (node (lf 125355399856260) (lf 828743704692031500) (lf 125355399856260) (lf 125355399856260)) (lf 8117540287063797563540) (lf 3162407) (lf 8264852997332330070040))) (node (node (node (lf 7305658333200028598407) (lf 756691602306826270) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515672) (lf 828760197903564820) (lf 1515672) (lf 1515672)) (lf 9445746397716005191888) (lf 3539327)) (node (node (lf 13892837519) (lf 139646432968748) (lf 13892837519) (lf 13892837519)) (node (lf 99135754527523827993837576) (lf 114362363281476) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7315742797) (lf 4496818220)) (node (node (lf 101715094462613) (lf 1827000) (lf 101715094462613) (lf 101715094462613)) (node (lf 1712209) (lf 1153025970023153712) (lf 1712209) (lf 1712209)) (lf 1720444884832075870) (lf 8264852992934283558928)) (node (node (lf 101716705222823) (lf 17181016076) (lf 101716705222823) (lf 101716705222823)) (lf 1728663) (lf 3547567) (lf 918817891968090136))) (node (node (node (lf 110512261243017) (lf 918821190502875166) (lf 110512261243017) (lf 110512261243017)) (node (lf 17114325151) (lf 12349374500) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 107212584615960)) (node (node (lf 114910844559497) (lf 954873077803057204) (lf 114910844559497) (lf 114910844559497)) (node (lf 5167996939) (lf 1153014974101405732) (lf 5167996939) (lf 5167996939)) (lf 1144045712696983758) (lf 116553870237760)) (node (node (lf 1279038238836817932) (lf 140753058463827) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5436416017) (lf 1153055656971763762) (lf 5436416017) (lf 5436416017)) (lf 3326211) (lf 918813493921579024)) (node (node (lf 1925291) (lf 8707628891700623392780) (lf 1925291) (lf 1925291)) (lf 15101272277) (lf 3359055) (lf 86864371630108)))) (node (node (node (node (lf 1597587) (lf 4295393308) (lf 1597587) (lf 1597587)) (node (lf 12819193999) (lf 1153051256375050252) (lf 12819193999) (lf 12819193999)) (lf 1663131) (lf 3473761)) (node (node (lf 24740957921293) (lf 7822347315643144585246) (lf 24740957921293) (lf 24740957921293)) (node (lf 112713432342661) (lf 129753781469226) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 109964249595932)) (node (node (lf 46732801155093) (lf 1144030862041055296) (lf 46732801155093) (lf 46732801155093)) (node (lf 114912724033677) (lf 1062950678270148646) (lf 114912724033677) (lf 114912724033677)) (lf 7852679253) (lf 5829855753602429288464)) (node (node (lf 417827) (lf 828755799051681800) (lf 417827) (lf 417827)) (lf 1728707) (lf 3391773) (lf 927825091356753944))) (node (node (node (lf 13221601413) (lf 1144024264971190300) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 134150351650836) (lf 1466419) (lf 1466419)) (lf 1040479) (lf 3473785)) (node (node (lf 9961593089371192508422) (lf 954855485616947240) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15503794375) (lf 129754318340146) (lf 15503794375) (lf 15503794375)) (lf 128108541542600) (lf 900809546275553310)) (node (node (lf 10268893331) (lf 116010825973780) (lf 10268893331) (lf 10268893331)) (node (lf 100949364644900102929465358) (lf 9003074050948594499626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 206715971502168) (lf 927820693310242832)) (node (node (lf 1035920284480454790) (lf 91268860657676) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 729159) (lf 3162411) (lf 83566373732376))) (node (node (node (lf 40134926082057) (lf 8264898036627138740254) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564843) (lf 1044936278552674324) (lf 1564843) (lf 1564843)) (lf 1153045214564909264) (lf 878288798419763216)) (node (node (lf 44531361898509) (lf 927853678659469356) (lf 44531361898509) (lf 44531361898509)) (node (lf 128106595147973) (lf 129757942218856) (lf 128106595147973) (lf 128106595147973)) (lf 15906676941) (lf 113262784528436)) (node (node (lf 972861642219094152) (lf 16376291444) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535523155985) (lf 1153035865627951152) (lf 44535523155985) (lf 44535523155985)) (lf 141304358887615) (lf 79169132527632)) (node (node (lf 128104984289445) (lf 828752500785184780) (lf 128104984289445) (lf 128104984289445)) (lf 2023575) (lf 3342661) (lf 1143997876692058136))) (node (node (node (lf 7379454317793767399558) (lf 1144001175226843166) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 175926223028272) (lf 127554355527716) (lf 175926223028272) (lf 175926223028272)) (lf 7047258181) (lf 927848735823216664)) (node (node (lf 936845489248256140) (lf 1008922871206674484) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 13893197963) (lf 9002803831672416895012) (lf 13893197963) (lf 13893197963)) (lf 7449944113) (lf 123151745310784)) (node (node (lf 10478164980977407000588) (lf 140753864745076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912858316945) (lf 1098992670636671056) (lf 114912858316945) (lf 114912858316945)) (lf 3178761) (lf 1143993478645547024)) (node (node (lf 24741897609229) (lf 7674638245168773726220) (lf 24741897609229) (lf 24741897609229)) (lf 15101272217) (lf 3490127) (lf 918821190502694940))))) (node (node (node (node (node (lf 1106053) (lf 92361929850908) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 1153019370537369612) (lf 59926672416781) (lf 59926672416781)) (lf 761883) (lf 3473749)) (node (node (lf 10403029131) (lf 1008893184392560670) (lf 10403029131) (lf 10403029131)) (node (lf 1614019) (lf 93469628776486) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 1144021517937393688)) (node (node (lf 10134659219) (lf 954873077803057216) (lf 10134659219) (lf 10134659219)) (node (lf 59928551661581) (lf 1044936279626416164) (lf 59928551661581) (lf 59928551661581)) (lf 7047094321) (lf 139651063988288)) (node (node (lf 10551960982613777399822) (lf 1152998479547695112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912724066449) (lf 1153051260133146692) (lf 114912724066449) (lf 114912724066449)) (lf 3375377) (lf 8265060158517142978576))) (node (node (node (lf 4630585349) (lf 139646432870428) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 12349194254) (lf 1450033) (lf 1450033)) (lf 6241820749) (lf 3309923)) (node (node (lf 112709673787525) (lf 9371954882630858309662) (lf 112709673787525) (lf 112709673787525)) (node (lf 8412670172896167502018) (lf 12349472816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257863) (lf 123151745048604)) (node (node (lf 83572884127876) (lf 8265096218100487585864) (lf 83572884127876) (lf 83572884127876)) (node (lf 8707854109071898132676) (lf 8707655929791062081578) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724904574675183108148) (lf 7526956208386795044880)) (node (node (lf 1351717) (lf 1062950676256882696) (lf 1351717) (lf 1351717)) (lf 102762974726248130400632900) (lf 3408159) (lf 711652306961285144))) (node (node (node (lf 1006706695) (lf 954876376337989660) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 8707628896098669903892) (lf 64324987412517) (lf 64324987412517)) (lf 1826975) (lf 3416479)) (node (node (lf 113809185431687) (lf 116553870114860) (lf 113809185431687) (lf 113809185431687)) (node (lf 44535120453701) (lf 13960151120) (lf 44535120453701) (lf 44535120453701)) (lf 16040960235) (lf 954852741804097566)) (node (node (lf 1253401) (lf 14161362986) (lf 1253401) (lf 1253401)) (node (lf 131405666967695) (lf 9002812845468741419056) (lf 131405666967695) (lf 131405666967695)) (lf 2105581) (lf 711647908914774032)) (node (node (lf 57727112241161) (lf 104463000387596) (lf 57727112241161) (lf 57727112241161)) (lf 1777875) (lf 3350935) (lf 954846689523761176))) (node (node (node (lf 92919001325703) (lf 918821190502809630) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564735) (lf 1153049057888632852) (lf 1564735) (lf 1564735)) (lf 1876163) (lf 1144021517400522768)) (node (node (lf 10035389090457605750792) (lf 109955995140148) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7969930299079227113608) (lf 17181802604) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449927759) (lf 109964249595968)) (node (node (lf 1269787) (lf 140751649669156) (lf 1269787) (lf 1269787)) (node (lf 5436465169) (lf 1153055656837546032) (lf 5436465169) (lf 5436465169)) (lf 1148553160883421374) (lf 1143993478645383184)) (node (node (lf 128105521225897) (lf 8707610877302113878028) (lf 128105521225897) (lf 128105521225897)) (lf 5973385241) (lf 3457353) (lf 9371846792941266337816)))) (node (node (node (node (lf 1597573) (lf 4295327772) (lf 1597573) (lf 1597573)) (node (lf 16040468651) (lf 8707745985290935238668) (lf 16040468651) (lf 16040468651)) (lf 1007691) (lf 3490135)) (node (node (lf 13624500363) (lf 7822320294045380313118) (lf 13624500363) (lf 13624500363)) (node (lf 46734412161093) (lf 129753513033766) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 13086588956)) (node (node (lf 1220629) (lf 954875276826345536) (lf 1220629) (lf 1220629)) (node (lf 100344827939109294114947084) (lf 1153049058962374692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657384043480219696) (lf 1144026468625399884)) (node (node (lf 999903581552459926) (lf 93467615510536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1008921229322190992) (lf 1153051262549065832) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375385) (lf 9371900831738748370960))) (node (node (node (lf 4630683653) (lf 116553870213148) (lf 4630683653) (lf 4630683653)) (node (lf 3288702993) (lf 90169885884436) (lf 3288702993) (lf 3288702993)) (lf 15101305037) (lf 3482023)) (node (node (lf 112159850864778) (lf 1008898681950535720) (lf 112159850864778) (lf 112159850864778)) (node (lf 5302198343) (lf 127555160834096) (lf 5302198343) (lf 5302198343)) (lf 860263) (lf 139648916504604)) (node (node (lf 116558434312324) (lf 9371954907919625748556) (lf 116558434312324) (lf 116558434312324)) (node (lf 8707854107422429315212) (lf 8707664936990316838954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114783987) (lf 9371630615761105649680)) (node (node (lf 92370051022980) (lf 6051198665889813790732) (lf 92370051022980) (lf 92370051022980)) (lf 121510330671253) (lf 3522847) (lf 7526983234382605828120))) (node (node (node (lf 4765048839) (lf 1144030862041055260) (lf 4765048839) (lf 4765048839)) (node (lf 170428463464470) (lf 8707655917696434176020) (lf 170428463464470) (lf 170428463464470)) (lf 1585320401457348696) (lf 3441023)) (node (node (lf 10671480971) (lf 113254932676652) (lf 10671480971) (lf 10671480971)) (node (lf 57729259970569) (lf 2097336) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 1144021518340046878)) (node (node (lf 10330573011789929414664) (lf 14966734898) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8781650092566125297806) (lf 1098979475960266800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1941725) (lf 7526983229984559317008)) (node (node (lf 57727649128457) (lf 129751768203276) (lf 57727649128457) (lf 57727649128457)) (lf 1777815) (lf 3473729) (lf 918817891967991832))) (node (node (node (lf 92919001391241) (lf 1144001175226777630) (lf 92919001391241) (lf 92919001391241)) (node (lf 8523341855) (lf 93469494558756) (lf 8523341855) (lf 8523341855)) (lf 1892515) (lf 83565836787736)) (node (node (lf 97316510998665) (lf 123151745286196) (lf 97316510998665) (lf 97316510998665)) (node (lf 8560262142083443753096) (lf 6494019616045590200356) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773452495) (lf 113262784528448)) (node (node (lf 1302683) (lf 140752455073840) (lf 1302683) (lf 1302683)) (node (lf 5436448785) (lf 140749837844530) (lf 5436448785) (lf 5436448785)) (lf 3195139) (lf 954842291477315600)) (node (node (lf 8560118009301034123400) (lf 828755799320117260) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 729161) (lf 3440973) (lf 9371900836136794882072)))) (node (node (node (node (lf 1204363) (lf 116553870049308) (lf 1204363) (lf 1204363)) (node (lf 16040583345) (lf 1153049057351761932) (lf 16040583345) (lf 16040583345)) (lf 1810635) (lf 3375457)) (node (node (lf 42332338626571) (lf 7822338308443889827870) (lf 42332338626571) (lf 42332338626571)) (node (lf 97926681115941660810297348) (lf 107763548586026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 13086752796)) (node (node (lf 15944596496389) (lf 1008919572671742016) (lf 15944596496389) (lf 15944596496389)) (node (lf 114912724082829) (lf 8707628905994274553894) (lf 114912724082829) (lf 114912724082829)) (lf 16577880243) (lf 1008922877850550356)) (node (node (lf 303139) (lf 127552476479496) (lf 303139) (lf 303139)) (lf 942163) (lf 3490073) (lf 83567178907672))) (node (node (node (lf 13221568645) (lf 927851479636181020) (lf 13221568645) (lf 13221568645)) (node (lf 4362477585) (lf 12349243412) (lf 4362477585) (lf 4362477585)) (lf 1810637) (lf 3408249)) (node (node (lf 43432789811215) (lf 954855485616848936) (lf 43432789811215) (lf 43432789811215)) (node (lf 5302181895) (lf 17181311024) (lf 5302181895) (lf 5302181895)) (lf 7047028777) (lf 107212987334686)) (node (node (lf 1677910023) (lf 140752454778892) (lf 1677910023) (lf 1677910023)) (node (lf 61028197523471) (lf 140749837778986) (lf 61028197523471) (lf 61028197523471)) (lf 25233883240) (lf 79169132396560)) (node (node (lf 1368103) (lf 8707529812508821061644) (lf 1368103) (lf 1368103)) (lf 9003002018649834406036) (lf 3211559) (lf 9371657641756916432920))) (node (node (node (lf 1122313) (lf 756691603112132638) (lf 1122313) (lf 1122313)) (node (lf 12416516248) (lf 1153019371074240532) (lf 12416516248) (lf 12416516248)) (lf 1013431976714764496) (lf 89619861569552)) (node (node (lf 7600770206283894702214) (lf 918844280247222316) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99135754527527676485877768) (lf 127556503011396) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315693645) (lf 116561319460908)) (node (node (lf 101715094446217) (lf 15571083368) (lf 101715094446217) (lf 101715094446217)) (node (lf 44535523156041) (lf 8707746005082144538672) (lf 44535523156041) (lf 44535523156041)) (lf 1720444884831944766) (lf 9371657637358869921808)) (node (node (lf 128105521160359) (lf 6272631652368769122316) (lf 128105521160359) (lf 128105521160359)) (lf 1826967) (lf 3178821) (lf 927825091357048856))) (node (node (node (lf 6198790635083801870468) (lf 927828389891833886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 17114325151) (lf 104464611000356) (lf 17114325151) (lf 17114325151)) (lf 1597603) (lf 89620398735384)) (node (node (lf 792713258540826760) (lf 1008916274136809524) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 13893214411) (lf 6567833613938326896676) (lf 13893214411) (lf 13893214411)) (lf 7449976937) (lf 116561319460928)) (node (node (lf 10478164980977407000588) (lf 140753058463839) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6510223377) (lf 140750240546878) (lf 6510223377) (lf 6510223377)) (lf 3482023) (lf 927820693310537744)) (node (node (lf 26941055131685) (lf 9002776796880513089548) (lf 26941055131685) (lf 26941055131685)) (lf 14564368585) (lf 3408207) (lf 86864908501020)))) (node (node (node (node (lf 7158066364012550996100) (lf 109955995041820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040419471) (lf 1153055654421626892) (lf 16040419471) (lf 16040419471)) (lf 999920077649821850) (lf 3490145)) (node (node (lf 42333143965709) (lf 8265069173412979130398) (lf 42333143965709) (lf 42333143965709)) (node (lf 125908377215173) (lf 130853293113386) (lf 125908377215173) (lf 125908377215173)) (lf 7449927719) (lf 112163272884252)) (node (node (lf 46732801187861) (lf 1144037459110920256) (lf 46732801187861) (lf 46732801187861)) (node (lf 121510062301325) (lf 140749837746214) (lf 121510062301325) (lf 121510062301325)) (lf 7852679221) (lf 684626311150501904)) (node (node (lf 1351843) (lf 8707628889501600137224) (lf 1351843) (lf 1351843)) (lf 1990867) (lf 3440925) (lf 954846689523630104))) (node (node (node (lf 11074183301) (lf 927853678659469340) (lf 11074183301) (lf 11074183301)) (node (lf 11289920812058490978322) (lf 17181081620) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 778271) (lf 3506553)) (node (node (lf 87420906365067) (lf 1008898681950699560) (lf 87420906365067) (lf 87420906365067)) (node (lf 13490512007) (lf 134152364916786) (lf 13490512007) (lf 13490512007)) (lf 128108541542568) (lf 900827138461597726)) (node (node (lf 10671562903) (lf 140751649538068) (lf 10671562903) (lf 10671562903)) (node (lf 100949364644900102929432590) (lf 1153051258388316202) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523833459) (lf 954842291477118992)) (node (node (lf 1384489) (lf 93467883945996) (lf 1384489) (lf 1384489)) (lf 729111) (lf 3195187) (lf 83567179038744))) (node (node (node (lf 79790579942186610048679940) (lf 9371702681051725103134) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1466539) (lf 1062950677062189076) (lf 1466539) (lf 1466539)) (lf 106994141370981130044981282) (lf 89619861864464)) (node (node (lf 44531361898505) (lf 954875276826345516) (lf 44531361898505) (lf 44531361898505)) (node (lf 128107132035269) (lf 130857453863016) (lf 128107132035269) (lf 128107132035269)) (lf 130307833233612) (lf 139646432870435)) (node (node (lf 972878684850667668) (lf 16376389748) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 5436465225) (lf 1153049059767681072) (lf 5436465225) (lf 5436465225)) (lf 1153061708850118878) (lf 900799095143497744)) (node (node (lf 101716168319113) (lf 8707601870102859120652) (lf 101716168319113) (lf 101716168319113)) (lf 9076798002143725928598) (lf 3293511) (lf 7527172385566955733016))) (node (node (node (lf 7379454317793767399556) (lf 900806791725056030) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 175926223028272) (lf 129753378816036) (lf 175926223028272) (lf 175926223028272)) (lf 7047258149) (lf 954852741401444376)) (node (node (lf 936845489248256136) (lf 1144030862041055284) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8634004080183119200394) (lf 1153018272636338212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449747505) (lf 123158389325888)) (node (node (lf 1279072873654419468) (lf 76974940848136) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 123709085573321) (lf 140753059119208) (lf 123709085573321) (lf 123709085573321)) (lf 3211529) (lf 7527172381168909221904)) (node (node (lf 59926403964965) (lf 8707655913298387664908) (lf 59926403964965) (lf 59926403964965)) (lf 14564270233) (lf 3539279) (lf 927828389891653660))))) (node (node (node (node (node (lf 1138821) (lf 92363272028188) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1062950676525318156) (lf 59926403915789) (lf 59926403915789)) (lf 680011) (lf 3359063)) (node (node (lf 11476770955) (lf 1144001175226941470) (lf 11476770955) (lf 11476770955)) (node (lf 1630403) (lf 96768163708966) (lf 1630403) (lf 1630403)) (lf 15906709733) (lf 89620801110044)) (node (node (lf 10403094675) (lf 1008916274136809536) (lf 10403094675) (lf 10403094675)) (node (lf 100344827939109294114947140) (lf 1062950678135930916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657385143260479568) (lf 918844288233209928)) (node (node (lf 10551960982613777367054) (lf 78074452492296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 123709085556881) (lf 1153049061915164752) (lf 123709085556881) (lf 123709085556881)) (lf 3457297) (lf 9371864802941729341456))) (node (node (node (lf 1409392645) (lf 109955995140124) (lf 1409392645) (lf 1409392645)) (node (lf 3288703017) (lf 104463134605326) (lf 3288703017) (lf 3288703017)) (lf 6241820701) (lf 3375473)) (node (node (lf 79174300680324) (lf 92363272060968) (lf 79174300680324) (lf 79174300680324)) (node (lf 8412634141899923931268) (lf 104465416306736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 123156241842204)) (node (node (lf 954846693886673028) (lf 7822347340931912024140) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8117504253868195217548) (lf 9002803834970951778346) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662549) (lf 7600743184681767469072)) (node (node (lf 29140078370853) (lf 9003074032256896827400) (lf 29140078370853) (lf 29140078370853)) (lf 102762089264516544363790356) (lf 3440927) (lf 711652307498156056))) (node (node (node (lf 2617319431) (lf 1008919572671741980) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 1153014973027663892) (lf 64324987412501) (lf 64324987412501)) (lf 1843297) (lf 3359103)) (node (node (lf 10671497359) (lf 123151745187884) (lf 10671497359) (lf 10671497359)) (node (lf 57729259987013) (lf 15570763880) (lf 57729259987013) (lf 57729259987013)) (lf 15906726091) (lf 954870333990141982)) (node (node (lf 1261021641035644936) (lf 14966669354) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 131405532717199) (lf 1153019372953288752) (lf 131405532717199) (lf 131405532717199)) (lf 2105565) (lf 711647909451644944)) (node (node (lf 26940786647049) (lf 107761535320076) (lf 26940786647049) (lf 26940786647049)) (lf 1827033) (lf 3375425) (lf 1008889885857513496))) (node (node (node (lf 110511187370119) (lf 927828389891768350) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362592287) (lf 1153051256911921172) (lf 4362592287) (lf 4362592287)) (lf 1876131) (lf 89620398440472)) (node (node (lf 10035389090457605734408) (lf 112155286831156) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8560226109437932765320) (lf 17181818990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8523735119) (lf 112161125400640)) (node (node (lf 2080612379) (lf 140752454975524) (lf 2080612379) (lf 2080612379)) (node (lf 5436448841) (lf 936849889508851762) (lf 5436448841) (lf 5436448841)) (lf 17249067233) (lf 79169132593168)) (node (node (lf 128104984289417) (lf 1153012773467504652) (lf 128104984289417) (lf 128104984289417)) (lf 6510288969) (lf 3539273) (lf 8265060162915189489688)))) (node (node (node (node (lf 1138823) (lf 109955994976284) (lf 1138823) (lf 1138823)) (node (lf 12819243175) (lf 1153029266142167052) (lf 12819243175) (lf 12819243175)) (lf 614427) (lf 3539287)) (node (node (lf 7453250302387237781643) (lf 8265042151815214858270) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55530505183301) (lf 96768432144426) (lf 55530505183301) (lf 55530505183301)) (lf 15906676933) (lf 4295254044)) (node (node (lf 15944596496403) (lf 1008918473160097856) (lf 15944596496403) (lf 15944596496403)) (node (lf 100344827939107644646129676) (lf 1153051257985663012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1990771) (lf 954876383787122766)) (node (node (lf 999903581552459918) (lf 96766150443016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1008921229322158224) (lf 1153052362329145452) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3408153) (lf 711652306021744664))) (node (node (node (lf 9463472261) (lf 123151745286172) (lf 9463472261) (lf 9463472261)) (node (lf 35737416572945) (lf 93468420816916) (lf 35737416572945) (lf 35737416572945)) (lf 1843421) (lf 3506545)) (node (node (lf 112159649513604) (lf 1144006672784916520) (lf 112159649513604) (lf 112159649513604)) (node (lf 6912811079) (lf 129754184122416) (lf 6912811079) (lf 6912811079)) (lf 860261) (lf 139651063988252)) (node (node (lf 1237015) (lf 8265096221399022469198) (lf 1237015) (lf 1237015)) (node (lf 8707854109071898083468) (lf 1153019372550635562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783975) (lf 711647907975233552)) (node (node (lf 125355601207458) (lf 6272559594774731063308) (lf 125355601207458) (lf 125355601207458)) (lf 134704470204565) (lf 3178789) (lf 7600770210677578252312))) (node (node (node (lf 11208417415) (lf 1144037459110920220) (lf 11208417415) (lf 11208417415)) (node (lf 170428463366166) (lf 9002803822876323872788) (lf 170428463366166) (lf 170428463366166)) (lf 1585320401457348688) (lf 3473791)) (node (node (lf 10671480967) (lf 116553870213164) (lf 10671480967) (lf 10671480967)) (node (lf 99135754527527676485877828) (lf 114361960628286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187) (lf 918841537642201128)) (node (node (lf 1261056275853262856) (lf 1728696) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8781650092566125265038) (lf 140749837828144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140753864851676) (lf 7600770206279531741200)) (node (node (lf 97318121824421) (lf 130851279847436) (lf 97318121824421) (lf 97318121824421)) (lf 1728711) (lf 3506497) (lf 1143997876691959832))) (node (node (node (lf 110511187435657) (lf 86865713987614) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564831) (lf 96768029491236) (lf 1564831) (lf 1564831)) (lf 1990891) (lf 89620398571544)) (node (node (lf 114908697043081) (lf 139646432968756) (lf 114908697043081) (lf 114908697043081)) (node (lf 1663051) (lf 828755800930730020) (lf 1663051) (lf 1663051)) (lf 17114718439) (lf 116553870213155)) (node (node (lf 1269907) (lf 140752455090226) (lf 1269907) (lf 1269907)) (node (lf 6510223433) (lf 8707746006181656166450) (lf 6510223433) (lf 6510223433)) (lf 3293443) (lf 1143993478645448720)) (node (node (lf 1342130965958639626) (lf 7231889365801174908940) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 5973286937) (lf 3457357) (lf 9371954879332323426328)))) (node (node (node (node (lf 1597579) (lf 123151745122332) (lf 1597579) (lf 1597579)) (node (lf 16040468623) (lf 8781713105571002810380) (lf 16040468623) (lf 16040468623)) (lf 1810587) (lf 3408225)) (node (node (lf 42333143932939) (lf 8265060166213724373022) (lf 42333143932939) (lf 42333143932939)) (node (lf 117111747322053) (lf 114360618450986) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 109955994902556)) (node (node (lf 29139004497941) (lf 1144027563506122816) (lf 29139004497941) (lf 29139004497941)) (node (lf 112713566560397) (lf 1153018272770555942) (lf 112713566560397) (lf 112713566560397)) (lf 1108019665060905138) (lf 1144030866671910996)) (node (node (lf 319523) (lf 129751499767816) (lf 319523) (lf 319523)) (lf 679955) (lf 3522841) (lf 900803493189877784))) (node (node (node (lf 10000375941) (lf 954873077803057180) (lf 10000375941) (lf 10000375941)) (node (lf 11879653521) (lf 114359142055956) (lf 11879653521) (lf 11879653521)) (lf 794719) (lf 3424633)) (node (node (lf 43432789794827) (lf 1008898681950601256) (lf 43432789794827) (lf 43432789794827)) (node (lf 98531217785703672605851654) (lf 12349489202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608430249) (lf 89620801388574)) (node (node (lf 204823) (lf 14161182740) (lf 204823) (lf 204823)) (node (lf 100949364644900102929465414) (lf 8707746001783609655338) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 25233883224) (lf 900799095143366672)) (node (node (lf 10847144904496058220550) (lf 1153002877862707212) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 9002984002601856041108) (lf 3309863) (lf 756688303235072024))) (node (node (node (lf 22541666230281) (lf 7379454321087469649950) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416516248) (lf 882806691967041556) (lf 12416516248) (lf 12416516248)) (lf 1153045214564942040) (lf 107212047613968)) (node (node (lf 1187857) (lf 927851479636181036) (lf 1187857) (lf 1187857)) (node (lf 99135754527527676485861384) (lf 129755526299716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7315497005) (lf 123158389325868)) (node (node (lf 119309428007061) (lf 15839420524) (lf 119309428007061) (lf 119309428007061)) (node (lf 53331750412365) (lf 1153029268558086192) (lf 53331750412365) (lf 53331750412365)) (lf 1720444884026638398) (lf 756683905188560912)) (node (node (lf 101716705222821) (lf 6493992581253686394892) (lf 101716705222821) (lf 101716705222821)) (lf 2023623) (lf 3195205) (lf 954846689523925016))) (node (node (node (lf 7379382255801213173892) (lf 954849988058710046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 175926223028272) (lf 107763145932836) (lf 175926223028272) (lf 175926223028272)) (lf 8929278100447367282850) (lf 107212584779800)) (node (node (lf 936828446616682632) (lf 1144024264971190324) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 15772262603) (lf 828759099465662500) (lf 15772262603) (lf 15772262603)) (lf 7449976913) (lf 123151745286179)) (node (node (lf 1279072873654468628) (lf 140753327874156) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 114912858317001) (lf 1062957276547874884) (lf 114912858317001) (lf 114912858317001)) (lf 3514795) (lf 954842291477413904)) (node (node (lf 26941055131661) (lf 1153014972490792972) (lf 26941055131661) (lf 26941055131661)) (lf 14564368537) (lf 3440975) (lf 86865713807388)))) (node (node (node (node (lf 1089541) (lf 113254932578332) (lf 1089541) (lf 1089541)) (node (lf 16040583311) (lf 90169483231246) (lf 16040583311) (lf 16040583311)) (lf 6510321749) (lf 3514795)) (node (node (lf 42334217707533) (lf 9371873817837565493278) (lf 42334217707533) (lf 42334217707533)) (node (lf 117111478853765) (lf 134151828045866) (lf 117111478853765) (lf 117111478853765)) (lf 6912794663) (lf 113262784528412)) (node (node (lf 83418980840616371454885892) (lf 7822338331533634011208) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 121509793800333) (lf 1153051258119880742) (lf 121509793800333) (lf 121509793800333)) (lf 7852564565) (lf 684626311687372816)) (node (node (lf 1368227) (lf 1153018270757289992) (lf 1368227) (lf 1368227)) (lf 1728659) (lf 3473693) (lf 1008889885857382424))) (node (node (node (lf 13221666949) (lf 954875276826345500) (lf 13221666949) (lf 13221666949)) (node (lf 16308920467) (lf 6493992585651732906004) (lf 16308920467) (lf 16308920467)) (lf 1843423) (lf 3539321)) (node (node (lf 9731956875) (lf 8265096200508301541416) (lf 9731956875) (lf 9731956875)) (node (lf 13893165191) (lf 17181327410) (lf 13893165191) (lf 13893165191)) (lf 128108541313192) (lf 918823944785068062)) (node (node (lf 10268893319) (lf 140752454844436) (lf 10268893319) (lf 10268893319)) (node (lf 100949364644899552838074382) (lf 1153055656434892842) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523833451) (lf 1008885487810871312)) (node (node (lf 22542605918217) (lf 96766418878476) (lf 22542605918217) (lf 22542605918217)) (lf 680007) (lf 3359031) (lf 900803493190008856))) (node (node (node (lf 79791760605864921497911300) (lf 86864908615710) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466523) (lf 1098979474081218580) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 107212047908880)) (node (node (lf 26939175837705) (lf 1144026463994478636) (lf 26939175837705) (lf 26939175837705)) (node (lf 114912455598217) (lf 17181769832) (lf 114912455598217) (lf 114912455598217)) (lf 1957999) (lf 109955995140131)) (node (node (lf 7969822186296669536392) (lf 2097235) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 44535523123217) (lf 9003074054247129382960) (lf 44535523123217) (lf 44535523123217)) (lf 1153061708849987774) (lf 918813493921415184)) (node (node (lf 128105521160357) (lf 9002749775282748817420) (lf 128105521160357) (lf 128105521160357)) (lf 1777753) (lf 3342663) (lf 7600959361861928157208))) (node (node (node (lf 1006739467) (lf 918821190502973470) (lf 1006739467) (lf 1006739467)) (node (lf 21475369008) (lf 130852890460196) (lf 21475369008) (lf 21475369008)) (lf 7315693637) (lf 954870333587488792)) (node (node (lf 936845489248239752) (lf 1144037459110920244) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1679437) (lf 828760198977306660) (lf 1679437) (lf 1679437)) (lf 7315726417) (lf 139646432968739)) (node (node (lf 1302559) (lf 6272523563778688778248) (lf 1302559) (lf 1302559)) (node (lf 114912858284177) (lf 1099008063799459948) (lf 114912858284177) (lf 114912858284177)) (lf 3293449) (lf 8265042144118633463824)) (node (node (lf 59926403964941) (lf 1153018271025725452) (lf 59926403964941) (lf 59926403964941)) (lf 761939) (lf 3375445) (lf 954849988058529820))))) (node (node (node (node (node (lf 1204357) (lf 918826688060915740) (lf 1204357) (lf 1204357)) (node (lf 11879669927) (lf 1098979473544347660) (lf 11879669927) (lf 11879669927)) (lf 1007699) (lf 3408215)) (node (node (lf 13624254603) (lf 7527172388865490616350) (lf 13624254603) (lf 13624254603)) (node (lf 1663171) (lf 97867675353126) (lf 1663171) (lf 1663171)) (lf 16443580645) (lf 107212987154460)) (node (node (lf 12013707411) (lf 1144024264971190336) (lf 12013707411) (lf 12013707411)) (node (lf 100344237589254090412032012) (lf 1098979475154960420) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1657385143260282928) (lf 954875284275494988)) (node (node (lf 86441664369572064459407374) (lf 8707529810309797806088) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 123709085524113) (lf 1153051260938453072) (lf 123709085524113) (lf 123709085524113)) (lf 3490065) (lf 7822347307946563190800))) (node (node (node (lf 4630618117) (lf 112155286831132) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605713) (lf 130851414065166) (lf 35737416605713) (lf 35737416605713)) (lf 6241755165) (lf 3441009)) (node (node (lf 918813498284261508) (lf 900812289283031080) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8412670172895966150788) (lf 107763951239216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 123151745310748)) (node (node (lf 116558434312338) (lf 8265096220299510841420) (lf 116558434312338) (lf 116558434312338)) (node (lf 8707800064226900869260) (lf 1153018273038991402) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547861) (lf 7822104113566684741648)) (node (node (lf 88255274378863047984037892) (lf 1153051256106614792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 102762974726248130400632852) (lf 3473695) (lf 711652308303462424))) (node (node (node (lf 2617368583) (lf 1144027563506122780) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 6567833605142233874452) (lf 64324987297813) (lf 64324987297813)) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 113810124972175) (lf 109955995140140) (lf 113810124972175) (lf 113810124972175)) (node (lf 57729796874309) (lf 15839199340) (lf 57729796874309) (lf 57729796874309)) (lf 15906726059) (lf 1008895937332641822)) (node (node (lf 10330573011789929414664) (lf 14966718512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8781650092566125297862) (lf 1044936280431722544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007277) (lf 711647910256951312)) (node (node (lf 57727649128485) (lf 114358605185036) (lf 57727649128485) (lf 57727649128485)) (lf 1777863) (lf 3408193) (lf 1143997876691894296))) (node (node (node (lf 84122371432581) (lf 954849988058644510) (lf 84122371432581) (lf 84122371432581)) (node (lf 8523358271) (lf 1153055654958497812) (lf 8523358271) (lf 8523358271)) (lf 1990887) (lf 107212584484888)) (node (node (lf 79724190736521) (lf 113254932676660) (lf 79724190736521) (lf 79724190736521)) (node (lf 8560262138234951729288) (lf 17181868148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773485263) (lf 112163272884288)) (node (node (lf 10671579283) (lf 140752455024682) (lf 10671579283) (lf 10671579283)) (node (lf 6510223437) (lf 1062950679075455026) (lf 6510223437) (lf 6510223437)) (lf 17249059040) (lf 900799095143563280)) (node (node (lf 128105521160329) (lf 6494019602851450667020) (lf 128105521160329) (lf 128105521160329)) (lf 794713) (lf 3375437) (lf 9371864807339775852568)))) (node (node (node (node (lf 1204359) (lf 112155286667292) (lf 1204359) (lf 1204359)) (node (lf 11879637135) (lf 8707800028486463782924) (lf 11879637135) (lf 11879637135)) (lf 1007643) (lf 3391835)) (node (node (lf 1155085) (lf 9371846796239801221150) (lf 1155085) (lf 1155085)) (node (lf 42336097181701) (lf 97867943788586) (lf 42336097181701) (lf 42336097181701)) (lf 15906676901) (lf 10939269148)) (node (node (lf 46731190509587) (lf 1144026463994478656) (lf 46731190509587) (lf 46731190509587)) (node (lf 100344827939109294114897932) (lf 1153055656032239652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852679219) (lf 1008919579315667022)) (node (node (lf 999903581552427150) (lf 12349145096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1008921229187940496) (lf 1153055660864077932) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3424537) (lf 83565836730392))) (node (node (node (lf 10000343173) (lf 139646432968732) (lf 10000343173) (lf 10000343173)) (node (lf 4362477609) (lf 96766955749396) (lf 4362477609) (lf 4362477609)) (lf 14832804045) (lf 3309941)) (node (node (lf 112159850864772) (lf 92363272126504) (lf 112159850864772) (lf 112159850864772)) (node (lf 4899528711) (lf 130853695766576) (lf 4899528711) (lf 4899528711)) (lf 860233) (lf 107212987269150)) (node (node (lf 1677910035) (lf 9371954912317672259668) (lf 1677910035) (lf 1677910035)) (node (lf 1695823) (lf 1062950678538584106) (lf 1695823) (lf 1695823)) (lf 139654554599654) (lf 79167790219280)) (node (node (lf 1026913085091496068) (lf 6493920523659648335884) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9003002018649834406084) (lf 3309861) (lf 7822131139562495524888))) (node (node (node (lf 13356032135) (lf 756691601769955358) (lf 13356032135) (lf 13356032135)) (node (lf 1515688) (lf 1153018271562596372) (lf 1515688) (lf 1515688)) (lf 1585320401457315920) (lf 3506559)) (node (node (lf 13892706439) (lf 123151745286188) (lf 13892706439) (lf 13892706439)) (node (lf 99135164195684672269221896) (lf 130854635290686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1941613) (lf 4295327779)) (node (node (lf 1261056275853246472) (lf 1507423) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8781650092016033906830) (lf 7674701315354766327856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2089087) (lf 7822131135164449013776)) (node (node (lf 101716168335525) (lf 134149814779916) (lf 101716168335525) (lf 101716168335525)) (lf 2023635) (lf 3522881) (lf 900803493190172696))) (node (node (node (lf 110512261177481) (lf 900806791724957726) (lf 110512261177481) (lf 110512261177481)) (node (lf 2089151) (lf 97867541135396) (lf 2089151) (lf 2089151)) (lf 1925315) (lf 83567380365336)) (node (node (lf 114910844559501) (lf 918844280247222324) (lf 114910844559501) (lf 114910844559501)) (node (lf 5302231115) (lf 8707628904894762926116) (lf 5302231115) (lf 5302231115)) (lf 17114718415) (lf 116559171977280)) (node (node (lf 1269899) (lf 127555697705043) (lf 1269899) (lf 1269899)) (node (lf 53331750363153) (lf 1153051258925187122) (lf 53331750363153) (lf 53331750363153)) (lf 3318163) (lf 900799095143661584)) (node (node (lf 1400971) (lf 8560054939110678544396) (lf 1400971) (lf 1400971)) (lf 729113) (lf 3490125) (lf 756691601501437980)))) (node (node (node (node (lf 1335443) (lf 139646432804892) (lf 1335443) (lf 1335443)) (node (lf 11476983951) (lf 9003074034455920082956) (lf 11476983951) (lf 11476983951)) (lf 1728715) (lf 3440993)) (node (node (lf 15944059559941) (lf 9371864810638310735902) (lf 15944059559941) (lf 15944059559941)) (node (lf 125907840344261) (lf 127554758180906) (lf 125907840344261) (lf 125907840344261)) (lf 7449944167) (lf 109955995164700)) (node (node (lf 46731190542357) (lf 1008922871206674496) (lf 46731190542357) (lf 46731190542357)) (node (lf 130305886871693) (lf 1044936279760633894) (lf 130305886871693) (lf 130305886871693)) (lf 2007157) (lf 684626310076760080)) (node (node (lf 352291) (lf 1153011673687425032) (lf 352291) (lf 352291)) (lf 1745107) (lf 3375389) (lf 918817891967795224))) (node (node (node (lf 11074117765) (lf 1008916274136809500) (lf 11074117765) (lf 11074117765)) (node (lf 11879645328) (lf 129752305074196) (lf 11879645328) (lf 11879645328)) (lf 778319) (lf 3449251)) (node (node (lf 43432789794823) (lf 900812289283194920) (lf 43432789794823) (lf 43432789794823)) (node (lf 13893181639) (lf 127555295051826) (lf 13893181639) (lf 13893181639)) (lf 128108474212521) (lf 107212987432990)) (node (node (lf 253975) (lf 14966489108) (lf 253975) (lf 253975)) (node (lf 100948774286038799349235726) (lf 8707908131370195288106) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 25233784920) (lf 918813493921284112)) (node (node (lf 11342766215) (lf 90169349013516) (lf 11342766215) (lf 11342766215)) (lf 9003002017000365523092) (lf 3326247) (lf 756688304577249304))) (node (node (node (lf 40133852274697) (lf 7822176178857304195102) (lf 40133852274697) (lf 40133852274697)) (node (lf 1564851) (lf 936849887495585812) (lf 1564851) (lf 1564851)) (lf 1153045214564942032) (lf 734173610343907344)) (node (node (lf 9346855575561) (lf 1144024264971190316) (lf 9346855575561) (lf 9346855575561)) (node (lf 114912455614661) (lf 127557308317776) (lf 114912455614661) (lf 114912455614661)) (lf 15906726093) (lf 10939269172)) (node (node (lf 828746454143238280) (lf 15839518828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5436465229) (lf 8560226095687728234544) (lf 5436465229) (lf 5436465229)) (lf 14093884496544365527102) (lf 756683906530738192)) (node (node (lf 97318121808009) (lf 6567779557548658819084) (lf 97318121808009) (lf 97318121808009)) (lf 1630359) (lf 3293509) (lf 1008889885857677336))) (node (node (node (lf 7379454313395251101828) (lf 1008893184392462366) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 21475369022) (lf 114360215797796) (lf 21475369022) (lf 21475369022)) (lf 7852597349) (lf 918841536568459288)) (node (node (lf 7674638247921714299016) (lf 1144026463994478644) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 13758980235) (lf 8707655926492527198244) (lf 13758980235) (lf 13758980235)) (lf 7449976881) (lf 123156241842240)) (node (node (lf 1279072873654468620) (lf 140753864646772) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 123709085573325) (lf 140750643200068) (lf 123709085573325) (lf 123709085573325)) (lf 3547567) (lf 1008885487811166224)) (node (node (lf 59926672416811) (lf 828759097855049740) (lf 59926672416811) (lf 59926672416811)) (lf 15101272265) (lf 3457359) (lf 900806791724777500)))) (node (node (node (node (lf 872488965) (lf 116553870114844) (lf 872488965) (lf 872488965)) (node (lf 855780697633505422) (lf 93468018163726) (lf 855780697633505422) (lf 855780697633505422)) (lf 6510321741) (lf 3539297)) (node (node (lf 42334217805837) (lf 8265096195010743402526) (lf 42334217805837) (lf 42334217805837)) (node (lf 125907571875973) (lf 17181261866) (lf 125907571875973) (lf 125907571875973)) (lf 16040927463) (lf 116559171977244)) (node (node (lf 117108257235091) (lf 8265060189303468556360) (lf 117108257235091) (lf 117108257235091)) (node (lf 130305886822541) (lf 828759099868315690) (lf 130305886822541) (lf 130305886822541)) (lf 7852564533) (lf 684626312492679184)) (node (node (lf 1400995) (lf 8707664918298619166728) (lf 1400995) (lf 1400995)) (lf 1744981) (lf 3490077) (lf 1143997876691763224))) (node (node (node (lf 13221798021) (lf 1008918473160097820) (lf 13221798021) (lf 13221798021)) (node (lf 133052920774802) (lf 828752501322055700) (lf 133052920774802) (lf 133052920774802)) (lf 1827023) (lf 3187075)) (node (node (lf 87420906365063) (lf 9371954888128416448552) (lf 87420906365063) (lf 87420906365063)) (node (lf 15503777927) (lf 12752191550) (lf 15503777927) (lf 15503777927)) (lf 128108407095464) (lf 918841536971112478)) (node (node (lf 10671546515) (lf 14161313828) (lf 10671546515) (lf 10671546515)) (node (lf 131405666967755) (lf 828760199782613040) (lf 131405666967755) (lf 131405666967755)) (lf 17248985325) (lf 1143993478645252112)) (node (node (lf 57727112241189) (lf 97865930522636) (lf 57727112241189) (lf 57727112241189)) (lf 581655) (lf 3424567) (lf 918817891967926296))) (node (node (node (lf 84122371432583) (lf 86865713922078) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400987) (lf 140749837598740) (lf 1400987) (lf 1400987)) (lf 1925349) (lf 927848735286345744)) (node (node (lf 44531361882121) (lf 1144027563506122796) (lf 44531361882121) (lf 44531361882121)) (node (lf 128107668906181) (lf 130857722298476) (lf 128107668906181) (lf 128107668906181)) (lf 8523735147) (lf 109962102112320)) (node (node (lf 972878684850667656) (lf 2097363) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 6510223439) (lf 1153051258790969392) (lf 6510223439) (lf 6510223439)) (lf 1153061708313116862) (lf 927820693310373904)) (node (node (lf 128104447385737) (lf 1153011673955860492) (lf 128104447385737) (lf 128104447385737)) (lf 6510288981) (lf 3408201) (lf 7822320290746845429784))) (node (node (node (lf 2885804043) (lf 927828389891932190) (lf 2885804043) (lf 2885804043)) (node (lf 565315) (lf 134151425392676) (lf 565315) (lf 565315)) (lf 7315693605) (lf 1008895936929988632)) (node (node (lf 1204243) (lf 918844280247222336) (lf 1204243) (lf 1204243)) (node (lf 59928820162629) (lf 1153019372147982372) (lf 59928820162629) (lf 59928820162629)) (lf 7315726385) (lf 139648916504640)) (node (node (lf 10551960965571011592206) (lf 828739306377019400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 123709085573265) (lf 140753327554668) (lf 123709085573265) (lf 123709085573265)) (lf 3326217) (lf 9371846788543219826704)) (node (node (lf 26941055082509) (lf 828760197366693900) (lf 26941055082509) (lf 26941055082509)) (lf 761931) (lf 3391829) (lf 1008893184392282140))))))
set_option maxRecDepth 524288 in
private def p20001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18dc2e6863b0b1e327c13e4ca599661f141f78115026a05246528592997b099c13b4cb3886a32ca65dc5090c5318ac3144cb99192026c0bd4cb7919e10d4460826d193a1eec08a813518cd32d6219854c99670f741178ca2915b10d4456429b85360eba658c5c904f932a621a8ca8995f0524656c115118132ae30e863b0a6d1d561f1875499530f9c1ee8ca78c36329630e863b1931328e30d861d0b9a09f2650c443154608240c64c9f8a6e072c0a64c9d88863012456c8ad07b9326e225861b0c3a18ec1f38c99896214da606c43b18192eae21c8baa99170fbc6454c9780ce14d264ac4af05a5324e04d81728c8b19142f884e501661544205833899230efc0a44c8f85e6106a646c3e7172a14846094c8b82922ffc29a4c898b2e05da643c11b084a14843004bab9756060261ecc3d0301302e60582788b33185432185990842042c0ba4c858162312a641c06d1791019e5e2863280bf019c02f801a9903148429a45bd8c8e16f2274c4e9129d30ce6188630969b0aac302c6470c0a0f024a7c52b0a5a11d2456cc3304f522ae2078c2c91530fd41d948a78a2e14d22e7c5d10b9d229632685f78c5617da427c0570299200e2e485fe8f6b08dc5a645ff846609f2162c2c50bfe213a3aac117029117fe4018c0f11490f761f3842108950b164018c8107ba1d5445583f707f20fc445387b5115204d41c88425022e05242c686430bfe0e943da81350292164c30e863b0b16191c3028253129e0f0416285368eab22946228755115932064018c81115a110c6418c7f11551d56452844304e205ac5d08c05031a0f641298c53018a08543aa82331545320e1f384350842112c30d861d0c7614d428b86170c6e163c64088ad088609c45d08c05025a0f443da8149022e042c45484310765320622188a504ce05ac640826d0315320609d825304da2afa622c26708720f9c2108c449743110c1388ba098ff159463ec42d08a931ee1f58c79895e14da223c3e506da111a63bc0c7176d31d6043801a98e7122c0d64c7181922eda637c6470c8a30ba636c42118552fee1cb8bfa98d730ac098861f030216ae2e885aa98d310ac1c284528b7f18dc2df4c6788420fa461581490c2e319631b858e986f191c61b4c638782162c323860498c317142e686470c3a168430d81810806112a606cc0d0301317e1338c29985230ba605cc0b0c893176221826d1741316e2218c5984da301262bc0350246004c05645158736145262ac6470b422e8a629c44104e2158a628c397085e0eca627c3970765313614a83ae9897023c0794c49872e0eba623c61d0c35311661a844a988704d40a44c4182ea30542c64c0782ca04c4603818080f72eb40a4407980f2000c03d4c3f888209cc2ae4c3d8b42191c61dc5c504f130e627484ed08e918061c88600986f10e4322855282d305a405d8188983f0f8c1c88c1e986b09dc619c61b0c3a1732618c6470c8930be21c82670aa530b621c826b0aa530ae1f4844a985319143238c278b8a09da612c2b705d1308e2ff85df8c86177a610c39107be0e9c5e38b94983f0e9c0a48c1d8bfe190c2c64c1b84de1572300c3a70c0218dc2cdc59b02e9306624f855a8b5318742d44c17977e05d260ac6430b31304e29a8c118c36187431d4c0f84ca2e8c606c2770b42302e32385c49813099455f4c0782ea16843238596980b04ec5d04bdd887a2f72601c42f052a0ec22d8c3ef0299129e02e85b10c7e15e2027c19d094e013a600c03501592ffe31d8bfd8c3a164a057c0e9014902ae0558005015d2fee21483b28aef00d42bb80ac97f3106c043831501592fde0d08511047d175e30885d697eb2f842d64321862e0c8420d4bf3820e00d40914bf1862a106a5f7c2bb00352fb613f83a105252e460d08b9097d70fcc1ed4be9890a12ea027c04f03712f2e01e8bca97cf05bc0b6801a8c5f191c31845698ad200022b5c56b000115de2a580868adf066c01d81b08a4715dc2ca411d8a4604742b7862e854f0a0c1534be5833600dc0d54be388b616cc320862097c318fc2d84589893e12ea2acc5590acd15be2b785888b7318fc2dc45bb8b660cb632085ba864f0cb4209832697bf066c01f8495035d2f7621483f108a52f6e0cb804703692f6632385a097af12342a64bd58782169431b860897a7011424c81b490ab14dc2f1c27b0aeb18d431b85c88ae712bc2588854829718e431d85730aea178c2c982d3077e052a5e8c639179f18ac2f14bcd887a0fdc1c38452897f12bc43744bd897e117425e4bb3887a0ddc179834885bf10fc5d942d985be0b641ed42eb82d2006a172c2eb078e0b925e5c283075a124415344c98992106a0aec3fb02b92f261fd815e978f18545e2c6430bfd2f0e0b98bc18c0218dc2cd4bbf8b32190c30a4bbd85de0c1a5ddca7503aa2a9a5dcc9b703aa26f22fcc5750bf12ede21f82b705e60dd41a44bb5887a0dec5d9c2b706992ec615b843d06f60d225d7c43d070210ac2284bad8b42191c2c54bab8aa605862d4861d0c9d055e0b083cb02ad2ea624384b8974f135c26c8474974b08cc1b5809b01c12e8e21d816517312e860b5818a973f04640a54b9d87aa0f2403882e697370fbc29a4b9984ca2e4a5cbc15902b601ac1274b95886a0f7c20e844a972704dc0c040878106021c20d4b91820e08fa0d3c193034d) (ReplayFast.packedGroup 6 0xfcc6268cf91192232c17783051a0313cc19a4cff87e6313a634c5e919c9319e25484af05ca231a311c58b0b1a2f6460a862298c3145c1db4c21807e12540cd4c07982208ea5e9c4af0a71190e30b823a8c8317a463c463f85de0cd231bc42118d1188e0bf81730162023c311463589ca0cd2315c4890371188e11a80f68c430154405461d805e00cc1d8461188521142300c4250c01183e21a8c668c1b10d4630460b8876301a0a5c3ed0295155e20e8c2087bb10d41ee444f83862f4a0c1c43b030508ee21a844e8333066411d41b5832a06d20f6c19703d90a4613f8290852709fc1494337886e0cda1d3c391074d0e8e1c883a2889b10d422645538872154a0c3c43b030d05fe21d817e830b10ec0c245518872154219ec4390aad0cee21b833c867310dc19d4335886e0cd20d4c4370671064e0c981a88bbb18742ee45878c3a161a2cfc61d0b3d182632086088ad719042b545d58c8217522f6c62b0bd9161631585848c0f18dc30345e98c6e18d2208c6430821170e32185e88ae3170c2b845d98b86176215ac611056915f6308857c8ad318fc2b4445b8c46116a304c62108b510463078410878318341e046078c120f022eec60b0781176e30383c0856b176c15a45718bba0ad2000c5710001111e21a844698ff04dc0c0c43b030131a61f48449886a1122288c511021208fa626c3f3085e31322aac4390aa92e6621d8b98853710c414d46478882191a151c43d18d106c62208c7e8337066c0d841b985060a8a0d6c19b035906be0cd81ae8357066c0d5419d833a06e222bc43d08ad115621e845488a710f42294451887a11421dbc397076d0ec61cb83b0876b0e5c1da42fb850e0bea152c28305490d2621f834888b310f422c434b887e0d2a1a3c43f068d0d3621f834c869f10fc1a745638882158a2adc4410ab5157e220855e847f068411f418f8886063a0c4c4430311062e221818a831b110c0c6455d888215722b0c4410ac133c61fb8cf08a2b14ac28a4baf87ee2eba67ec13902b133ee0648bb28323110c0c84cf9856e0df41744cd186be334406488ca86530bcc1944c898a7e0c9a60cc46709750a6e1cb85270535191e2968c1882d3110c0b445a18b42191c6444cf1887a33c267bc43d09ba139446582b706f60d1c20984528bdf18742f745df8bbe17a267ac16502e9306e2208c1a9847308c1664c6d886a31b205dc0bb017e006a679cba110bd33c6215838108a533be17282e3090e128c25d461b87ce12c430d844b886a112a676c3ef00b212cc675c593029933a621583770645301621e8c0499cf18cc2984ce587de14da671c43b02620602670c4b1045e3312639c19b18e5337e0858c4e8c5f0eec42a45f18c5e17c266ec3790645178631b85e099b705945c94cd9818a03ea66ac1c1049932ae29b8c370c6131f621e8c7c938f026c4e3461b9956186a664c0a300350e961c883a498b3110c2168c5899670454658ccb304f9307e0a6858f9962163a118c115084a148460f405580aa303c1184c5584ca315461d4c3d887630f264dc26510a92d1e31b86350a6d27e660a85c68463015416282310f7612c41f78cc90b2732ac2c9464585560b4a1d9c7b90b0508c664d83f9085a0b142588cd507d6231c5e6823111a215941278b468463015464d842d19aa0fac4638bcd0eb20f844668165058a08dc1188cd9179a1d641fc8165189a0ecc46480ab0b2e026c1b586470c8a27e266cc2c50962145c29986310c8e16845c94cd599360fe421e8cd518fe23425a3c2c50eb208c411b8b47097a2ebc46480ab013627da66ac2c500aa059466a43b387f20e5c1d9810b189a2f3446487591927109c6494cd78a1618d431b86268c8b10ec1a8837b0c8a232a66ac4b11726168432386310a6d31ae1328c6a99a7046c0ba4cd186ce0db41af88c9118e2edc46546018236180264dc055181e326a2b6c0010c2215b2635c42102ca10ec6354ccf82620522454c397086222a2666c2f70835332e21d83dd18aa184a5c9c43b04d62e4a64dc8cf07ce108402a843b19360b12664c131195d331e12781568ba30fec03680fd01f602040568039006a0b8c0e3c3d702b101560e385d110be0b1411784b100aa1e8c1f78cc58a6e330e31a8cb18c6e32c265dc0c9176101560e385d1058a0154258885f045e1594435842d07f232ec11b8743058a12c421e8453155612f41c088630156026c4de4cbb87f210f45e6845310c20d441bf83eb10ca01e629b84e5197618e202ac1c70ba2217c216843d058a32fc3d18cc30e861154116805507ee01e411b898c9987071c2e8842d179a15cc660c4bd15b932fe21e8c5987f211523dcc6470be117462e883af04da05ac21e82c5031a094c0628237045e2a8a0a7c02d014905160a783bb028917463dc82c48b2b165421b83390ba217ea3dcc3af0f760fbc64c863b0c3a164c09a8cae875f10f462c41c78f7221a442e82c510be10d41f383dd0c36185c30e86370b9a18ec2c7827d045a1d0c64685350a6e219c28b84b30396071c1cb843110c20ebc1f983b30f46042c0a743af872e0fd41d78bdf00da262265bc40f080205d2659c14918ca1722652c39107c2046c2908425074d31361cb8c4c993f026c1ac80e098070e5c6014c2b807202923dcccb7058a316c65288c50f720f9c21a8421026a30ac30d86170c3a)) (q (ReplayFast.packedGroup 6 0x233446384af07d606c4468818110162f741cb843d02a214dc3188bd918620b544658cdb10be05ac20d8341031123360f3864307f223040d888d1054a23245ee835106f633dc46582ef119a0ee461182d4919b0a9446481e71182202c3218429179a1d6404d8bdd06f6232c1fc81b111a2109c1a882d50c92192c2e185e9177a324429a4531968e17d2152c64303ce0fe40d888d119e2231c4608bdd095e0fac1bb88cb0a6e2334318418183ce190c1fc88c108520ec46278517092214c440581b111a2350c46382a507d612bc30e8d2d02b21694096813b10be09ac0b281809a87079c32183f9118210a40d888d10a62202c464842707620a245ee8351179a0dec3ac88cb01362ef42f388cd98620b52298c1e70c86230421483f9189e2f741d88cf1118e0ddc46582ab0a2e0a241a883eb095e0b345e786390a612306466880b07c223026a0cce7074534fe25784e5168e17d43258d1499cf2f146734d3b8bf616ac0c145dd8bba18ea65cc59717b21ee465c817e97a70fac5e940cf857a033c5d94d17993e13dc18548c19a2e230269cc491037133ce09b817e9793145c5e44cad99ea2efe5df844a979314d431d88cf988e112a3ddc0810149190e467880b08420f9c22586170bd2229c40588cf08420f9c22586171a72233c0f386430216202c21083e70896185460a805500e232b45e4813b0f7532b60f38cad0c86202c02a8071119e10c4085842107ce112c30a83f5189234ec46483670512185c2f485c3182a054429b84a91a7e133c67985670a9934fe187830501360bbc3ac8cf9119533ce405842119ea33ca69ec2b7068d34ee656880b119e10841f3844b0c2e313469cc641118d190e0f38cad08620fd44678c4f0a2e0f9c69c88c706da12bc696864280c7018c09e81589a73233c65683e70862079c1fa8c4f0a2e300c4648367083e304e60984489a6f17a429a4d35896214e2699c3c907b20562066c2ab0c7d032e06580cd003534b62f485309a5706dc0284d1d80d6055a686c3d902bd32e61df8336995b233c466841d07be202c2258615178a329446047bb99ea217a2cac40d02fd0b560f384e50aaa098c1358c9d10bd079e16a81e70eb216541b8836b118e33c446445958b2a1eec65c4c918512145c62447bb85aa0fc40d888d1085a11543dd880b195a2f7469581e70eb233c41bd8cf7119202ac4658541013631244e78289192234742c64c9185de145c62482891a3a17cc64883348b2b165465cc8c70f76079c3ac80571a5634322cac8cd05aa10b469583f70362114c46881e70eb2202c16a8cf11192026c1fb84250f76045c69885950b1a058c60a81728c6f0f541a742d59a6623343dd88cf07d2079c3ac880b06e618dc30b85e90bc2319421882d5119e1eec40581e70eb20dcc31b8615182a10846568cb9119e1eec40581e70eb20dcc31b86170bd234cc46683e91a59347604d8d1c9a671eec40581e70eb2233c1b986370c2e3194698c1350ea934ae1f787ba8b2b079c3ac87bb06f633dc46582ef0b2a217c69881490b161ee461881a91a561552698c12d077e062c19a82631a5f17dc32685548b2b04c4059859502910b56463805705a934b64538c4c9a5702c4131818c9a530cd4452855098c30a2408583b0859f0fb428b83b7051231841674d27914e313a692c05707da0aac25782d30bca148c67d407580ea348e00781229a4317dc2d34d1f89ca1542019c033005a0c9a615c323010230aa68ec427182a170c0b98d1b881a0c1a68cc0350149345e6528521192d2e9e5d382f50645345619a8d1388161542054c087015134465ec8c31115722ac5c9461187e218422edc39105d20b9415482890bb62f141d14d0f80ae0fb4686c4af0b2633ea685c013024531861df814c85ab12bc16a82d305120efc0a385310216318266fc51719bd0d16264834505f5342617b832499f704d40a64cd185ea106a0f3c1e719a233ec464842d179a0d944634cfb99a2079c15183c719e2231c1ad8cfb1195322662682951911341e06480fa9a0b04c40b2817e99b3108422581650c262f640bf4cd1919e33440f34c23914a0cd2311c28b074a0c14301c5ed0c0516462118c2283cf188c0f3838511920e1c463837f11961eec1f684af0b2233646214c238516308c1d2459185560bbc2c585910f722f3c19a82cd09ca0a2c46888cd0bf30fc40d84505866a14142fc862c990b0cdc642830a99b332b440545df859a177c1824c9585563252311c7bb026a1eec4058623119d188609f801a856b10641a741e78c420ad40f3456d85e60d1a15ac0530c4215b4561880b056a10b442f8bcd118e12bc56b81e319b11b4664b83a68adb1b4431081e7958626440f3806f0ada2b5a633c40d066d1b463dd86d1119a014c4678c67101532be11a80fa8da3233c3dd880b022e10743dd83e90892185c367cc651885188e31b861718ca0fbc657456d895e231a28dc56d08b5137e064834c856b341446683f10c22159446887bb0262059421d805307de188436886cf118204540a48c8b0b162ff4311851f0a362f64618863b08020ff40bf85370aa2181402184ab095e139426f82b508b534163dd813100a6188421281170eaa188e0b286229a0712241524c678c6e185c63285e90c2a170c30987b908420fbc6568149077e14d429b8517095212bc63388c70512) (q (ReplayFast.packedGroup 6 0xe225bbcb7716fe0c0c5044b5387920f645cb4b219642080c0fa8b3496432d4c0fe8b208577030415d8d2a9bef36740d684930a99071e1e381c68d430aec02842e780da3784173415b87f605640ad8071049d1a7e1f08c8089a71a7c350801a851b0d94269828d060937d62728555114a35aa1d1c3eb08460a2c29083a2866309b41984df398fa0f2461f4df18aba13a41e48bd69bdf08a413a4ded8a5608fa6f5c3f706f6114a326c3ef0232351a1a6c0c909de0d32256c4e506ae141a19ac2ef09ca1554325864d0bd216fc2fb8629066a142428383bf07720ac415984b1095a1344125824d0a6a143c0dacbe3036937a621c8c310c0a101c2a9441986fe114c1e383cb069210640c44d45884635126c5c4211b152f1e09a8bc69bcf0fbc69a4cfb87ca31e22b8c3ef19f50a06140857097d3127c5f44da9885636a26c3c0851b0d367e0188d9e8fbf0fbc3ef4dcb87e2372a14dc3f3053535fe2728d7f0679232608d88c897d70e5c5f54345883602241a24db182d6110c6d84de582d6062202fc13b02be05a402f4de381fa03cc06483889bb70a0c142846908c60fcc6ed4de188d2118c25d4ce985060a1c6744ddf87e210a46244ddd850e0a141bf80c90691376e17082e300de12ea6e8c3831ba1376603882e69b5b107c6d64dd78862106a173c283050a0fec1734dd59ba62cbc1008b1e9ba707cc0fd8b489ba30a0c142806d07f60b8a6e7c9f7140a07dc4f54dcd83b23702518c09f02e1188e5188243145517f6373828b0de51646155842707da0a2c08b83a50b2217f43dc86229b9710a41d84dc987f206c2679c61317b233ca6e3c8c10899371638186fb1a761ada227c919122e34ec4404195832a113a6e1c0eb046d37062458037035d259e6518b94926725ac49981f512cd077e24581df006206ba6dfc2650fe1129625284ba8c8b17843224ceb826233aa6dec0451b6d36ee220843d0acd36e60238db7893606d26dac165084205ca2ecc44d04760ffc1dc8336834f00840d3457f80ba17642bf4db387f20a8a6c9c02d01ce364a6d8c433083536be1f2823a95b71f3c62687d0898f131c26dc48f09b52abe56f8aaf09fe2b6a6c3c03701592c5e2578698934326840de8b16956f0f9c11d8d870c312a1e2188433054d06fe5378a87037e2ada6d6c3e706ce304a6d5c09b01c936a61bb84509b4f124c0d64da5810e34625ebc4310a4e2f5c6244da38b1a30540b84a678486299a6a1cd430a6d36860fd8a369b3f075c0d54b69802604a257ec08705d60292528cb6914a2091c57e4d9d891e06b26cdc03502511156213809f02f105ee21483f108a905c60b8840302f5366620f84489b2f107c1b38448876f10c41db4d958072364e04080a69b2300ec1db4d8f807600fc1d84d8d84c613742af4d3b826e0f9c1358d3b1b1723042254d8981f60c640794cdf8bd2319466f4c0787ce0db46038c789b0f18a42834405880a0cd26c2c5a70bee169421d80b30556181c20283369b0713bc2af4d8187de052266fc3ef19be2e6a6bfc40b066935f62f48c7a8be317c463d4cdf99be05226bdcc49189e00f40914d7984d6058466d4d778a6a30cc2a84d7588320642601c3f3180535be26282fa85d700d401c83b0817735bc05d4141836e087a05dc0bb1ade063c0c6814105d5217e05e80c10035160601b8d4a89d31574274855e886b0fa4225433182d60632180c3cb07ae0b9a161cb9b182231b206cc131184502e609a841d07220fa421a81171a6205942c5858d18ca2f643028c15178a185c0bf8173074a217c198804900fa009c06c82c3060202e414885d50b0135ce15e80c3069111b623685289ae3086c0c84d6f82ce04fc0c5409782620242000c09700010e2e09a809086870d0c1c54d6d86aa35ae17781a89917145c6454c8787c2321a680c4e50aa918860a086208c6b0d9417782ab0c69188e1b282ef1a02188a6acc42b1ab135a608b83e31acf059403d4d658236358e2128bad87c22eb26b0c3e10da12d3609b8b4c8fbf0f841f587de9abf03140c745dd8bba14da6aec4af11e9356e2578adc9ab30e1422b4c978136109c0bb43a3992e0e8a6abc1191471355601d8d538926066a6a8c06f05c935361f38d4c80f704c403d8ce29a9f10042254d4d87c20fbc3f444a3894612841ed421d869208741a343a78846019c1d3460388460c2c30183a69a97123c0cd4d49883a1b426a3c4231759351614583a49a8730442244d3b880634b62008baa99ef0fdc22a4cf586e611325dfc42107ce2efa620c42119e9183613281370c1a09da5e3c115029104ae5e38ca4824f04ac00381269847045c3074c17826a183a464c42511922e525d6c5210da123460b28117084a310469848cd9a622eb466d4091822a183a000c09b01220a442ec8000919700dc05248c7822e109446348c98c2a305467a48c7982e31b2460cd110c2522ae143841a90bf1074224416182c21552405c3d9032117062e085bf0b521d6632588aa8c8700dc0cd45d7896a12dc23a445b88b6175c1484595816616540d44531816605fa273c17318c22ef2152c4eb09ce11d20f3c55b0aba13741318d3b0671060615288c903ce2304405864317ba0fe41a881b111a2233446382d511960dfc3ac809b015606044e042d5895e0fac17782ab09ca14c419a41818c86079c1fc88c10852) (ReplayFast.packedGroup 6 0x18c1d882a10035137e1bf84de908b191c404cde717521532030c23500d633f41fa84311b92378c1758abf027a0182353ce4d18f51a8e63485c8857f0afc0284697840a2ab234ac5651ab103e607c82651ca231ea2e0c36d047512765ff8c7a866b18c46a7863a8667233c2e642f9807606aa140c1a51605071673c827681f3303c07c81c507f210b4229837f06a22f346e48db30d2a1a5c41c88311066099419a82291019071660780f9186a395445e81c504ca06ec21d884d104204dc17c884907220f8434f863117b216f46188605049a154c2aa804b093a103c0c38333050236e217cc06d072e10c467e80410d4a1aa403682350576006c05e80f30ace021c657896a85cf159c56541c580da0b9c0b281c5116a0be4134824f131e04dc73b85c119a90be647e8601125d07160b2806d198e042c14d8431008206bc132824f05f2320c4c78a71025a071461e42f99c2222fa07ac01b17ce021c20d808901e90b9e0368cc702162134410826905ce21241f085210d3e1b443188401186d0b9e218804100da33f41cb884d0d4e1a9435182e7049e320c1e9813d00362f9c05e80870836202407a82f905ee0d444228335107d22f66078aa4916b22d430088bc9a5701b42188cfd00822afe695801a857701b415d4aa59caa099455f826504de08d46578aa4957f093c55f4e7987ce3a4a695cd2b1cf101061fd8121008130d672a8c349d2717142e68d4f9862311c6a74e91880230a2710c431072e150412e8bf118910aee09e82ba9c2309dc61485c71a4f305465b4cff845e12c43174c35981e20da1cacc35047503e667f80f9085a2f341ca4cff826203e42168bcd04ca302467f8c0d82ca303267fcc2710713026137879d83620f246fe42cd8a2e2fba07cce550f3a395416683ef1812309c09888fd109a04540b28cb3199e088c2c5858d17b230540bf817502e202c4213808f12560e0c07c4caf845220522f1c22f0962178a3cecc0f0f3920261178808981309bc1288c0898d701bc657434d856e0d32479c8230232212a271c43107e6349a270c43119fd0e4e11484dd1bf10b361c982cd0fc10e4e1c98395981e1e521c9cc6b1c42206a166ce2111e50a3e0988e10816f02c407d40b5819a0cdc1c98395051a0b3427184e1016a02dc1474e8f9ae62f9a1c4c1c707120b8a746c4b11009329e1b38805194e1122745c10b1881166e634859a9d1302c45d945fb8bf616ac0bf428f851e146a743c3ef0bb93a1604f81809d0712f46ad4e8190be03ca73fc4cf1b9e07f41018b1e864b0a841924e7d895e1e524fcc27913f205da73dc09b1381353e6a785529cf302f40794e7784ca04dc61e4e7593f239c2739c38517b939c6213809f02ed392e72582769c2305fc0a680b11c2139be2e78cbc9cdb08cc13c4cbb882632ea1c4c28907112afe1378abe8c3b02640bb4353845209f214ec2eb014d010614e861d05d6363c02040cd86a60332735c3eb095e0aac1c885dc8bc7178c2994ccd97ce3332734c37708a5399e1c38bdc9ccb076c5f24e6387ce304a730c5210a65397e0f184bc998738ec1178cc29c2b0e1470a4e5d877614d2725ce4b1819396e6be880285db0bb41854cb981660bbc65c81769cb32e8c6be85a49caf27e413e460187c214840b28600845b08b413d4e5587ce1832729c2d51221326e1f584af1935393e1348e4e9a83108c14584af1a81394631e85cf04ed393e70283bb1c7139362f48758837312340dc4d4187d63502725c3bb1a6d3926257862e9a6f34dc2e44e47845237e2722ce330fa9390e04e8e4189aa272a71fc3f706f6114271ec1371c0d38ee25885329c73178c29a4e37899a0bea71ac359177938ce145862a97f712bc6724bef87e22fea2dbc28517dd0a0614085b69c63160c0704e2f8952014c6124c91895e238a29cc5e90bc214e464882cc9c5b172413d4e018952309256bc3ef04d23802568c36b013a1354185462b95a218ac56b4e2b85de0d5c1824e2986fe35ca713cc2511c5389614483049c470dfc5ee4de7890a12e22d8c5c9033317a463285bf19ca2e6c6c085b10496093428781010331129e0ca8045094d16ee28b8de6833306642dd8194865b16cc19681989c430994098827702930fbc2e285c90b7a17a4632824b173609140a442df86fa0b7a70fc4a9095e24141be83f3056e01bc1744dfb895e0aac26a85048a5f11a4238852f1bf511ae25184b888cb119423584ba9bff08ac6ff4e1d9862155269ac28b15a50e9e2908119074e34d2285c4d50a15380629a863117b230c47004e1b86fa341a70cc03b1a95385e25e8ac4861f1354115809d13f50c2618483ff061d30ce6198c7a9a070b6c6814e1586fe0bea709c0b3066d0f161e2841a9c23014c07d4e0f86aa36623acc5a50eb111b624a864283cf02cc0f3443588be11b215ec41f0869018603082bc9c1b18740ac4e0b8c52172a612c3f706f63092317c2690c5e381266bccd70a6d380e11782290589309e1348c2717b230c47014e09844e09f2703c269181a103c6144e0584d209ec61e85c5081e30da701c2691c03154c2078ce299d70fbc6754dff86d6027426a830f0a1618b62f7862c9bfb15942ae4dfb850a0e641ed4df989aa141a695c441072e10c40434cfd87ea047c67e438987c23502106c211041a158a15ec0c1046a06dc07d8051057a)))) (q (q (ReplayFast.packedGroup 6 0x110445d824f035e12c416f815f027a036471d8517189203d455f8d03160608344d040d98c7218a406c8225844a0602153c05901f21234035806d11fe107c15383a6891b016407c848d11fe239424e84e7191a242a273c6e50dce0aec11a8d2a893b03e402c83e7198e042c4138421195912361f380f9083e123424e84e70ab605942258615182a164408584ea8b23107c1f3844b0c2e17a430a85c30c262f6402c83fb01f2056c096817f016214dc254830119f20a241b385930d3e1644488459391ce164611a8c4b1779156e1f3841f06ce112430b85e901f2141640c869f1055139e47189030a4236b224ec0f900b2123420f83e7054e127408584e70896185460a84eb9d0a36d2273c05919fa10c402080f90d261a3c15d84e3846a2afa24ec05908620fd420f83e71792313a153c3f50862107c1f382a71b5a112428b8615189e30547458824891b016412781570216107c1f380f9195a107c1f38ca6874f0f9c47188b712060a9c2908449182238ea185c90f1b16209a16fc3c91a19044e5ec8c31030e155405884dd09ca0b7c48940d986a20d5c1a68912812b1394414405981f2016404a843301b21f240898bcd1ce61f3c3ef87d5095e32942908ce68227036407c87c9012a01643eb83e70842112c30a8617178a17a465287d518f219cc33a82fd0f9e2b6c17285171c761eda06cc0d9012a0e145ee8d590aca10cc5e6805901f20c2c0898919095e138a151c08f02e10a3e085860e846304c41184113893a34c206cc0d90546016206cc09500b203e408983a7070603640988165051e34c42c58bd909190a3e1f7816501f2245c63686130c2e2f646328235051d036607c8059022604c427380d9060e22ea273c917195222e21e0c917012223a21d3c165120a231c481411380b2025407c81130706300c6268ddb05e20b942a083a685e3002400b8122822704c42758904812b03e404a842d179a044c3e887cf06ca12bc17887d907821f4c1bf8bdd1c890f06257836505de0aac272850509aa0602178c42d179a1f3c25783650aca06c40bd845707921f541bf855b1a821f4c26e851705de0aac2a684cf0a09044e04a805901f20bc408983c1121e233448543c181f2016404a842d179a0bc4089830b095e0f04271cc690eb10f061b2891905161644315837f12290c2e48388cd12050c1e1f784b10b261d52089c05901f20c1c18588e507de044a185c307012a016417880f907de2f741bf80590616166c473430b887603e409883ef00b20c2c21188ec86170fbc2cd4307812a0fc402c82f1026210b45e680f9120e337c3ac42f187de04c42168bcd02ca03e421d856503621e740bd845712ba0f24131837f0ab6338c26e85a30b4a169c2d58bc518ca17dc17888ff12120aac1e042f187de16ec0668911022e351204ac05901f202543eb83e70fa2109c2258615178a0bc43ea8ca50f910bc602c80f9012a1f5c1f387d1084e112c30a85c3182a184c5ec82f1060e301c3e743078862109c0b2806f07e60d9c09b817f016208d40798e1b011e139c3e942f180b203e404a87d70fa2109c30d87b6857b362c476409580b20254151c3ef01f20af44758113822a127466740958546016407c84e3012a243448b81170b3234c204ac1bb07de04c402c816501f20354636861317b205fc636861718ca18542e184211846183c0a6890b0dda1bc4089810d00860d9c02e85790af615a42ea809505e20c1c185847d052516ee698890289c70fbc07c84e3121a23ac2cdc115199e166621381650b1a3054742817289c703e4271813109d7024447144e387e631b430b84310262337a25ac2c10ace3a0a151c2a30ace0e9e12a8aca854704c402c80f905460e9c15ec3ef18da190430b42a380b2059407c82bd07de04c40b282a311762414258829b04aa23ac5628115097601ec296849f04c6158a151c42118da185c2f484b501220a8a25ac59918d90a8e15183c78c3622da1d3cced11750af615e88bb121a245c2588427022e166a15ec4210262308c30d88b885470fcc2188c4f0b7622ba02cc0f90f260af42198059179a35641c282a3104a15945ee83c7095e20bc415839107de04c421d826b19ca3a1c65586310556103c5ec81871d1220a202cc0f9105a0af43c98059074e20ac6468818891b05fc0588c6a874f03e41f786930d1e0b9441284af0b8231a430b42e588660e0c0378c4d052a149417284b5174e175a15ec0f90f260fbc098843b104e0af441783a7085a2f3441284af06ca108c414837f17ba38cc415442386ca18d427282ef055617d469484070c0d0e9e69d882c857b03e4413879307de0af42168bcd0aca20940bd8457095e0d94415837f08460a2c6a088290a2e0bbc155854d099e177a15ec0f9104e1e4c41682bd105603e43268818857b0af430b8c650bd20fbc667810b0c82138c41242e785e635ca05bc1e3016d0a9e1b6836711fd0a5e24682a680b303e412a879310322014746813107de0a5c41785370c6218ec3dc8c4717fa0e9c413843305ce2f341c2882517ba01645cf882a874f0fbc07c83a7057a20ac416843117ba2f341bf88250c6a20a214bc0f91d1a201440c82550bf2209c2198695105a2b1425e838315860d7c41482b70ada0bcc2758be906460a5c25d45f98f260fbc1d3882b0bf220b420f861a844b089428548b587ea) (ReplayFast.packedGroup 6 0x17542d9438d868a202a169c3bb077e0b4a1c4c3e704750df63dc8c3103510b3608582cc86df28fc1228b0686bb0ecc64f433d820a048a19dc071184906a668981a8818f031c20c8413082a0d241eb8188830f0cec2a9864b0c9e181c2d48409030d0cee207840717aa061a185c617026a099c0cc4185830a060c1df840d081e0cec452833c82ff0bbc1ac80b3084e026c0b2817f0616168c2d385c30b0a345a049c27f0b6616d42ea856b0afa0a44049805c80bf059c02f434d8466328c67a434b8a82313209ec7b917b204f2031c0b317b21ee415e82630ac2137403142e786c20af430982e6867315946f942d586ae0b5219ac39715f90cae1ae8d84864f04dc5d542e781660d84173823b08060ffc1dc81831a42384a185c0b30bf606a2174c36f1b5d0b9e1b0844d057a184a172c26f0ac50b7e245856e85a30e741cd823e83df0fa4306408d83de02320afc36d02bd0af63dc8bd9016606140c183bf18cd0aee2678e24856f0f9c19a42b386fa0d32158c26504f50abe1cc88aa855b0dcc11d42a59c3a184a150c32b064e0bcc1c6428d95e22c340fe89de844b118c2388528841b03241bc81b585e60d2a0d7c1311b0105e621f8c8e82b70a841d8413d8166018a095c22b0a1503661158df880c716541df833880c30bcc1ba8d3c80b309bc274404b81f201640258db300c20b04031805300d604ac47588bb096603640a9806b1c2d03666d988bb096620b406c891700cf148465280670a6503666d988bb09661bdc37d843307ea31441d885170a4a149c14480d905520aac48983790ada0a9425a40d987d614cc5e882d080c701841f58059009636cc07c812b11d6018c48b8521027a14d2031c06100b2012c6d980f9025612bc37b86fb086610ec67e882d02ca036409b8c7b0c663054031810b024202dc37b86fb07d6023c050801b02f20ff42ee82ab12260de4173406387ea0e5c1d88b9700c622d415083d319990366030812b095e0b0425e824f12de036209ec633178a3294416412b980e018206cc061095e04dc1f58059009636cc07c843b0bba0aa4155891306f20bcc2b68349042a341a05bc2351d01018602c804b1b6603e403080d900da0e0c05b88eb122e14841f085350c662f14652812a816f012c06c838300b201b40308db301f20f9c095813d02ca108422586130c2a2f6460a8e8b07f601b40ad8d1d038e04b417480b702fd03660308059009636cc07c890501b2240a0afc35f120104f61fd806d049e331c64183d702720b8c14c812882570fec21d8819105620b4290813707c2107436885db021612a41c440d991c603d4412406180b2012c6d980f907ea01840368dd10706313414a8cef0a2e0b8c17282b70dee1ba434783e706be1084609406180b20fd402584331b6603e448283e7026e20940b28421078e112c03586130c2e2f642f4817f0a6a02c428b82351b123122025c05901f2036402583eb00c2243421683f91b92114c487835106fe24241558d3e80c3012c030805901f204f421683f91b92114c1a8837f02560e8c72989188257016409e83f900963724216845306a20dfc07c812b11d904f606c806101f223ac0af882c8097018402c80f9009610b41fc8dc9179a114c483890306fe240441284e504d615543248bc5194a238a05ac3d1027a31d2030c0d900b203e40d78061121a37245ee890f06a20dfc1358d7d121217d432582ab1afd01860d780f900b201846e48bdd06a20dfc106842718f618c431986390bd2170c5e787590f720fac38086fd122a06d425782ab05de02d20dac43b169a2452030c0d9035e0fac16080f900b21bd437c882d084e12bc1b281370a6e35f4318864b0bd6189c2de80611236159c1358cab1bd21554126840b0a7a14ec15782ad051a18242d98db703763302030c6f70df6018411288ba835f03e402c80d9035e10c421d804b1b922f345ee890711fe1b74370835106fe09ac412813712020a9c0b2842709ca0bbc1dc83bd05620acc2aa86490c9610442f485bf0a7a14ec29a8c99049a147c0da420d81f220bc16a8828835f10c447588e51b922f345ee88ed11c60d441bf812b85aa239a089c16518fd03d60958b9481b31114603804a8187185c2f48cfa809703e4025890d11d620b40af80f900962434416842702ca036448d8059120a0fec03686f70df60e5c2188cfd0536010409b826b0ace044c31885e7041a0ee40d780c3054e244c21f837d057603d2153c4e51a5e18fa061c3fb00da1bdc37d835106ae244c21f8cf901ea04f40618c8303a61a820d7c8eb1176093c0d78b09034a0602106c431193214d429b88bb0a2e387c624854d12260a242678e2a8097036407c83e7054e0c2c02583e701f2107c16f82bd0896185c2f48d8b04190b7e20f804b01f20f9c1b384490c2e17a4282420d8d3e2462025c3e701f20c2c07c805907f60f9c20f82df0376012c22586150c2e30542f488a708620832025c41f07ce0d9c22486130c2e16f461885e9105e2064348868d026e09ac61685351bd209342aa853d0a76147c0258db709362f8a16fc567049e2b2a153c3e701f2241c6c58824841b3a2c62740d981f20a9c486890511d620b406c815f922e0f8408d8d4681b303e402c806d086233f402080d905761bdc37d84e281b301642188041053601b467e839701f224341fd86f70df6)) (q (ReplayFast.packedGroup 6 0x11c0a98a2a808f011c03f81b304fe065c17f82910a1a174c5f0856917b603fc080823f037d007601080db03fa26dc040801d004600ac4c48a2b01d6029403981530d41020606d80210102008c057820f13120784350420f815e07540eb898e815f07dc536898d03b62a8a040c0db03ee008404084990756020424c83030042020424c84970629020606d81f7004202bc04083ab015e02041818021015e020450e820f14d102be0dd80af01b607dc0108bdb09e60c741d5ca6d150a073c551431d86060c56534821114f90c0e0ea81cd151102be23e84110b6502060c980db03fa07dc0108081015e075c4db8a1d039300b407587ba815f29b44de8a21006202ba040c989131a25ec4c280370101064e165802309aa0e6a06dca9103922a4c06d802114d6133c287830303aa064c5464303953a06ac5f281ad0006001c01d803113761174230848b145a262c1818a9707420c5418e81c3033a2a0a18ec8b1189a22ca164c02b17d907260108c2114d5036e0108a6b0392183c0e4802114d6036c2ad8a9681b7008453582f901b6262c0108a6b17be2a4c1658a2d17ca26ec18181ab000e369c0d68a9d08c20e841648315848a08fc54742c991e223bc129c42f007d07260108a6b099e18242ee8037035600845358a8d03262a420dec48b0c85064e0ee84ff152d036e0108a6b00b6076c54840af81ce1eea02dc0310355010e075800d801a0292010c20103f6081454689bb0042262c07586910053078411b402183461a8410081fb151a133c0d180290c8208144dd805b03c608dc01080ef05922a52010c02108fe08dc0778043152a06f4541821109ea2a6a02dc4cf00b618d2021c0d501d203bc50f8a95008615fc03b405b899e068c0148641059608040fd8a8d004208144dd84d509fa2a54077823703a20e6c5414029899e08040fd80af00b6050c54680db0c722a44351868d005216b45f0825303c6074431a81951505036e267864903f608144dd80af00b6050c4a28039024e0cf462b83ab17e102be0dd81c9037a2a5c54184890949016e0fd8205137600e40108201151a11fc2678491145a036c18a81930b5e15f4057805a862b00e44a28649062a1a341218a8f020e04a421883a90a9a021c71080ac862b00e45e583ad063a0c540948105083512460fd820513760804546894508fe133c32486cf0482091c5478a9d092200e4543825d17f11b3e01c8021032616bc2be80af00b6036e06a803901561eec18c8a1f01b62a52057c043143e020604080ae8d47150454f46418c8229d2350ca710d2307ec548450f9b4e124c32186910c12075428746918bba07544e044118baa1042346ca9d03f62b82324c94303f62552320cad503f62a4a31ccda1145918d654b81fb15b115e62bc862b97c20652313c627013a027c38b46278e4602643cb460f83aa2a42287cac703fa2a4208ec3a100560404287824502391826304820303fa2a32304ca9903ea2ab22eec9bd139607dc4dd45b1829216c22edc8410bb617722fdc0991411176e2fd8c5b0fce176c42045fb98b61f9c2fd892b182e2102303c3ef188517ee62d87e7085a23742fd8785179a2484301c4af0d460d4a2fdc8dd18b61f9c42085db044e026472b81708bf309dc36785c88bef015c1b884af04f617242f08c6505a70b4c2464149826a05222f3c61f0bbf173c2ff43b597be0ed22eecc0f112d176e08a88f68b4f04d466f41a98b5619442d385f7016613940d441b5836a13742aa42a382160a8a01fc03f1b21170608b83a4854b0a9463645bf9cba36022ddc40d0c0505ce212811702e51686213809b1c690b3e167810b02890d660b2809b06b232e22cdc1311c09161e062833086bb319471642998b0e1732034c29900d20b8a19bc2ef06ba0cda2ccc5651be101e61b180788b27099c13d85c5186231542aa85cb0b0a17242f488ad0b2516560858bee8b2721a426e8c7b09ca21844328bb500c202c40648863174a1d0a2c8c1a1033e09822b7c3eb19ad0cfe25e81e303ca055a09cc1fd15d502d609c80b485f7132419f82fa85b3128416c84bc8ad7336c04c85a08ac302ac21980868ab707646394553884a334a09ec363027914f609d8de489cf139c3ba4505885639a2273c4e70f1214f41f3844b0a0a187a29ec4e70f12108439d44e789ce1d3c607873a8a1709e468885c489d7094450444e78e76139c27585c918ca142a28fccd108e9142e2b28c590e4e0fbc5e3876a89cf1e2c3b082670e7608a413a85c50b8e30c460a855309ce103c73887808a0b173c275c3530ec1139e133855509ba13943c380d1036b0ddc0da44e3822a12d61338e10872b0fa41ca44b39016158a241cc151ce1116e1f48bc685ff09fc22d407785fe0b24148404d87960132027c241048a29fa026c04f033a01341ed400d801a001403b4073801a001403940298906091c0148192893b36546c982e289370e1c1fb8450891b0fb4427406587f616dc00d806505c510ee059813d1c61031e1bf80c6883b01b41fd842f052a300c1c1804105c6047c2db80a11a11106652f824116d5105651d82411579104626a8290854f0d5c153440986ae37d2203c42102ca33cc22643ff883e0ff61f38d42878f0f9c66c43bd84e205ac2ae855f07b235c21cec39d072e04a21d9c54b08350e9e1fa81211c190e6e23c81950522) (q (ReplayFast.packedGroup 6 0xa0c14282e105c601c46f0412387e610c4141800b0032048c1d8433982760ce21b7c4a91bb10d6669b827c867309cc6af4337826a3a1a18ec283001600640918dca862b02cc3314303961a28640fc8b3a859307d44e842c79b9635546ef42c185822944121836e85230a4418186c085230b2433c83ef0dd60b1c34e82650522359a181c2c705ff10b415742c7858e1c3a164c69d05921b04375804b18aa08cc32f42c9858e1c3c21e83f9027614bc1638dc90e1d0b1e375869d07ba184c5ec82c9055e0b1a16cc3f507610abe221816b055d0b2634e83dd0c2a2f14218870d194a1b62163cba30d810b065288a5d04822c1a148c2830216045c6e5870c842727644f581fb140908462188c48833b120c30a417f93ee27640f989ea80ff1394572407980fe161c02ac07f18b6060419c805500f21d8c133817f09ca0674198407980aa0ce46878078841f0fc409a842d19be200a0f6c13504ce16c465e407980aa1c6c3e383eb046612bc03c80db0f81077e705850683b309bc2cc4183830614da0e4c23304ce06ce03a8c3a81f304d413380f880ff0154160807f009601dc0ec886b0302072463d87a3036618c20ecc42d0aca211456e41c9826a31ec3188c310f720fac133817f037e37a426e88650552137a0d9cc310f7201542168dc907f221ac22981bf06fe219203fc07f1b9201540d987430d4e1d8a0d9c1811b9207243f881b310d507260c0805501ff08cc64d407f80aa060403f81c903b2077c07f8e590f1d077e72c872e81ff04c468880fe83b31d8c68787c6839321ac3f881b30e8501fe02a856500fe356a0dfc2ab06b6139468a41bd822a358a0d4c1151c21069e0588ba4830b01d42e241838aea17fa0bfcc330aa9058614485a0822714842ab41018466315207fc58b091903be1b1811280eb30c4680405580ea01540c0817f020203fc077842d1bd6058409b82331c090586134875f174613940b040ef81de040207fc101030a1cbc678880f030209a41b580ff10220dec6f58acd0306104c1098d3c820304040c281a7035205ac3a141a9834e06040b581b2834f33c40c281a706f606a40c08c5b036708cc2c941a98eba1d0c3af813b0312062c05882630811069e1fc842d08a50676068875e830b10b45e6417f80aa01d40bf83f90362316c435417f99e205fc6e488dc82ff0604216817e830708cc554417f87f237ac5e6845306a2372440b876311be02cc119817f077e0cda089c26901fd040662d87f081d304ec062818880eb044c469810111ae015403a804b10c2301429e80c704c602c420488d480eb234c0c0880d0eb602ac04d807501d1044e08088d70302203402a83f9085636cc229875b06a20ddc46a8c5b10c2059413480b30352060a080cdc900a903fe27281a90166061207cc5b104f5015602a87bd030203e43ad823301fe2184604859b11ad03fe19c818100aa03e43ad88d704660cc405880d104ce235413d836309ca0df42e240f980aa012c2c3886081df03e40c040db81a20cc203ac2fd03021d6c05580ee80ab06041fb8cf100aa1efc3c7842d036237ac5e687c70f8202ac38d84e50466026c4de89cd0426036a02accf107ee10b46f58bcd036202ac0c0843d00aa1d7446c88dd046613942cd886318ba09b4198816b07a20d141338ace80ab060402a88110e5e205c119859b0fe20cc40588267081101560c0805501fe1d7c3b184e504ce10242aa80b10c9e0cc42d4807481ff0604077c09b046626f44e08bb903c603bc23d89c881df06ec4de8bb903c607440f089c9137225ec0ca8bf5034d03a611b8e031379036e13389c2815f363c6a9407f8c8e10b467b880880ef12bc430407582261d0a01fccdb007e168a021c02f00e900fe60a8c968073369c01f81aa8043109c1ac401d80722fe2006c00d003a1a82006c01d001a2b0400e80db03ee2a8c0fe8043158600844e0404397be076427e8ac4804303bc03b401d801a036c0fe81f70042007402189c517722f7a021c64317ca12545dd401d803a29b44db8a75008613f453b8077863202aa021c0ef09fa29da00ec01d136e29e40218a7480e700e45f880a8808729b44a0893f0086078c244803905062a1c23284bb016a0b62021c1e304a9007603b8aa708da26f2006c0db03fa07dc010800d003a010c0398077137a06f4555407783aa156c5f289c880e7008c23e84c114da26dc53c81e300e629dc03b85d30b7208dc0748a1d00fe07b2039c0ef046d010e350800d158a036c0fe81f7138237040ec8aa2803b003406d81fd03ee008400e804300e626344bd8dcd132501ce0ef8ac4808700844c48021001a29e406d81f714da07f44db81e51b8500760398a6d136e26240f08dc2801b036c0fe81f70042007416082cb058e010c006807380e62f940d5803112f501ce0ea81db1319003653689b7131201cc0f0802d001902061fa8c4880871a8400e82cb0582036c0fe81f7131e2a8c4e081d70062010a039c0eb01de264200ec0db03fa07dc0108081003a29b45f289bc803b020400e8be501b6020400e847d03fa133c28781ab1b3e06b44e78003007625ec22e89a90592174c5f08195033a26e2023c1c315110076010801d14d208442798a7c803b008400e81931311007600e84990042036c0fe89b7010212a423e84c101d600b453881c9143a02ac05282fd00e6) (ReplayFast.packedGroup 6 0x316c050ce550ff9023605082f702de02f404640f7830a07bc07b8c5b08422204223834d09cd111e21084470c3e173c226c35310cd111e223844d11160d7c63888988a7707ec5af40f783de332c0b28185026e193c1e380b10a76244405984e707ba185c2f48615182a108430d88b9046a01ac63d81771206023c07b464f9a76246231bc34f00fd14ee17984ef0c6e0b9222dc0a11991112e1eb818e8713099c1f4864e865b14ec0e0832d1b7907be0c2844b08b620ac0f787fd180e20d41c4837306be139c63b884287130e2430f85cf06a6204a199c26707d209dc1998c5e88b7112c636861f0b9e185c632845b11d219de1a988c2889711143cd87d50842353422586698c3e173c1a987c28cc302640b84185830a249c330883c8c9f193c13d833388020cca330c6611215197e5d083d9187d061632f89291216099c0c284e7046619a42a9891d07d612bc42a466989ce072449241858cbe24a40c2890a8cc735f423e465f8aca10b4485865f11260e360b5844304e230fc1c6855e8cc30f7430f85cf04fa08a446d418584ce197c44980c7124a061465e465f981e20f2327cc0b185d022e045841a82b30fe409d81588a5310ac0bc450d8a5214343c9464983fa268a2bfca491696091459f42138afe2cbc10981f91609191e0098d9a8c13091c5a145c195ce091c51d44a7942e091450043478596129a056c285050e0d1c03f40138026001c0564129872e375a00bcbe5035600c407940098012005c0944455823632945e08454801f18242e04003801e000c0944641978632922e0c5c115e918e61fa80ae8c6b0d94145830888df00342d6846f155916b60068a9888df07cc53d41ff8b5a11bc53d81ff139516b653686971379129625285ac815f10c461080ae8c332c944f982031671132626481f503fa292a264c9af03ee26ca260c4c9098102be0578c488c1f07cc0ff89f48bdf17bc57d45ad8b5a04e630782050271183e4ea81fb13cd18266ea8aed03ee2c1220cc419161118160098007014917be59381f913f900160028b688bbb277c57d81f515e1124e24986428b83374c58f44ed89da14b417245b986ee115a2d7c2f319b916b62528af7164607e44fd459f8136167c2f78d1b192d16a6025889e8b4318242ee459994d229cc1248a6e8b2712dc5ce458f820a04a22bfc21303fa08145764569810e30021c6c3cf0719129e0e1801f094d155e00689cb153207e453d4553885a37aa29ccd7b024d14c61f88d7a86570cac298452f8006348a294c11b022a1f52287c0051a15143608c882a8a0f04642908a5c89fb12242438c4889e30dfc43940f7870603da1cdc2cb0735137e1368260878b00d41ce43c387860f12264ce7f1b9e07d459744c19cfe2d22252c4a503fe080c0fa8aee894b12644ed81f313e112660fb820113a5125e2ed890e892b12541b583670ef912563bd8373123d1206243852882ff05fc2408af503ea2bb2240c1ff03f22c7a070c22b01c10a4e1658292809b0f64026439b80460e6a236c3df08d90476240811c89230f8c2e0448d9bba01fa045c08b1c6d120e674807e88470fac29c427f8872108a000c27f000103661b580d882570dac095402d805a1eea1dacda7076911fe12e84c888df080410189b688cb09041228b0e82b710bc0ad439994ce29021aacaaf06aa13dc27c8ad886ab2ab42798aaa862b090455a42b588c23062148c4ef18a5089613984ef01a212ca0c8c4ef027609cc0688c5303220f5415a419d833a383a069c42d08ad01fe1cc82250522012c03f86fb0d260d5432e407f80fe0e64112817d0096004400a80d305220c54059826f04ca289218ac2251caa198203fc399044a05f4148846f002a11a400884f10ace012c0698a2900fe0c52203c4e51af10e66237846908ca058c60484f1073208940be8291002a004438184e50096034c32e80b3144d0e66112829104ca2e645ec85ab0b8a19440258d011cda198a1b7c39118c634c2070c09901c10d560598361080d08961aa847f09060894354868106de1c4c08b8287073236c438483ef1886163460a8a310da9120e17f822488ff316c112447d8bea192c0df447b826a1812236c1171a910d56112835506df10c4157435586aa0f2c62e435586aa0f9c221829106de11b438a870b1c1e185c63286ad0a5e04ec698868288db0dbc1aa829107ce110c0058019002a0044236847b0d36134c70786170bd214bc09d8c810616199a23dcc4508db0f9c22186e70d261bcc707861718ca14bc09d8d310ce90dbe14383991b610d5615783e7050e0e646d8843106aa1a6c38383dd0c2e17a46328d31193233ec29b86770d9a0dbc3824355855e10c4138816b07ce0a441aa8e0f0c2e1864632862908da063c259813b09ba11ec23e8d310d26391c345447d8de6391c369447b8cea391c338446d85220f9c70786130f720d540588d6b09ba112662983d91741071613381c4844b1a1c35b8291044a1b241af83e70842112430f85cf06a61aba112c46d0d961194148846f08d2089427884e50a86097c56f800d0d5d089623d817b044911b62368dc90cd111ee23281630d0e0a0c6ef86c5190e1aca236c68702860c7436281bd0d65119621e8287073210b420d441199b6168c60a85528813003455643b1813a283a1d6c58f18850576036815c8757099c03a42e387f6))))) (q (q (q (ReplayFast.packedGroup 6 0x83c73982e1069f12bc18dcc6905db172417642e18e4212bc170872b0aca21141288b7a85c331ec2f4847d029a1c92107ccf1041d0ae623a82b909460b82189c86f00f623d2107c313041e303c1a7431384a20c6c1f8842908a20e5c6d883130bf601e21d0c3f10852169a18dc429072e05ac0bc831b01aa08b603c822704590c6e2b2831a85f7105c17d41398272080c24c429388f20a4a073c2f9076901361e8804c805b039c0164393884a12420adc3f502b5066609a81988127007c04940b587a602d217dc41305f50e261e28576870b08cc2fb437d82322eb2166c24f05990d7605589c0869f396c3d442cd8ae6385a14ec087053908b613e85c70b9230542f4822d059a2e6a1a4c42907e2169c2d28ba280ab099c748805480f70fbc0b28ad704d2145c2ca807a8687303c3d9433b84d2384413b8c0d021617241dd8bef0bd2229a186c30d0bfd0cb61f882a6864b0a9c24b431b846609f42e48d7d0fba07243f1430d8b4e1722163cc21058d0bb61a98078819b17c406642a397ae0162032cbaf07020a8a020c429072e10f45d7829500820e04644808700c90a8e60182a319110a9e04d836b084e17fc2e385cd182a167c630817082db0e14214839705e614a4714816d08b60c945f342a5850a0a1c31b427384e637c2126cc5d027e0f641e58c1b086215046bd40cf819e2f9c294418995422ac41218a6c82b704840ad4167811a0b920a6c37705e609b4068844b06910436636861718ca184c61885bd07d2099c09a8389182e093461782a504960534086832c82770d2403f405581aa01e4113805480bf0d4c27282a6801304ec1fc805f00122e5a02fc3f90276059c062824f00be0622148c4a9067505ce13389f9052209e20a3c12d184503861b180e109ca0df42c140df828e037c0b942a9879a2eca153c5c50b8e30c460a8cb70aa10156133805504f203dc148c5c5081e31ba117c26706ba34c20f7c26703dd08b63308054841b034429e41ef822e0f8c2fc41b587420c320c8c565032106761bb83288323067410a8190835310943aa8c1d0921069e11a82b482c309cc14880d102c1061e0c38c52833b09c42af4191987e061e138816187b2063a06cc27102d6098205fc3130636106a046c4ef00fe30e201fc08d01b200fc0b083af017e215c258822f030e139c0ce88a104ce072442a822d11320fac2e285cb111630c42c2855509ba06420cec857045e093c2b287b4830f0ebc6d981851b922284133885507720fac153888b113232ec5e64161811a036401f80bf075e061c27381611142099c0e48e6d113217142e485cb186217a42c2855518f61374445819180c22ed40d3818482c308cc1d786c30d8a09bc13e85c70b92170c2f48c7b111610b42b28dfd00b238fc5d78593113205840c24187875e3724450826704ee10b42e48bcd03dd059e0358235027603140ac818901e6059c6cd40bf80960832028c0bf00a1036601f808d030e03641ee861f0b9e316c2264187981e00fa06ccc5b113d00fe0c8808d007e0ebc440403f8322036448c81650096139c0c3803f0309061e0b28439172635e409b826b0b5613742728651122206d41bb8061016215b448182a907d6061a0c8c0d9011a316c22740d9811a372448b80bd07ce365c30a85c30842023406c81910672244427382ef15a2060206cc917017a220448b83e71b2e18542e18367084209bc09b83c701620364277856307aa06041a784d5013e0bb206cc881122e05941f38911033a0602046c08d01b206a460787af06861fac133858709ce1f0c73685c718be30542078383880218721a1c67d0cf610b421e8565187e09cc1e483d9079e13a42af845902d60ef41c6818f08361f0c26c82150626094426041a981b202340d483ef026a161c273805504660d4c07c8cb30b9217a45cd851711f605ac1368591085a0abc2b2838d00b213642a641a9981e30244508267035221d20f7cd7d1115063673a8352812303446ba8bb0811b036404687e90cd20f72046c0d9011a109c04884e70466343c1b58c5501f20d3427382fd1246227c497816b08922e84138818d07960f5c1a1849d138d024606c813503de31b4048861f0b9e19da0f7c0d9011a16a40b5826d018a2384114835301f2172c4978629096607bc1c9408d9a9a03640c280bd0fd204d41e0808d125e099c2d88def11c102363f4813504e202342738233196623e2046c7e90e221c4c23d892300d30e0c0b5818b011a0f2c1eb80690c4111ee5fd863b17fa2f1c47c43c1817a036413fc5a9113e083608084e681b30f043ea820d09ce343c481847b030a0dac322891901b224441bd827e81b3109c17784e500f203643168ad088f71f541e0820d09ce343c678890284ff049c12888e90a1a295a106c42d026a0fbc106847b123215c44408bcd018e240c13f89108ae31d646bc85e918ca13945fd8ce50ae22444717890288f710b41f785650936240c42284af17f60d944b989710c622e1423d837f05562442106c42d030a1a5448c820d11022f3406389030cc62442106c9191af21374272820d122119161fb81b087831f5409a83c08b17162c2c68c31182a32dc68f4405886e12bc1ad8c7b055618c419b87b90809111e1f7805719290bde26a8a0483df0d941ab8923056624b20b7c64508f903de04c822713f102f60f780f71056) (ReplayFast.packedGroup 6 0x359405b889e818b08a443440b784de37c42a0844100fb10c41fa839700d608d41088c4f007a047c42f80b701f60c642b440498002016443b824f0002016442c88a3004a13b42588d65113e0fd4218804901ce0a0443440698202000402c80250d8e228c43b8d6504fe17fc1fa84310b920a9c2f4889518f6223414d8c4d052a145c2928cc30a66059c42c84a91739016662d802480ab02ac2178334809313f425d402580aa0094024804b028a1e8a024c001004a015402587b0804b0094622800104da015402480250cfe1a0465e8c5f0b8e103c60a8e710fca01a402c87e0809300940008c450f8900960128145025d009600087c507ba185c2f48615178a170c30987b908420f9c335866f0ce219b43e380550a6a14dc23b84a902d609c430d8c7b09560b143de80c5044a3174126806900de061c3e08301007e1efc26e835f051214646b6863f05de2ef418283a50092009403e84d1021e146a02ac0cf00aa0f7430f85cf06a601541ee861317b204cc5d187a280ab04cc02a414587ba187c2e78352826704bc1ee861f0b9e10841a9834d0e3504be00087ed0f8a08a4198865f0892085410d85430811033e62280010f8a1ca404c822718be10040b9405580021f1439480550f61017e2128427030901561138c548003303c02f83f9000204bc21680cf00aa2f346d9886f10e2114c16a84f080ab000409780cf00aa1d1202fc079076a051402f803f07c2000409780cf06a617142e48c310bd214dc25484b102661ea43d083f700de33e43d682671a010516000812f00be00fc21681a90332051438c87490e96045c6f583490e99051611981a9000204bc02f803f045e05143d541a9800204bc02f803f019e33c40cc81330f510666000812f019e1e946878744825f0ebc0978587019e015438e418d86b601920b8c5e908f904be02f81ef007d0196257806480b331ec2ba8352801334e40974001819e000402c8dc910f2017c2468008825f06e42a6405980b204bc21680010aca126c422805f007e033c3d28117097e049c531412f80b21ecc02f803f00020d3c44783871a6204d429181a9060e18f4144885b025e33920adc43705560cda02cc5870003033c02f815b07c200040b8856504de157c277807f18360ebc21687450d6208cc6628ce106b2016425f88510a2e2ebc2c9854d053e0a5a0b8c001075e033c43c40019812056c06780790eda089c3e686db00021db20a2c09b04ce10941f08e3910aa09ec2e285c7186230542e18c2f0aaa103c20584f3036a324a099c3e104ce08bc69881990a46192c31e855509f214da097c4a91aa1000608b842507c232c413e812f0266171c2e48d61182a2f146328c690a3a05c41c98145059600020adc05f007d033e02f80cd9aca00fa03dc3f1050601fc24182110a7e36a2032c4e50a1218943dc8c31037d017e6078065019e017c03d83f1085203345e68267096a32f408585c50b92313c61885e90a2e34042f185330e9a0a443a040cd80ca033c03d80cd1c46099c65e85c50b9230c46be8d011111033615c874880cb017c21480650aca32fa032c0cf00ca017c03d84290ea6176c5e68e23084e223c44e82cd07d612bc1b282ab05de35f4066806b198a17d42f5822309ee3212067c07b08520fc403280cf064a396c1538887039237ac44840cf87e210a4032807b054e1afc35e81d880cb017c03d83971b66056c03286570cb206343a984b5197a042c2e280cf18061ee4618874d037e1d220c6c6590cae0762032c05f00f6083c0c6823302b60e5c13e8e5b0b8e305403286bb0d7207240678888841f01ec1f885651b522ebc03f8e5b0d7207620c6c23300f609f472d85c7111e3054032407b875e017e107818d00be0b8411682eb00f60fc421482670b4e192c680855510e613740648bb485d70b84214820f00be33dc2b2818d05e908b61708429041e017c67b8565031a08b41e0405f831a083c02f82e105d601e411480f885d710a41758bcd07e20bb2170c18d0852017c1078bcd0e3a0cb43e5418d85c2017c189834306761eac62f840f031a01e21a1c429041e0c4c67b856506850d2617784e506ae162c6c083bf0c7e34a469385f286270c4c08a83ef06370f1c1d643138852083c5e6805f08520fc417583130636109c03c8627045205ca18dc0550e450c4e2ed82a70e550bd61a4887885db23dc153876c85d715941c6420f841e0b861d082ec841f083c1dc42b998f639bc31e420f8b0e017c10783b50e41083e1f884291cb60a9c3ed405f863a0fc42148397087a017c5d783810536300c62682951912143c29782f10a4a14fc19182eb00360bd408182b880bf0fc417081b1041e0c741dd805f06260f0418d807b097e1ac4634816d08fa21ca18dcd5d06350f063a2807b0ed9017e1dd82e1063a04541e083cd184e0d3c35c816d00f2017c44443cd87e20eec1f782e103620d3c447813119660f1e114807887830eec1f882e1041e14141e08c270e92198c3a643c1841e0b841f881b107760d243a943bb85c20ee61f881b1076a1f8c19d87a8876b35f417642e19ce6083c21483b50aca211412882e10ece12bc5bd42e1876a09442b28429041e39cc170831d022a297c1788272876b10a41078e7305c20e5c1da87670eda12bc634847d02d605e43b443b58852083c73982e1076a138c3bf43b58852)) (q (ReplayFast.packedGroup 6 0x2fbc08581af18d21fe440084a9018a13542568c250ff505362b2814c82e30dac26a83b081ef15042b2817101ed056e257839102b505c60008cf11ce6012c09381710b0e1fcc3fe85211aad05c6000879f0f221e343ca879b018e1a7c0b8879882db31942f4800102da1fcc34f87fc829b00043cf8e3d0f1903de2b280f7028e0fbc2a0814d02ea2fbc085831a82eb0fbc0008079045209f42e485e90a6a059c68788350a42206a0a6c001029a05ce11482330e5d0536626827d0b9203e40a641678e621a7c273414d98ca17a40008823028a212a0a3c56500021e7c38b823319e21e540c6814d0f3103de0008cf102ce01e4114827d0b92178463281470b3604ec07b873e828f000439681470fed05b6000859b11e606ba0b3c0010f3e1e3438b8e7d046618ba0a2c5210289051e257805706e20b4a0a2c1190b7d050e0a1897e808f263c0238ac4828719244cc413f807e20aa09dc3ef0262307a099c023052504be35280010ded04ae14282870275045604288ca803f011400f41058a1a1f22073c471050e0234073410386e21252053c00b091a029a07bc79f00ae20e200fc01f00b9039e142863681c30dcc1b3836d0ef5025604a882e819f0d943c140c5895e1fda031c0630b8901de1018a2e8093003451b402180420094000804911da23ac03b8143000205ec09388e9022e050c1288a5e80ef00042a1842d02860944062803f024e045c52d893900ee135443688e502d614a447384e5080a238c5e683810eca0d8c52b40c58002050c1288541085a10f41f88bef0a62042c081810500ee03144368259031e161c05880d10eca0384473405584062702024c02500420004024891b000204540de891708620152062c5410a8601a62188397015e312400e821280ab000403b80691105012608a814304a2012452f817b024d012602a804880ef09ac07340558a8615040a18251085a10f40de803f072e0fc41638c4f189214c428781050252007410984cd1c2a2f72024c055009101662a181fe80ab050c128843d000206f401f83f100aa01dc504861101320164087407787e210f421681430a82313c6248531020a04a4097831108a5012608a80010ef2026409a8da31b01008601080010092220c0258021000201244418077004a033c3bb405f86f20bcc7478178809300840008c5b0fad008603b802501ee0124099805f007e012c0b28001021e04fc06288e5045613540108c9706d6239c2ce85850bda18a46d586350256014c70088e2827f043c0b2811b0c8104ce02581650002043c09780c511ca08ac26a8021192e0dac473859d0b0a17b43148dab061204ac02984a90596389a097c3f118fa043c05582c70a82150c03ec9b7139e155c121825b137d01260248165007e1094000807d0ad60312024c049000236cc339807b02da101c3e9404987e200040678cf10a0a0122083c42d1b52150c0ce40cf82ca34440678597070504060838d9a81ef01dc012800101ee0fe4080842d08a600fc1a8812f026621b443e811b07c2148404f845509aa16ea099c02500ee0ebc07b410f8002043a097c101007e0fe4282800119e23594473866311c5043e04c809f0ee10406000810f1c46399c080410f858e2f740bd8001021e02ac1d7886d0e8e21f404c842709aa1d1c21e85410a862fbc6ef8a1713b60a241218dff140228142578151172221ec28982d717d504b62a18c9d04b21292087c3f9000233c42828101875e21fc331887a81ef00043d387c901ee35943ea40f7885a00045ee835101ee031c7398bcd0fa61f443e784e505de37ea07bc00107e21c7c115809918fa04042a0854302d603dc12882f70fa104061f8843d00a903de1cb82fd0a522b6c0c687d280ef009407b80770201043626a830880ef00043ec800111da000402581650ef2321c48c843d07f2015404c813702f601dc2a18e41121d03de07b81018002246a07bc0010fb200041d7888481cf04c40b28d2d0c15033e1358326818b012c3b240b7872e0a7203ec07d007d01de1fc87030dfe0104282890700ee2452020c041023e300a03ec165082101de1f5832a80b30e041bb80498ede198c3b9402583020006607800107ba187c2e78049004a01641a9885c804b00940a1824d18ba051c01f4049800200940248059021a21e202cc02507160002024c3dd0c2e17a40128c5d025a308c5cd803f0a2e10c4024400180ee00941f781430002016443b88c5049a04d401f8117045232c202cc00100b203140128115028631740968d810b1a2f14652824d007d01de012800100ee07b447e4077804a045400081bd007e10c403484e3114501a60a18c5d079604b409f8c8b1af50166012811507de0eb2024c025079604b41478c4e804b01241ee861317b22e8c02483dd0c3e173c02c827d004a08a442e4025809201641f383dd0c2e17a429b85350a2e187c2e7827d0c2a2f142e18c1508420094652803f07ea22a4108810b051205d4206835300ee140c27f8c4d060a218a024cc0f004a000402c88770092359444f83f500d21b24363854f04ce02dc11a856710d202bc1148b5112d62bec12c807d164e151c29d40b78002099c3a88c5f081e100407b886880d30164000804910b2153c0128877049e359444f83f510d202bc0d2856716110126607800100b2228c0348751009221dc36486c7004a) (q (ReplayFast.packedGroup 6 0x392c3c885210f3501a63f987f707461ff2032c7f9184e1e5a020c7370e5a1cfc399873104d210b40698351008230a413b84e7081e100420585c71c96170c28b8ddf05761532031c02f0052018c63e83cb02d210b422b817b02d60f0c70a8435098a1532031c7330e7e00a462c871702e603e2017c02f00a70fe40148c7c805f00bc06a8033005211140108827030202ac029402f805e000406a8033005210b4055807900a61e5c41d8e3f1a1e20c2029c09d09d500be06a842d06c608cc197802904fa17141d58cf7005d010e15e8d8d027900ce2158029197e00ca020c2691ca21a7a019c0291ab200ca01ec02902f500ce21580290b7200a45d78445007a000401980d306a231f41e480410e3e1f3c3e987a700420aac0b281e6808300f40008029006605ec09f842b175e00b4422879d04c635a46ad887a806700f40008029175e111401987cf095e00843e4806700a604fa019c03d000201fc0148baf0066196c07b87730082018c00081350ee60aac21b83ed06dd010625783ed00021de45a3847c806700f4000807f005201040328043027e00cc374827280cb010401e800100fe00a45d786df0086018e139813e808704d4000817501320602020c02d007b00a45d7803d105220943c980330e6500f62158029175e010402187170f321e3473e80ef007a2b72021c029008205ec5d78043029603dc39c84e7026205e2021c02901a60d440148c7d0792010c3ce8263070a1fdc41980630bfd010e119802f0b360192020c07f00522ebc02080430cca1c5c3ca879904660634139879e808700a4020861106a20fc403f842b175e010c32980f70e7212bc155842308fa09cc39f404380860102029c3f1085600a421e8191058e01e419a83bd04a205fa021c3f108560c32020c029175e010438b8e7d0fbe060a020c029175e010407b873902b6139a020cd0f00522ebc41a85ff0b9217a46328145103500f6422879e80670dc4692402f800220e43cf873f108e111c2ef85e4805315940198587007a014c03c8229006615142a18541000200a40208251005e2fbc07c80d7109500be03c816b055e10f40178043024e143c178839d0c420fdc626806904b202440454053806600f4014814702d900ce01e8001006600a440080790452000407c878c807b00cc014804100a606743c987f507de15142b2882f00da031c5e68829007a2092036c19d0a8a150c2a08029008210f4399806d07e208445f78043189a0b7405b817080db20642b28074807b12bc1ad816e806700cc0208053007a0f1c09d403d805200cc0be814c80671594014819d0f26010402985410a86151401e8ceb096212bc402806f104900b62228020805300cc0208545005a01c403c82290a8600041fc8029010601ac036805b08a60d4407880ed025a01ca041c3af029500a600080d501560ebc3fc84d5013a0c3c0148a0480e71fe43fb80c509aa15ba038c02d0aca15142a18541006600041fc8041087a012c03c8173015601c439f826904ea17242f48167015e2fbc0a9818680e301c472185da80e30004029826919fe01cc403862f00e212bc418407384520dac04e827905320392016c0330a8a1594039800100820fe42a18db3005a05cc678845306a20ebc03240739b6615942a28543006600041fc804102e601e401680730e7e1ce413481b2805b0ddc016407387f2014c1a985cb0b0a0004678845306a2038c05988471c9220ca019c445006615142b28021035e20ba019c041088a150c2b280210e6600cc413818101560c3c11b81e1031d00ce2b28445004220bc1fc850519e20662016c033087a0bcc0838323005a029404182a900e5019640087fb00ca1fda0b8c827030205c43994159910200043fe414b8e8e0004396410d90f600043fb40f78ede000439a40d790461e7c0938506809f013c55d824714dd02564c789c101ae288a020c565033a03dc02087930a82150c2a2803d00962f343fa8825018e20a404a8404807b06043c98819087a1ccc03a83f104222f745f78335007a042c287833d029604a441283110aa6209c17d8095013a135450a40758f2604fc03a840106f901d63c9813f0a1a06a40a583f71049010607b819d0a82150c2a28565105e0fe440c843d035e1ccc03a882b0082209c05b8181058e043203ac82f07f22064290869f035218c431984010816170c6b0810b02b206043fa8ad1104e09ac2828075105106be1fc8453179a0dfc0cc404187f21a3c34980410a0a06620d4c82f07c214846bb80950aa6141441283a3104d067622285650041066641486631049063e3998181104e02ac04e82f682970dc42578057029631ea0c3c94d158e29c46d28205138105e621b8e6a82eb045c6d1875482e700040b9410d813a01f207bc0f718b615142a080f707f2000403c81750fe608a40868db3179a1fe422987f7018a13541a8856e821b00043968e090b8e17242e185e90d3e31ec3fe87f704220a5414487f906d602740864175809601e42b280f7000205d4411873f045209f42e385c90b8617a411480010d5a1aac07f8e770d3e20e4201840d10960104568884082eb01e413482290a1503de07b854300f208a4128816b158e003412c8ca082db00043cb854300f213542c380ab0c4e094450240f781ee15042b2814d00f208a4000827d0b92172c632816d0c52) (ReplayFast.packedGroup 6 0x2c23a401b8016006a019c303051a07ec01940e190fa00043fc40db82be24141ad891281b328cc564824714e1035e519831514e1031e00480011176000405e88c910a5030e06b8ab2815b250c4b481f51261027659882431651015602a8aa28137091456440979306080c4ce409194b62d9c1228b7c811b085c079408384822ae203fcb110406278203dcb2113d901ce5998b7f03fa2822021c1f91611006602180190dae01cc339868f00d2025c35a40738086006407080430d6a00641f386d70d1e03d41ee86ef0c2a185c60a85e9114e3a2c4544071953e2a040fc89d080db2a0455e824315cd010e0368043000200643558d3b0d0901b60cf81a102d6137a032c5e70559010e00c8001033e068406c8e550d0900a6232839880330024097401591d60004410401183d60b7c0f4400b8016004400a80010d6e01a4021831d1b9202da00ac011001610c415786868023004400a804b0002002c218828301ce006404085171b92010c21080728033002c2188123063a03b4371802900850056349801501860a1c005807f087e04a40b18e76802b031c008c011002a0194061848d0031019600a86930022002c21882830b3603b404085171c9d0056008804b01ce005400ccd3b00850056000800b00fe11a4231807b00e2154c37384b90dc6026c25789c880231c0c00086ac80170044000800b00da01946e24011801601b403286ad0d0e34ec354400b80fe0a0c0058019002a11a4231801101060ddc1bd84b9011a134c34d8699162e34d2046c00100fe020c1bd86e30002118c234807f01060dec25c8377050612bc2fe8ad2810701b404186b700021a1a041c065091a04ac056821500fe0a1c142821d011a000404186ac811b123400580190de602341f08125025602c434980e701da34140b281170262024451a408d891a04ac056821508d2118c17180e709721b8c257837116ae036c0124083800209a407380c30b362d3c333837105c61a62036c06d05fe010a036c0650016006400a801100d21ab4269806907ce1a4c03f8b950c2e17a4640830b041a199a032c06508e211cc231808d00160064239806d0549019600480650d520064008800b002a134c34984730d0e2e5430f85cf013a030c158406580021bcc1f0847300ca159402180690d6e04dc66c80b101050196032807e81db19d4000866681cf1954000865c81cb2bcc57c82451479036e11582290cb9030e34982330ca901e61b080e680c71504030c415150100a601482e8804b009403181811b7e161c030406380c601e440a406380c6060472a87f100c20d7c1b3836d1022203c63b880c80c7018c1f4823b0c3e173c13b818080c7060403188170f1e030c72a87f081870ce403040638302018434483950f1e018c1ef83e501ca203420e880f083e01846e385870fe1018e0308587047623043f8406180c6205c030806501d9018e03c881500c634ec3f8406381b603b2030c18100f2018440780ed0ace018c0b087f080c705cc03c88150e5e0da41f38d990c3e173c158406183021cbc03c881500c2203406182e880c301e440a80ed0e5e018426e843300c6133c1b98173156d03b603c81810e5e204440a80ed0fe20d8419880b101ce05cc13e40ed84ca0b9a073c5c50b9a1ee462385d881cb0604000881281c72434000883e81c301a434740df977e39c206bc2c9153d034e1218a70819f01dc4d440cb95022b8c10289d0819310bc04040c788e60272037c06f01c2033c3be40c5904601a447e40b780d20082059c2b5090102be4a7855c814f118411f409d80fe032404140298052185a048c1170b46169460a8c6501bd020e23180e680d3316c0344051803616dc028406980d20e2c12880690b0e110c000871f08420f746b286170faa17a4218837318f6398c3e7851707e62b6c62680b71cf501a600087c918da185c63285e900d20b0c6728d310216145c474800109c2324203ac36d095e0ff2039c3731cc501c600a80a680df0354081404d87a60132036c0d100fe032a031c2f306ea2edc615832880af08a44b34053846a0502021c6a900021bea020c8010002221201ec5ef0c1e1772019c9f5040a2bc2017c88300021ffa016c00d15c500a61b880570bd2178463282cf17a50026029803d005a00cc014806302f610b424d803f024e010432f802f00860a2c128800914a9010e000804310f901a630387c880c700f4019807904a2043c1ae4043800223443e8403d805200b4021842d0936211465f825100c62064412803d095e049c2868a5880c700a4021842d093600b4422865f197e0944031807900d200f411482650fbe0d4c66281491cf901a63c886031035018e0628b7a808701e40168033005210b41c680430caa194c39687330e6208a413282750b9217a434f84e707e20a8a021c029006600b4216838d01a60d44021809d00c61fd4115826f00ca157c41484dd0875018e0218029005a034c1a8822904de157c26e84d500c5010e0198737045600cc41380330e6e00b4014842d071a1fe4069826501fe0d4413a88310b8a38fc021883a80cb09bc6c1406383be09f2020c39f0002045c082402f80021f3c086823111c500b6016802f006600a40318041085a32fc24d817b00ca125c411884b0c9a1e7a032c065104e2064415864d0f250196032806904d230a4703840f0262)))) (q (q (ReplayFast.packedGroup 6 0x54004838f00de2c040928b6481df041424380ed0916118400a84bd01de0054160823f0212057411b411581a60052082c1e3049d03b6243848b08c200540768e5f01b203be5c880d281db121c245846108be006400a80ef04aa0a6c09380d88077088c10181f51676005403f8b8f01da00ec12d813281db080c6108b83033606ac2458b8b16fe04fc0e789a7022a2c72049ca07048a27fa03dcb5d149609145a0402b984201fc00a809300f613240fb84a7141600ac260813f130203b44f181c1012e284407ac1dd18e503b60e7800680f701fc0498c21002a27c430c89ad048a27a4260813f000e07740e7807a812700540fa8203012503a620d80a7048e24ea06bc0150c0200fa066c0150012220c3fa80f502b1024e59c80d714860be416f8b370126308459a813f019a266a06bcc21166a09145978b2b027e266c00380cd804e06ec0ee81cf03aa2cdc04b8b12818b020c00480ab0ace32d2041c44101ae08dc0ea808301d2043406280cd15c103a606b823703aa155a041c0d7046e07542ab80d7046e075422080150c0a04345fb80c50092020c08240d78882168423780e90ac2232a032c009109220ac03284e6819b003400a81050aae091c0868a36814b08d405240cb8442156410f40c78432086c2b140c1802a00244168113105502ce066801480f3012c03ac015001200bc08981588037006c002825118b601d40128d550a82151c03c83c5006a191c68c858f005a0bf42a08547004a005412c80c10416081c11a855f0166050c0638130818302e405f80fb043604dc5af8b6109ea2d6205cc97512d608044b240798a82151c0658024803700946aa85410a8e032c2a08547049e006429382510242047c292815100ea0094016808503e2006c68c80e7036e030415f407582a60942034c73300d21d1c0b2807909ce035c0128bbf08423104738810b0ee2300c03a876e816f157c2ae84c301d901e66b2873280d301e4034877880f302dc09e87330aca316403c40b7827a0fc405b81b10ef102de2a780b70e6501e603c84e700121ddc09e846d0e8e147405c4143834a050a07bc19f03e203da0a1cb0b15d2070c4cb413396de09145324111965a29141228b3c820f129c4d940938982084c5978a05032e00546cf8c2102862dd41658479020e2df46d38d550376073452d8b19008a06542d980930baa0444099410798422dd400a8517020e0be40038090820f00540e68b190a42041a03cc0790e3d01a60a3814900d234ec0a541498e6607140a3c0090a9e008439e411581ba0d1a074c0e90b020452074c93f002a0f14074893504b6091c00689590a8e255208ac115001a2552053c96312ca106a003c1ab035a001c05340538182014a057c19f015d0506252802480fb01f400a40a180020282033c7f502b2019c4364097832a16d42be804505960e6c187805c80ff15042a384931aa600c46d3807f039e077404b8b5f028e124c6a980311b4e151c03f81cf03ba150404b8c2116b605045aa41478926354c0188da70a8e01fc0e781dd0a82267404bc147012e269a0a3cc21028e286406e8b1d17160d1c5c141478406284c5068203032627920a2c5d5026505060c98b1480ff124c2a38055158d01ee0fb807f00f627bc0c9897c816301040ac8267016102be24f80ae827f076c02d413b827615a2086c10d015504f63bb80690e6504ee2188646826f04dc27d8501171904de5c384f7171104be097874081cb039409b8a470486293209bc2410c1100a600a85470a8600a209ac51104ba095c0c5412982520052027c04f0c4628e2098c7ef00ae2012097c0570ead034e56480d3156904b606d8ac2817b02f448b40c7802a02dc063412b92da25941218978811302246b7412380c20052036c06d002900a60148aff02462dc2094c5c1150104961218b788247091c52940f781da0b92075c015119202f206dc00901b6015c00480f701d60d6c44640f786da0d7c44440eb8012226c02b891281d324fc49a82411291035e004875100ae1dda068cd3304a1031611a802501330054004800d022a082c042825904b6026407582511a66158c2b38060816335943fa4099804a0054006825b01ad022e11a824e80cb0f9c032407980021c5a02bc0251caa00540008019001238f402b884d04de0d4c2e485e90d3e31ec4248837069603da02bc229002a04dc13280010012015c220826f01c60d4c73b85c50b8e17240b18403081a16f42e185e904962b4463d869f04721cf441b884904c20acc1cb84310115015e71e80010012213200ac0570012005202bc05700f2015c40c805701621d94210816507ba185460a817701320092058c0b100d2012c09140b180ae206203cc12300d2206202bc0010012049402b80c5004a03a43988331044e02c4068827d00f22072074c16b000203a4199879080af0094000812900ae207a094c12504e2009400084310452301c13e881b193a17241f985a70f2104961f3860d024721b400087f2822f280c4da82451435043e5278b45048a2d8a086cd19078a0014217808681d703ac0a74107826618ac2e94105801a29ea081c0a30175027604e8aec815f132c073400b801602ba028c00b00a1017e005805e81ff002c28f40f98016116a05ac00b016903de0058df081e3002c5f340bb801602ea077c00b0bad03b6005894e81cf) (ReplayFast.packedGroup 6 0x151c03f80050172021400e8c01078a00d400c800f000603c405f81270a9202d468c801b1906096464e805f0259007612d807f0041003e007807f000a151c2a480b9072e096c002801504be007416c82510831003e00d8010801300140078009005e386465a402f805e096c1288026805f002400780251842096400c80050192327465a848f016e0002004c00f098e0022013c04b0029002612d8015004e012c013800f000a15342188d870011009e013800f004a00bc003800500762aca017c00f004a096c00280150076043c0ea824e80570014068855c804f003c6c38023800a2742004c10b184200145bb8185002a002408980e2801f096c0074021800a048a00fc00516e500460028aca801f0014036400d82520016002802480030054004800100ce015c017804102b202c415b869e8003000401080930199001e0ea82f8800b009c00f80070a8600dc006800503fe0be40078011027e0152008c02304a20042007c0050a86007c0138037008a07fc085863900f100162a08007004e00dc006825b0056005400280e5040600e2002c045006e009c0038541002a30841db8005019e1434000800e800b150c0038027006e003400f8005008e0124079404780d6016a022c587003d00de00f8587008a096c00f8541000a0054026804f006e30846cf8207046a035c12a804702610136022825b003e150400a823505f2093c0694037808a007c12c80090416159c5a98562804f1514003802b004e003400f85430a82006400a825904be00dc49f8941009e034c2b4801d017e16bc0818a77049e00146a880da806f001c006825f04b202142a28027003e150c2a08019000a30845f280371b0e02ec2d780a5009a0f140288007001a007c2a1800506aa086c07d8c6b03b604b2028c0bf128e13fc4a9404d806e2f9404280a51b0e097c00a804900a2013407d80bf12b22524122893480a3252c49b824512b5013600a81db00972ad404d8a328093086c1aa401f800e150400a801f009200340428d191196013a024c007004f096c006401f800e007c013823703aa367c006803f84120cc404a804a804f007c11b802b000e150400a800d04b6034c0e882590b31007e2a181ff004e00142a08543000e00fc61082f9037627244e28055027e073c4bd801f137101160068006804f00142a08543000e00fc02c82f9037630841018aab154e009c02a813f039e263404b8a84807f00fc1018015001a096c03b8ab1048a2a8201fc00d002a096c4e789bf048a26a201cc01513ba04e44d5824504b6275a015c5410a86001c10280390056068c03e402b83f600ac10081a3002a00fc0428d190132039201fc1fb03460054062809c8073001c10081fb002a068c2a185410056062404580d28057096c2d64023840e023200bc33d0102163a003c0070a8615142a0801515c2255c4aa8a7b048e090c51b8ab904b6155c0438101002630041d48e20802704040408bf2800f150c2a28541000a0054610800703762b64570895712aa2b5456381d503b6073c4ca8a8b002600dc00b80d501520bf41cd4017808a0b2c011857900b9004e4ca89cb0026005a00fc023012d005e165801f0a4205142bd40078a86001400b800715b1005e5f2805b01aa08dc009caad139603744ca4007800e06b422e8be500b60be461085430a8200540838013007e0d1c545804d18ba00e403d802b0396085c00b812e8073150c545820705f2150c00a8541184200fc5f281070a8a00e4004804900a2000404f811b0179012617c854300910146570811d157100fe5c08a61048a2db2009c9a5130e09144cf400f80ae1e3408c8158800b009400485450ace36ec2a1803f001e0244002801904b6097412b808305a2004c24f858908fe078c0e980e70196014c0a0823d01f20d12009c0190ac60414295852d1bda050407f8012807f003c002800900ca00fc2a18567004a020c05780f6809701a400a403f801e09440048dbb0ace150c0078091000a00fc0a9815502a2093c0f1804b097211ac25083c50282031c079404b801e00fc12781d303c605440a985450a8212a403780510096020462682db0ba10146085801900a202cc060406f821600242b3800100ae0ce4037405182d20e9c08f805080df002403a802f189a03641ff87f8807f00242a088a90ace12a40508009007e2124037882a812703ac0b280de80cf005400480931055012e025806680cb150400485150acd003e2a080ed05a2003c0328b9104b6119c2a18091000a36ec25c80e1034e05040808e21027501960488064801f02444a885450a8603b40028009004a096c00782370ace079427684b901ea08f40778557021a055a07acb9100c903be03280e10a7103b62a08091022903861fd83f3024d0366017836701c101a60a5805700d1024e646882c81230094002801501ea156c16f864300fe150c260825b0122024c101857e8127024c4d840d780020edc06b80cc80cb036400a40058912121c00484a9000a09442b3854501020194050c01501422e5430b85e91cc102860048015016620b434f863d0b9e0d4c0124065807e2124415806500df0ce40504005890e122c230800517220452002c48b002a121c160825b000a12140078024800b1224243848509161184076810501de12dc19f854501022e4411a8005001201bc68c82a080df)) (q (ReplayFast.packedGroup 4 0x25841c4400b8b02151c0064009800a00540048013083500060028015086600040118581062e151c005802904ba0024190801381d225da005c00100460c7c2a38581003e028c2198005002a0f14009801702560c82000c003000a00040058a0900862cca005c001005e022c00f40018006001400580010a8e00b2000c005086637dc0ea8c210a9a136426b8e19076e009c12b8005003e0064000400b803e001400c801b00fe007426c84d71c32094c00782570003002c2c38000801f000c002800f0029007e00f8003000a0084012801f00060014061823703aa2b2a00fc0350062007c0088005002a257c4b080371a66055c0e38061026a144412b83db00560fd40008024806f00144b0810c806b00c400f80050c0a02ac65a831f0192366c0064031800a124c2c08cb50155007e00282511595004600f801080470014001802c803f093c00f8e65000600140f08a9f15662a040f98024803f007c011402f8006001401e8024803f007c0478003000a00860388024803f00c40478d9f004a00766a5801b80061682007c111022e07d4087400380060092004c005002a25e405382471279000e004825904b6000c103800f0036018c00a401b8036007c0028b1b04922daa007c0031b4e075411a81d7092600fa001c0090a8e002403f81ff0012) (q (ReplayFast.packedGroup 2 0x386403840078066001c00d4009800600140398a091666386402140018046007c000800b001a097400785470a96004400482351b39004600084c509b6002c001800500e1003e0088003000a02b449980fd01e60ecc1a08088801b002c00280150046152c2a380291bee003c0ea804a8017008c00080050016) (ReplayFast.packedGroup 0 0x4a000400580090002002c0018005000e00040058003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20001 : (runProg 6 (evenMask 217) (s20001,get4 s20001 0) p20001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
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
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h93 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u126 (R u94 (R u93 Z1549 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1552 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1554 93) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s20001 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5072 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z6988,Z1108,Z1108⟩,(R u45 Z2300 45),Z3710⟩,⟨⟨(R u65 Z221 65),(R Z5271 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2530 49),Z4104⟩,⟨⟨(R u1 Z414 1),(R Z5754 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1956,(R Z7447 u28 28),Z1956,Z1956⟩,(R u56 Z2856 56),(R Z4587 u96 96)⟩,⟨⟨(R Z747 u16 16),Z6727,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2086,Z7828,Z2086,Z2086⟩,Z3384,Z4877⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5122 u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1197 87),(R (R Z7056 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u45 Z2333 45),Z3767⟩,⟨⟨Z277,Z5302,Z277,Z277⟩,⟨Z1775,(R (R Z7332 u16 16) u80 80),Z1775,Z1775⟩,(R u113 Z2603 113),(R Z4168 u78 78)⟩,⟨⟨Z500,Z5795,Z500,Z500⟩,⟨Z1989,Z7571,Z1989,Z1989⟩,(R u60 Z2962 60),Z4742⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6843 u28 28),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2175,Z3460,Z4921⟩⟩,⟨⟨⟨Z87,(R Z5171 u78 78),Z87,Z87⟩,⟨Z1315,(R Z7201 u64 64),Z1315,Z1315⟩,(R u109 (R u107 Z2420 107) 109),Z3868⟩,⟨⟨(R u87 Z332 87),(R (R (R Z5433 u86 86) u90 90) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1837,(R (R (R Z7355 u16 16) u28 28) u80 80),Z1837,Z1837⟩,(R u49 Z2688 49),Z4228⟩,⟨⟨(R u107 Z556 107),(R (R Z6236 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2026,Z7639,Z2026,Z2026⟩,(R u126 (R u94 Z3197 94) 126),Z4768⟩,⟨⟨Z995,(R (R (R Z6922 u16 16) u28 28) u80 80),Z995,Z995⟩,(R (R u43 Z2225 43) u59 59),Z3578,(R Z4959 u86 86)⟩⟩,⟨⟨⟨Z173,(R Z5213 u86 86),Z173,Z173⟩,⟨(R (R u93 Z1518 93) u125 125),Z7274,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,(R u113 Z2508 113),Z4032⟩,⟨⟨(R Z377 u16 16),(R Z5494 u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1884,(R (R Z7393 u16 16) u80 80),Z1884,Z1884⟩,(R u56 Z2790 56),(R Z4555 u96 96)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z2058,(R Z7686 u64 64),Z2058,Z2058⟩,Z3262,(R Z4807 u86 86)⟩,⟨⟨Z1032,Z6946,Z1032,Z1032⟩,(R u60 (R u43 Z2245 43) 60),Z3654,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5083 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1177 87),(R (R Z7000 u28 28) u64 64),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u45 Z2308 45),Z3719⟩,⟨⟨(R u65 Z233 65),Z5278,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1731,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1731,Z1731⟩,(R u113 Z2551 113),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R u65 Z446 65),(R Z5761 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1966,(R (R Z7452 u28 28) u64 64),Z1966,Z1966⟩,(R (R u56 Z2865 56) u64 64),Z4632⟩,⟨⟨(R Z772 u80 80),(R (R Z6764 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z2096 u120 120),(R Z7841 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3418,Z4889⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5150 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u56 Z1216 56),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u109 Z2356 109),Z3829⟩,⟨⟨(R Z296 u86 86),(R Z5321 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1784,(R (R Z7337 u16 16) u80 80),Z1784,Z1784⟩,Z2628,(R Z4172 u78 78)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5827,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1993,(R Z7578 u28 28),Z1993,Z1993⟩,(R (R Z2996 u90 90) u124 124),Z4746⟩,⟨⟨Z907,(R (R Z6901 u16 16) u80 80),Z907,Z907⟩,Z2196,Z3465,Z4928⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5178 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1371 27),(R Z7228 u28 28),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2457 u16 16),Z3882⟩,⟨⟨(R u87 Z336 87),(R (R Z5465 u86 86) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1850,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1850,Z1850⟩,(R u113 Z2719 113),Z4236⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z6250 u16 16) u80 80),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z2044,(R Z7648 u28 28),Z2044,Z2044⟩,(R u126 (R u94 Z3203 94) 126),Z4775⟩,⟨⟨Z1005,(R (R Z6927 u16 16) u80 80),Z1005,Z1005⟩,(R u107 Z2229 107),Z3616,(R (R Z4981 u90 90) u96 96)⟩⟩,⟨⟨⟨Z180,(R Z5217 u86 86),Z180,Z180⟩,⟨Z1582,(R (R Z7293 u16 16) u80 80),Z1582,Z1582⟩,(R u113 Z2513 113),Z4056⟩,⟨⟨Z382,(R (R Z5611 u90 90) u96 96),Z382,Z382⟩,⟨Z1888,(R Z7410 u64 64),Z1888,Z1888⟩,(R u87 Z2828 87),(R Z4562 u96 96)⟩,⟨⟨(R u109 Z659 109),(R Z6490 u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2064,(R Z7695 u28 28),Z2064,Z2064⟩,Z3317,(R Z4831 u90 90)⟩,⟨⟨Z1036,Z6960,Z1036,Z1036⟩,(R u43 Z2249 43),Z3672,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5095 u78 78) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1181 87),Z7027,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u45 Z2312 45),Z3756⟩,⟨⟨Z249,Z5285,Z249,Z249⟩,⟨Z1754,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1754,Z1754⟩,(R u113 Z2556 113),(R (R Z4151 u78 78) u96 96)⟩,⟨⟨Z469,(R Z5768 u96 96),Z469,Z469⟩,⟨Z1970,Z7489,Z1970,Z1970⟩,(R u113 Z2928 113),Z4674⟩,⟨⟨Z776,(R (R Z6773 u16 16) u80 80),Z776,Z776⟩,(R u45 (R u43 Z2103 43) 45),Z3436,(R (R Z4908 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5157 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1220 56),(R (R Z7177 u16 16) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u126 (R u109 Z2361 109) 126),Z3858⟩,⟨⟨Z300,(R Z5344 u90 90),Z300,Z300⟩,⟨(R u43 Z1801 43),(R (R Z7341 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u60 (R u56 Z2646 56) 60),(R Z4202 u90 90)⟩,⟨⟨(R u43 Z519 43),(R Z6098 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z2003,(R Z7595 u28 28),Z2003,Z2003⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z6907 u28 28),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,Z2203,Z3498,Z4932⟩⟩,⟨⟨⟨Z139,(R Z5195 u90 90),Z139,Z139⟩,⟨(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124),(R Z7238 u28 28),(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124)⟩,Z2482,Z3886⟩,⟨⟨(R u87 Z346 87),(R (R Z5472 u86 86) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1861,(R (R Z7377 u16 16) u80 80),Z1861,Z1861⟩,(R u56 Z2737 56),(R (R Z4331 u86 86) u96 96)⟩,⟨⟨Z594,(R (R (R Z6256 u16 16) u28 28) u80 80),Z594,Z594⟩,⟨Z2049,(R Z7666 u64 64),Z2049,Z2049⟩,(R (R Z3232 u59 59) u64 64),Z4779⟩,⟨⟨Z1020,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1020,Z1020⟩,(R u107 Z2234 107),Z3620,(R Z5013 u96 96)⟩⟩,⟨⟨⟨Z187,(R Z5239 u90 90),Z187,Z187⟩,⟨(R u93 Z1614 93),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2518 113),(R Z4064 u86 86)⟩,⟨⟨Z398,(R Z5619 u90 90),Z398,Z398⟩,⟨(R u45 Z1899 45),(R Z7422 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2834 u120 120),(R Z4567 u96 96)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z6685 u64 64),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u56 Z2068 56),(R Z7732 u64 64),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3327,(R Z4860 u96 96)⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z6967,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u107 Z2269 107),Z3680,(R (R Z5058 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1188 87),(R Z7033 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u109 Z2326 109),Z3761⟩,⟨⟨Z261,Z5292,Z261,Z261⟩,⟨Z1770,(R (R Z7328 u16 16) u80 80),Z1770,Z1770⟩,(R u49 Z2579 49),(R Z4156 u78 78)⟩,⟨⟨Z475,(R Z5778 u96 96),Z475,Z475⟩,⟨Z1982,(R Z7527 u28 28),Z1982,Z1982⟩,(R u60 Z2949 60),Z4734⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6808 u28 28),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u107 Z2139 107) 109),Z3452,(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5164 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R (R Z7186 u16 16) u80 80),Z1254,Z1254⟩,(R u45 (R u43 Z2394 43) 45),Z3862⟩,⟨⟨(R Z323 u23 23),(R Z5376 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z7349 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2675 u120 120) u124 124),Z4218⟩,⟨⟨(R u107 Z542 107),(R Z6194 u28 28),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z2020,Z7628,Z2020,Z2020⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4761 u78 78)⟩,⟨⟨(R Z986 u91 91),(R (R Z6918 u16 16) u80 80),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u43 Z2212 43),Z3517,(R (R Z4953 u86 86) u90 90)⟩⟩,⟨⟨⟨Z161,Z5203,Z161,Z161⟩,⟨(R u94 (R u93 Z1494 93) 94),(R Z7252 u28 28),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,(R Z2486 u80 80),Z3984⟩,⟨⟨Z357,(R Z5481 u86 86),Z357,Z357⟩,⟨Z1866,(R (R Z7388 u16 16) u80 80),Z1866,Z1866⟩,(R u126 Z2777 126),(R Z4444 u90 90)⟩,⟨⟨(R Z613 u80 80),(R (R Z6286 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z2053,(R Z7677 u64 64),Z2053,Z2053⟩,Z3246,(R (R Z4803 u86 86) u96 96)⟩,⟨⟨Z1028,(R Z6936 u28 28),Z1028,Z1028⟩,(R u107 Z2240 107),Z3641,(R Z5020 u96 96)⟩⟩,⟨⟨⟨Z192,(R Z5246 u90 90),Z192,Z192⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7302 u16 16) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2525 49),Z4096⟩,⟨⟨(R Z403 u80 80),(R Z5638 u90 90),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u109 Z1931 109),Z7432,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2847 56),(R Z4571 u96 96)⟩,⟨⟨(R Z696 u30 30),(R Z6712 u64 64),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2079,(R Z7757 u28 28),Z2079,Z2079⟩,Z3351,(R Z4867 u96 96)⟩,⟨⟨Z1101,Z6976,Z1101,Z1101⟩,(R u107 Z2275 107),Z3686,(R Z5065 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5073 u78 78) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R Z6991 u64 64),Z1111,Z1111⟩,(R u45 Z2301 45),Z3712⟩,⟨⟨(R u65 Z225 65),(R Z5272 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7307 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z4120⟩,⟨⟨(R u65 Z434 65),(R Z5755 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1962,(R Z7448 u28 28),Z1962,Z1962⟩,(R u56 Z2859 56),(R Z4588 u96 96)⟩,⟨⟨(R Z748 u16 16),(R Z6730 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2088,(R Z7829 u64 64),Z2088,Z2088⟩,Z3392,Z4878⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5126 u78 78) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1201,Z1201⟩,(R u45 Z2334 45),Z3773⟩,⟨⟨Z286,Z5306,Z286,Z286⟩,⟨Z1778,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1778,Z1778⟩,(R u113 Z2604 113),(R Z4169 u78 78)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5802,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1990,Z7574,Z1990,Z1990⟩,(R Z2971 u62 62),Z4743⟩,⟨⟨Z883,(R Z6844 u28 28),Z883,Z883⟩,Z2176,Z3462,(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5172 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,Z7223,Z1316,Z1316⟩,(R u109 (R u107 Z2421 107) 109),Z3875⟩,⟨⟨Z333,(R (R Z5437 u86 86) u90 90),Z333,Z333⟩,⟨Z1838,(R (R (R Z7356 u16 16) u28 28) u80 80),Z1838,Z1838⟩,(R u113 Z2708 113),Z4230⟩,⟨⟨Z565,(R (R Z6242 u16 16) u80 80),Z565,Z565⟩,⟨Z2032,Z7641,Z2032,Z2032⟩,(R u126 (R u94 Z3199 94) 126),(R Z4769 u86 86)⟩,⟨⟨Z999,(R (R Z6924 u16 16) u80 80),Z999,Z999⟩,(R u107 Z2226 107),Z3613,(R Z4960 u86 86)⟩⟩,⟨⟨⟨Z175,(R Z5214 u86 86),Z175,Z175⟩,⟨Z1572,(R Z7286 u64 64),Z1572,Z1572⟩,(R u113 Z2509 113),Z4048⟩,⟨⟨(R Z378 u16 16),(R (R Z5608 u90 90) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1885,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1885,Z1885⟩,(R u56 Z2793 56),(R Z4556 u96 96)⟩,⟨⟨Z618,(R Z6346 u64 64),Z618,Z618⟩,⟨(R u56 Z2059 56),(R Z7687 u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z3263 u125 125),(R Z4812 u86 86)⟩,⟨⟨Z1033,Z6955,Z1033,Z1033⟩,(R u43 Z2246 43),Z3656,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5092 u78 78) u86 86) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1178 87),Z7018,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 Z2309 45),Z3722⟩,⟨⟨(R u65 Z239 65),Z5279,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1742,(R (R Z7316 u16 16) u80 80),Z1742,Z1742⟩,(R u113 Z2552 113),(R (R Z4132 u78 78) u86 86)⟩,⟨⟨Z459,(R Z5762 u96 96),Z459,Z459⟩,⟨Z1967,(R Z7482 u64 64),Z1967,Z1967⟩,(R (R u56 Z2866 56) u64 64),Z4648⟩,⟨⟨(R Z773 u80 80),(R (R Z6766 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z2099 u120 120),(R Z7845 u64 64),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3432,Z4893⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5151 u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1217 56),(R (R Z7173 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 Z2357 109),Z3830⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5322 u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u43 Z1789 43),(R (R Z7338 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 (R u56 Z2633 56) 60),(R Z4186 u78 78)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5831,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1994,Z7584,Z1994,Z1994⟩,(R u107 Z3037 107),Z4750⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z6902,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z2199,Z3467,Z4929⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5182 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z7234,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,(R (R Z2458 u16 16) u64 64),Z3883⟩,⟨⟨(R u87 Z340 87),(R (R Z5466 u86 86) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1853,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z1853,Z1853⟩,(R u113 Z2720 113),Z4252⟩,⟨⟨(R Z589 u28 28),(R (R Z6252 u16 16) u80 80),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2046,(R Z7650 u28 28),Z2046,Z2046⟩,(R u126 (R u94 Z3204 94) 126),Z4776⟩,⟨⟨Z1008,(R (R Z6928 u16 16) u80 80),Z1008,Z1008⟩,(R u107 Z2230 107),Z3617,(R Z4983 u90 90)⟩⟩,⟨⟨⟨Z184,(R Z5221 u86 86),Z184,Z184⟩,⟨(R u27 Z1591 27),(R (R Z7294 u16 16) u80 80),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2514 113),(R Z4061 u86 86)⟩,⟨⟨Z391,(R (R Z5612 u90 90) u96 96),Z391,Z391⟩,⟨Z1889,Z7411,Z1889,Z1889⟩,Z2830,(R Z4564 u96 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6492 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u56 Z2065 56),(R (R Z7696 u28 28) u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3319,(R Z4832 u90 90)⟩,⟨⟨Z1040,(R Z6961 u28 28),Z1040,Z1040⟩,(R u60 (R u43 Z2250 43) 60),Z3674,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5096 u78 78) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1183 87),(R Z7030 u64 64),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2315 109),Z3758⟩,⟨⟨Z251,Z5286,Z251,Z251⟩,⟨Z1755,(R (R Z7325 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2557 113),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z470,(R Z5769 u96 96),Z470,Z470⟩,⟨Z1973,Z7497,Z1973,Z1973⟩,(R u113 Z2934 113),Z4676⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6774 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 (R u43 Z2114 43) 45),Z3437,(R (R Z4911 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5158 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1221 56),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u126 (R u109 Z2363 109) 126),Z3859⟩,⟨⟨Z309,(R Z5346 u90 90),Z309,Z309⟩,⟨(R u43 Z1802 43),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u60 Z2648 60),(R Z4204 u90 90)⟩,⟨⟨(R u43 Z521 43),(R Z6100 u64 64),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z2015,(R (R Z7596 u28 28) u64 64),Z2015,Z2015⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨Z936,Z6913,Z936,Z936⟩,Z2204,Z3500,Z4936⟩⟩,⟨⟨⟨Z141,(R Z5198 u96 96),Z141,Z141⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R Z7247 u64 64),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,(R Z2483 u80 80),(R Z3978 u78 78)⟩,⟨⟨Z348,(R Z5473 u86 86),Z348,Z348⟩,⟨Z1862,(R (R Z7378 u16 16) u80 80),Z1862,Z1862⟩,(R u56 Z2746 56),(R Z4348 u86 86)⟩,⟨⟨Z605,(R (R Z6276 u16 16) u80 80),Z605,Z605⟩,⟨Z2050,Z7669,Z2050,Z2050⟩,(R (R Z3234 u59 59) u64 64),Z4783⟩,⟨⟨Z1024,Z6933,Z1024,Z1024⟩,(R u107 Z2237 107),Z3632,(R Z5014 u96 96)⟩⟩,⟨⟨⟨Z188,(R Z5240 u90 90),Z188,Z188⟩,⟨(R u87 Z1618 87),(R (R Z7299 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2520 113),(R Z4082 u96 96)⟩,⟨⟨(R Z400 u80 80),(R Z5620 u90 90),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u109 Z1918 109),Z7423,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2841 56),(R Z4568 u96 96)⟩,⟨⟨(R Z693 u16 16),(R Z6687 u64 64),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u56 Z2069 56),(R (R Z7747 u28 28) u64 64),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3335,(R Z4861 u96 96)⟩,⟨⟨Z1096,Z6969,Z1096,Z1096⟩,(R u107 Z2270 107),Z3682,(R (R Z5060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5118 u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1190 87),(R Z7036 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R (R u109 Z2328 109) u125 125),Z3762⟩,⟨⟨Z262,Z5293,Z262,Z262⟩,⟨Z1771,(R (R Z7329 u16 16) u80 80),Z1771,Z1771⟩,(R u49 Z2588 49),(R Z4160 u78 78)⟩,⟨⟨Z478,(R Z5782 u96 96),Z478,Z478⟩,⟨Z1984,(R (R Z7530 u28 28) u64 64),Z1984,Z1984⟩,(R u60 Z2950 60),(R Z4736 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6814,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u107 Z2140 107) 109),Z3454,(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5165 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1279 u29 29),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u45 (R u43 Z2395 43) 45),Z3863⟩,⟨⟨Z328,(R Z5377 u96 96),Z328,Z328⟩,⟨(R u107 Z1819 107),(R (R Z7351 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2676 u120 120) u124 124),Z4220⟩,⟨⟨(R u107 Z545 107),(R Z6230 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z2021,(R Z7629 u64 64),Z2021,Z2021⟩,(R u45 Z3117 45),(R Z4762 u78 78)⟩,⟨⟨Z989,(R (R Z6919 u16 16) u80 80),Z989,Z989⟩,(R u43 Z2214 43),Z3555,(R (R Z4956 u86 86) u96 96)⟩⟩,⟨⟨⟨Z162,Z5207,Z162,Z162⟩,⟨(R u94 (R u93 Z1497 93) 94),(R Z7253 u28 28),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,(R u49 Z2505 49),(R Z4010 u96 96)⟩,⟨⟨Z360,(R Z5482 u86 86),Z360,Z360⟩,⟨Z1875,(R (R Z7389 u16 16) u80 80),Z1875,Z1875⟩,(R (R Z2783 u86 86) u120 120),(R Z4465 u90 90)⟩,⟨⟨(R Z614 u80 80),(R (R Z6288 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u56 Z2055 56),(R Z7681 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z3258 u125 125),(R Z4804 u86 86)⟩,⟨⟨Z1029,Z6942,Z1029,Z1029⟩,(R u107 Z2241 107),Z3649,Z5021⟩⟩,⟨⟨⟨Z193,(R Z5268 u96 96),Z193,Z193⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7303 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2526 49),Z4098⟩,⟨⟨(R Z404 u80 80),(R Z5642 u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1939,(R Z7433 u64 64),Z1939,Z1939⟩,(R u56 Z2850 56),(R Z4572 u96 96)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z6715 u16 16) u80 80),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2080,(R (R Z7762 u28 28) u64 64),Z2080,Z2080⟩,Z3352,Z4868⟩,⟨⟨Z1102,Z6978,Z1102,Z1102⟩,(R u107 Z2277 107),Z3688,(R Z5066 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5078 u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z6997 u28 28),Z1114,Z1114⟩,(R u45 Z2306 45),Z3716⟩,⟨⟨(R u65 Z226 65),(R Z5276 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7308 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2549 113),(R Z4122 u78 78)⟩,⟨⟨(R u65 Z437 65),(R Z5756 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1964,(R Z7449 u28 28),Z1964,Z1964⟩,(R (R u56 Z2861 56) u64 64),Z4592⟩,⟨⟨(R Z749 u16 16),(R (R Z6732 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2090,(R Z7836 u64 64),Z2090,Z2090⟩,Z3395,Z4882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5148 u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 Z1214 56),(R (R Z7060 u16 16) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u45 Z2336 45),Z3826⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5317 u86 86) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1780,(R (R Z7335 u16 16) u80 80),Z1780,Z1780⟩,(R u113 Z2605 113),(R Z4170 u78 78)⟩,⟨⟨(R Z507 u78 78),Z5817,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1991,Z7576,Z1991,Z1991⟩,(R u126 Z2978 126),Z4744⟩,⟨⟨Z894,Z6879,Z894,Z894⟩,Z2177,Z3463,(R Z4924 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5173 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R Z7226 u64 64),Z1317,Z1317⟩,Z2435,Z3880⟩,⟨⟨(R u87 Z334 87),(R (R Z5438 u86 86) u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1840,(R (R (R Z7357 u16 16) u28 28) u80 80),Z1840,Z1840⟩,(R u113 Z2713 113),Z4232⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z6244 u16 16) u80 80),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z2038,(R Z7642 u64 64),Z2038,Z2038⟩,(R u126 (R u94 Z3200 94) 126),(R Z4771 u90 90)⟩,⟨⟨Z1001,(R (R Z6925 u16 16) u80 80),Z1001,Z1001⟩,(R u107 Z2227 107),Z3614,(R Z4961 u86 86)⟩⟩,⟨⟨⟨Z176,(R Z5215 u86 86),Z176,Z176⟩,⟨(R u27 Z1578 27),(R Z7289 u64 64),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2510 113),(R Z4050 u78 78)⟩,⟨⟨(R Z379 u16 16),(R (R Z5609 u90 90) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1886,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1886,Z1886⟩,(R u56 Z2795 56),(R Z4558 u96 96)⟩,⟨⟨(R u45 Z622 45),(R Z6348 u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u56 Z2061 56),(R Z7691 u28 28),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u126 Z3293 126),(R (R Z4828 u90 90) u96 96)⟩,⟨⟨Z1034,(R Z6958 u64 64),Z1034,Z1034⟩,(R u43 Z2247 43),Z3660,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5093 u78 78) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1179 87),(R Z7021 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u45 Z2310 45),Z3724⟩,⟨⟨Z244,Z5280,Z244,Z244⟩,⟨Z1743,(R (R Z7320 u16 16) u80 80),Z1743,Z1743⟩,(R u113 Z2554 113),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨Z460,(R Z5763 u96 96),Z460,Z460⟩,⟨Z1968,(R Z7485 u64 64),Z1968,Z1968⟩,Z2893,Z4652⟩,⟨⟨(R Z774 u80 80),(R (R Z6767 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z2100 u120 120),(R Z7850 u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3433,(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5152 u78 78) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1218,(R (R Z7175 u16 16) u80 80),Z1218,Z1218⟩,(R u126 (R u109 Z2358 109) 126),Z3831⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5326 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u43 Z1792 43),(R (R Z7339 u16 16) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u60 (R u56 Z2639 56) 60),(R Z4188 u78 78)⟩,⟨⟨Z512,Z5838,Z512,Z512⟩,⟨Z1995,(R Z7587 u64 64),Z1995,Z1995⟩,(R u107 Z3042 107),(R Z4751 u78 78)⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z6904,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,Z2201,Z3488,Z4930⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5186 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z7236,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,(R (R Z2459 u16 16) u64 64),Z3884⟩,⟨⟨(R u87 Z343 87),(R (R Z5467 u86 86) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1858,(R (R Z7371 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2726 113),Z4284⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z6254 u16 16) u28 28) u80 80),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2047,(R (R Z7651 u28 28) u64 64),Z2047,Z2047⟩,(R u126 (R Z3205 u125 125) 126),Z4777⟩,⟨⟨Z1016,(R (R Z6929 u16 16) u80 80),Z1016,Z1016⟩,(R u107 Z2232 107),Z3618,(R Z4990 u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z5237 u90 90) u96 96),Z185,Z185⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z7295 u16 16) u80 80),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2515 113),(R Z4062 u86 86)⟩,⟨⟨Z392,(R (R Z5616 u90 90) u96 96),Z392,Z392⟩,⟨Z1890,(R Z7413 u28 28),Z1890,Z1890⟩,(R u87 Z2831 87),(R Z4565 u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6532 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u56 Z2066 56),Z7714,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3325,(R Z4837 u90 90)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z6964,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u43 Z2251 43),Z3675,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5097 u78 78) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1184 87),Z7031,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 Z2317 109),Z3759⟩,⟨⟨Z256,Z5287,Z256,Z256⟩,⟨Z1768,(R (R Z7326 u16 16) u80 80),Z1768,Z1768⟩,(R u113 Z2558 113),(R Z4153 u78 78)⟩,⟨⟨Z471,(R Z5773 u96 96),Z471,Z471⟩,⟨Z1976,(R Z7511 u64 64),Z1976,Z1976⟩,(R Z2942 u125 125),Z4692⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6775 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 (R u43 Z2115 43) 45),Z3439,(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5159 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1233 87),(R (R Z7182 u16 16) u80 80),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3860⟩,⟨⟨Z315,(R Z5347 u90 90),Z315,Z315⟩,⟨Z1807,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1807,Z1807⟩,Z2664,(R Z4214 u96 96)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z6170 u16 16) u80 80),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z2017,Z7614,Z2017,Z2017⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z4759 u78 78)⟩,⟨⟨(R Z959 u23 23),(R Z6916 u64 64),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2205,Z3505,(R Z4937 u86 86)⟩⟩,⟨⟨⟨Z158,Z5199,Z158,Z158⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R Z7250 u28 28),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,(R Z2484 u80 80),(R Z3980 u78 78)⟩,⟨⟨Z353,(R Z5474 u86 86),Z353,Z353⟩,⟨Z1863,(R (R Z7379 u16 16) u80 80),Z1863,Z1863⟩,(R u56 Z2750 56),(R Z4352 u86 86)⟩,⟨⟨Z607,(R (R Z6278 u16 16) u80 80),Z607,Z607⟩,⟨Z2051,(R Z7672 u64 64),Z2051,Z2051⟩,(R (R Z3236 u59 59) u64 64),(R Z4784 u86 86)⟩,⟨⟨Z1026,Z6934,Z1026,Z1026⟩,(R u107 Z2238 107),Z3633,(R Z5015 u96 96)⟩⟩,⟨⟨⟨Z189,(R Z5241 u90 90),Z189,Z189⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z7300 u16 16) u80 80),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2521 113),(R Z4084 u96 96)⟩,⟨⟨(R Z401 u80 80),(R Z5624 u90 90),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u109 Z1924 109),(R Z7424 u28 28),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2843 56),(R Z4569 u96 96)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z6700 u64 64),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2076,(R Z7750 u28 28),Z2076,Z2076⟩,Z3337,(R Z4862 u96 96)⟩,⟨⟨Z1098,(R Z6970 u64 64),Z1098,Z1098⟩,(R u107 Z2272 107),Z3683,(R (R Z5063 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5120 u78 78) u90 90),Z35,Z35⟩,⟨(R u87 Z1194 87),(R (R Z7053 u16 16) u80 80),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2330 45),Z3763⟩,⟨⟨Z263,Z5297,Z263,Z263⟩,⟨Z1772,(R (R Z7330 u16 16) u80 80),Z1772,Z1772⟩,(R u49 Z2591 49),(R Z4164 u78 78)⟩,⟨⟨Z484,Z5790,Z484,Z484⟩,⟨Z1987,(R Z7563 u64 64),Z1987,Z1987⟩,(R u60 Z2960 60),(R Z4738 u90 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6828 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 (R u107 Z2141 107) 109),Z3455,(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5166 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),Z7190,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 (R u107 Z2409 107) 109),Z3864⟩,⟨⟨(R u87 Z329 87),Z5403,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u107 Z1828 107),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2679 u120 120) u124 124),Z4222⟩,⟨⟨(R u107 Z547 107),(R Z6232 u64 64),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z2022,(R Z7632 u64 64),Z2022,Z2022⟩,(R u45 Z3119 45),(R Z4763 u78 78)⟩,⟨⟨Z992,(R (R Z6920 u16 16) u80 80),Z992,Z992⟩,(R u43 Z2216 43),Z3572,(R Z4957 u86 86)⟩⟩,⟨⟨⟨Z164,(R (R Z5209 u86 86) u90 90),Z164,Z164⟩,⟨(R u94 (R u93 Z1498 93) 94),(R Z7255 u28 28),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,(R u113 Z2506 113),(R Z4012 u96 96)⟩,⟨⟨Z365,(R Z5487 u86 86),Z365,Z365⟩,⟨Z1876,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1876,Z1876⟩,Z2787,(R Z4553 u96 96)⟩,⟨⟨Z615,(R (R (R Z6289 u16 16) u64 64) u80 80),Z615,Z615⟩,⟨Z2056,Z7683,Z2056,Z2056⟩,(R Z3260 u125 125),(R Z4805 u86 86)⟩,⟨⟨Z1030,Z6944,Z1030,Z1030⟩,Z2242,Z3651,Z5022⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5269 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z7304 u16 16) u80 80),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2528 49),Z4100⟩,⟨⟨(R Z405 u80 80),(R Z5646 u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1943,(R Z7434 u28 28),Z1943,Z1943⟩,(R u56 Z2852 56),(R Z4585 u96 96)⟩,⟨⟨Z724,Z6718,Z724,Z724⟩,⟨Z2082,(R Z7764 u28 28),Z2082,Z2082⟩,Z3357,Z4871⟩,⟨⟨Z1105,(R Z6981 u64 64),Z1105,Z1105⟩,(R u45 Z2298 45),Z3707,(R Z5067 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5080 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1175 87),(R Z6999 u28 28),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 Z2307 45),Z3718⟩,⟨⟨(R u65 Z227 65),Z5277,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7309 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2550 113),(R Z4124 u78 78)⟩,⟨⟨(R u65 Z440 65),(R Z5760 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1965,(R Z7451 u28 28),Z1965,Z1965⟩,(R (R u56 Z2864 56) u64 64),Z4628⟩,⟨⟨Z750,Z6760,Z750,Z750⟩,⟨Z2093,(R Z7839 u64 64),Z2093,Z2093⟩,Z3397,Z4883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5149 u78 78) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1215,(R (R Z7065 u16 16) u80 80),Z1215,Z1215⟩,(R u45 Z2338 45),Z3828⟩,⟨⟨(R Z295 u78 78),(R Z5318 u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1782,(R (R Z7336 u16 16) u80 80),Z1782,Z1782⟩,(R u113 Z2617 113),(R Z4171 u78 78)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5823,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1992,(R Z7577 u64 64),Z1992,Z1992⟩,(R u126 Z2989 126),Z4745⟩,⟨⟨Z906,(R Z6880 u64 64),Z906,Z906⟩,Z2178,Z3464,(R Z4927 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5177 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,Z7227,Z1327,Z1327⟩,(R Z2456 u64 64),Z3881⟩,⟨⟨Z335,(R (R Z5464 u86 86) u96 96),Z335,Z335⟩,⟨Z1849,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1849,Z1849⟩,(R u113 Z2714 113),Z4234⟩,⟨⟨(R Z587 u16 16),(R (R Z6248 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z2043,(R Z7647 u28 28),Z2043,Z2043⟩,(R u126 (R u94 Z3202 94) 126),(R Z4774 u96 96)⟩,⟨⟨Z1002,(R (R Z6926 u16 16) u80 80),Z1002,Z1002⟩,(R u107 Z2228 107),Z3615,(R Z4965 u86 86)⟩⟩,⟨⟨⟨Z178,(R Z5216 u86 86),Z178,Z178⟩,⟨(R u27 Z1579 27),(R Z7292 u64 64),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2512 113),(R Z4052 u78 78)⟩,⟨⟨Z380,(R (R Z5610 u90 90) u96 96),Z380,Z380⟩,⟨Z1887,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1887,Z1887⟩,Z2827,(R Z4560 u96 96)⟩,⟨⟨(R u109 Z657 109),(R Z6448 u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u56 Z2063 56),(R Z7693 u28 28),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z4829 u90 90)⟩,⟨⟨Z1035,Z6959,Z1035,Z1035⟩,(R u60 (R u43 Z2248 43) 60),Z3671,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5094 u78 78) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1180 87),Z7023,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 Z2311 45),Z3735⟩,⟨⟨Z247,Z5284,Z247,Z247⟩,⟨Z1744,(R (R Z7321 u16 16) u80 80),Z1744,Z1744⟩,(R u113 Z2555 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z466,(R Z5767 u96 96),Z466,Z466⟩,⟨Z1969,(R Z7488 u64 64),Z1969,Z1969⟩,(R u49 Z2902 49),Z4656⟩,⟨⟨(R Z775 u80 80),(R (R (R Z6769 u16 16) u28 28) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z2101 u120 120),(R Z7851 u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3434,(R (R Z4906 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5156 u78 78) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1219 56),(R (R Z7176 u16 16) u80 80),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u109 Z2360 109),Z3848⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z5342 u90 90) u96 96),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u43 Z1793 43),(R (R Z7340 u16 16) u80 80),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4196 u86 86)⟩,⟨⟨(R u43 Z516 43),Z5856,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1996,(R Z7593 u28 28),Z1996,Z1996⟩,(R (R Z3047 u91 91) u124 124),(R (R Z4753 u78 78) u86 86)⟩,⟨⟨(R Z932 u86 86),Z6905,(R Z932 u86 86),(R Z932 u86 86)⟩,Z2202,Z3495,Z4931⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5193 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124),(R Z7237 u64 64),(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124)⟩,(R (R Z2460 u16 16) u64 64),Z3885⟩,⟨⟨(R u87 Z345 87),(R (R Z5468 u86 86) u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1859,(R (R Z7374 u16 16) u80 80),Z1859,Z1859⟩,Z2734,(R (R Z4329 u86 86) u96 96)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z6255 u16 16) u28 28) u80 80),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2048,Z7661,Z2048,Z2048⟩,Z3211,Z4778⟩,⟨⟨Z1017,(R (R Z6930 u16 16) u80 80),Z1017,Z1017⟩,(R u107 Z2233 107),Z3619,(R Z5012 u96 96)⟩⟩,⟨⟨⟨Z186,(R Z5238 u90 90),Z186,Z186⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z7296 u16 16) u80 80),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2516 113),(R Z4063 u86 86)⟩,⟨⟨Z395,(R Z5617 u90 90),Z395,Z395⟩,⟨(R u45 Z1892 45),Z7419,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2833 87),(R Z4566 u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6549 u28 28),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2067,(R Z7729 u64 64),Z2067,Z2067⟩,Z3326,(R Z4859 u96 96)⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z6966,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R u60 (R u43 Z2252 43) 60),Z3677,(R Z5057 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5101 u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1186 87),Z7032,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 Z2322 109),Z3760⟩,⟨⟨Z258,Z5291,Z258,Z258⟩,⟨Z1769,(R (R Z7327 u16 16) u80 80),Z1769,Z1769⟩,(R u49 Z2576 49),(R Z4155 u78 78)⟩,⟨⟨Z472,(R Z5774 u96 96),Z472,Z472⟩,⟨Z1979,(R Z7526 u28 28),Z1979,Z1979⟩,Z2946,(R Z4733 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6792 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u107 Z2129 107) 109),Z3451,(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5160 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R Z7184 u16 16) u80 80),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,(R u45 (R u43 Z2393 43) 45),Z3861⟩,⟨⟨Z318,(R Z5373 u96 96),Z318,Z318⟩,⟨(R u107 Z1815 107),(R (R Z7348 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2670,(R Z4216 u96 96)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z6172 u16 16) u80 80),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z2018,Z7623,Z2018,Z2018⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z4760 u78 78)⟩,⟨⟨(R u87 Z968 87),(R (R Z6917 u16 16) u80 80),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2206,Z3506,(R Z4942 u96 96)⟩⟩,⟨⟨⟨Z159,Z5202,Z159,Z159⟩,⟨(R u94 (R u93 Z1493 93) 94),(R Z7251 u28 28),(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,(R Z2485 u80 80),Z3982⟩,⟨⟨Z354,(R Z5480 u86 86),Z354,Z354⟩,⟨Z1864,(R (R Z7383 u16 16) u80 80),Z1864,Z1864⟩,(R u126 Z2768 126),(R (R Z4430 u90 90) u96 96)⟩,⟨⟨(R Z612 u80 80),(R (R Z6280 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u56 Z2052 56),Z7673,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z3237 u59 59),(R Z4789 u96 96)⟩,⟨⟨Z1027,Z6935,Z1027,Z1027⟩,(R u107 Z2239 107),Z3639,(R Z5016 u96 96)⟩⟩,⟨⟨⟨Z190,(R Z5242 u90 90),Z190,Z190⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z7301 u16 16) u80 80),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2524 49),Z4092⟩,⟨⟨Z402,(R Z5631 u90 90),Z402,Z402⟩,⟨(R u109 Z1925 109),Z7430,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2844 56),(R Z4570 u96 96)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6710 u64 64),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2077,(R (R Z7753 u28 28) u64 64),Z2077,Z2077⟩,Z3339,(R Z4863 u96 96)⟩,⟨⟨Z1099,(R Z6972 u28 28),Z1099,Z1099⟩,(R u107 Z2273 107),Z3684,(R Z5064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5121 u78 78) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1195 87),(R (R Z7055 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u45 Z2331 45),Z3764⟩,⟨⟨Z267,Z5298,Z267,Z267⟩,⟨Z1773,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1773,Z1773⟩,(R u113 Z2602 113),(R Z4166 u78 78)⟩,⟨⟨Z489,Z5791,Z489,Z489⟩,⟨Z1988,(R Z7568 u28 28),Z1988,Z1988⟩,(R u60 Z2961 60),(R Z4741 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6835,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2155,Z3456,(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5167 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z7192 u28 28),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u109 (R u107 Z2419 107) 109),Z3866⟩,⟨⟨Z331,Z5411,Z331,Z331⟩,⟨(R u107 Z1830 107),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R (R Z2680 u120 120) u124 124),Z4224⟩,⟨⟨(R u107 Z551 107),(R (R Z6234 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2025,(R Z7633 u28 28),Z2025,Z2025⟩,(R u126 Z3195 126),(R Z4767 u78 78)⟩,⟨⟨Z993,(R (R Z6921 u16 16) u80 80),Z993,Z993⟩,(R u43 Z2223 43),Z3575,(R Z4958 u86 86)⟩⟩,⟨⟨⟨Z172,(R (R Z5212 u86 86) u96 96),Z172,Z172⟩,⟨(R u94 (R u93 Z1500 93) 94),(R (R Z7256 u28 28) u64 64),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,(R u113 Z2507 113),Z4024⟩,⟨⟨Z366,(R Z5493 u86 86),Z366,Z366⟩,⟨Z1877,(R (R Z7392 u16 16) u80 80),Z1877,Z1877⟩,(R u56 Z2789 56),(R Z4554 u96 96)⟩,⟨⟨(R Z616 u80 80),(R (R (R Z6290 u16 16) u64 64) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u56 Z2057 56),(R Z7684 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R Z3261 u125 125),(R Z4806 u86 86)⟩,⟨⟨Z1031,(R Z6945 u64 64),Z1031,Z1031⟩,(R u43 Z2243 43),Z3653,Z5023⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5270 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7305 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z4102⟩,⟨⟨Z406,(R Z5753 u96 96),Z406,Z406⟩,⟨Z1955,(R Z7443 u64 64),Z1955,Z1955⟩,(R u56 Z2853 56),(R Z4586 u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z6721 u28 28),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2084,(R (R Z7765 u28 28) u64 64),Z2084,Z2084⟩,Z3359,Z4875⟩,⟨⟨Z1107,(R Z6982 u28 28),Z1107,Z1107⟩,(R u45 Z2299 45),Z3708,(R Z5068 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20001 ok20001)
