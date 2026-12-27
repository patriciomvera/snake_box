import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s24881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862900447727854010392) (lf 57349) (lf 57349)) (node (lf 16040468651) (lf 7822320309438543102010) (lf 16040468651) (lf 16040468651)) (node (lf 16711950553) (lf 134153572876356) (lf 16711950553) (lf 16711950553)) (lf 1720444884832075838)) (node (node (lf 9597722763) (lf 1008893184392282140) (lf 9597722763) (lf 9597722763)) (node (lf 66524279021593) (lf 78074452492296) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 6789203553321033809962) (lf 7852597349) (lf 7852597349)) (lf 3162443)) (node (node (lf 2080563207) (lf 109961766567966) (lf 2080563207) (lf 2080563207)) (node (lf 46734412128261) (lf 6789167508031340363788) (lf 46734412128261) (lf 46734412128261)) (lf 139104396091627) (lf 3408255)) (node (node (lf 125355399856260) (lf 7822347321140702724136) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 9002812830075578630164) (lf 1712209) (lf 1712209)) (lf 1135043461982863588) (lf 16644595832))) (node (node (node (lf 7158066364012550996100) (lf 113259898847256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780697633505422) (lf 1080969471202000960) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1663131) (lf 6567806592340562624548) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 1171595) (lf 16107044892) (lf 1171595) (lf 1171595)) (node (lf 12550824107) (lf 8560027915313891016712) (lf 12550824107) (lf 12550824107)) (node (lf 16040927463) (lf 8707664940288851722288) (lf 16040927463) (lf 16040927463)) (lf 3539285)) (node (node (lf 101715094446217) (lf 9297996769550045495326) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503777927) (lf 9002812825677532119052) (lf 15503777927) (lf 15503777927)) (lf 16175194343) (lf 1134996726496591896)) (node (node (lf 57727112241161) (lf 136351925076026) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 91270471270436) (lf 16174948559) (lf 16174948559)) (lf 66528306077753) (lf 1135014321366990912))) (node (node (node (lf 13221666949) (lf 7600923333064909127704) (lf 13221666949) (lf 13221666949)) (node (lf 12953460905) (lf 9371900862525073948744) (lf 12953460905) (lf 12953460905)) (node (lf 16980353237) (lf 97867541135396) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 14027202697) (lf 1116998268757737500) (lf 14027202697) (lf 14027202697)) (node (lf 1432213955031851066) (lf 6493920523659648335884) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 108807751488355205487591464) (lf 9002839868166017318962) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539297)) (node (node (lf 10671579275) (lf 1144001175227039774) (lf 10671579275) (lf 10671579275)) (node (lf 7969930299079227113608) (lf 90169885884436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13577312605488242360368) (lf 138551552344092)) (node (node (lf 128104447402121) (lf 131954818023496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098997070629994644) (lf 1359910) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 8523849851) (lf 139651063988300))) (node (node (node (lf 9740205152082650513412) (lf 9150539907251877609496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825508373) (lf 8855446078252865290324) (lf 3825508373) (lf 3825508373)) (node (lf 1925349) (lf 6789194543922755797030) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 46731190542357) (lf 1080980466318344220) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223028280) (lf 134149814779916) (lf 175926223028280) (lf 175926223028280)) (node (lf 9150666052578913616040) (lf 8560226106682844512324) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424633)) (node (node (lf 87421510402190) (lf 109962437656616) (lf 87421510402190) (lf 87421510402190)) (node (lf 100344827939109294114947084) (lf 9002749779680795328532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1126035163149394098) (lf 12483584058)) (node (node (lf 15772115115) (lf 123159530176596) (lf 15772115115) (lf 15772115115)) (node (lf 1777753) (lf 101167015591986) (lf 1777753) (lf 1777753)) (lf 2072701) (lf 1135039060579942512)))) (node (node (node (node (lf 1204357) (lf 7600770210677578252312) (lf 1204357) (lf 1204357)) (node (lf 12819243151) (lf 1144016568389828666) (lf 12819243151) (lf 12819243151)) (node (lf 16711884953) (lf 129757942218856) (lf 16711884953) (lf 16711884953)) (lf 140204511707326)) (node (node (lf 11476787339) (lf 11274616860) (lf 11476787339) (lf 11476787339)) (node (lf 136901614182553) (lf 91268592222216) (lf 136901614182553) (lf 136901614182553)) (node (lf 15906709733) (lf 8707691958588081111082) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 10671546515) (lf 123155906297886) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 8707628891700623392780) (lf 117111478853765) (lf 117111478853765)) (lf 131957302051044) (lf 3539327)) (node (node (lf 15503532199) (lf 9150593959243499175976) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412361) (lf 9002839851673342902292) (lf 53331750412361) (lf 53331750412361)) (lf 1135043461982748884) (lf 17047249022))) (node (node (node (lf 4630585349) (lf 136349643374616) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 7822347334334842257472) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 9002776810074652622884) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 1302671) (lf 864793387331960860) (lf 1302671) (lf 1302671)) (node (lf 9224227823600260169882) (lf 91268592222216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 8707691961886615994416) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 972861642219094152) (lf 7822284265248361283614) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259986953) (lf 101164465455116) (lf 57729259986953) (lf 57729259986953)) (lf 17114718443) (lf 107213658325020)) (node (node (lf 31338833158153) (lf 12885524544) (lf 31338833158153) (lf 31338833158153)) (node (lf 16175079633) (lf 101166076067876) (lf 16175079633) (lf 16175079633)) (lf 13872496543862660726840) (lf 954873085252239432))) (node (node (node (lf 2617319431) (lf 9371810764144247308312) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1117009263874179148) (lf 1466419) (lf 1466419)) (node (lf 1585320401323098192) (lf 101166076067876) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407)) (node (node (lf 114361021612172) (lf 1080973869248479260) (lf 114361021612172) (lf 114361021612172)) (node (lf 12953575583) (lf 9002677717688710758412) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915945) (lf 8707908135768241799218) (lf 136904835915945) (lf 136904835915945)) (lf 3211625)) (node (node (lf 837756402512576650) (lf 9371873817837565493278) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8560262142083443753096) (lf 97866467393556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057856721) (lf 900827138461597726)) (node (node (lf 101716168319113) (lf 14227767372) (lf 101716168319113) (lf 101716168319113)) (node (lf 729111) (lf 107763548586026) (lf 729111) (lf 729111)) (lf 8523833459) (lf 1008922877850550356))) (node (node (node (lf 10268778631) (lf 9150666008041444212760) (lf 10268778631) (lf 10268778631)) (node (lf 1387172460663029780) (lf 9372081013107238862932) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1925351) (lf 8560118003799113007142) (lf 1925351) (lf 1925351)) (lf 3473729)) (node (node (lf 5704425477) (lf 1144037459110920220) (lf 5704425477) (lf 5704425477)) (node (lf 12953575609) (lf 6567779557548658819084) (lf 12953575609) (lf 12953575609)) (node (lf 15906726059) (lf 129755526299716) (lf 15906726059) (lf 15906726059)) (lf 3539321)) (node (node (lf 855771350710796430) (lf 131952670539816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 61028197556239) (lf 6567806583544469602324) (lf 61028197556239) (lf 61028197556239)) (lf 8389599349) (lf 13423370312)) (node (node (lf 3288686605) (lf 139652204838996) (lf 3288686605) (lf 3288686605)) (node (lf 5973385241) (lf 129754318340146) (lf 5973385241) (lf 5973385241)) (lf 1711436585663037532) (lf 711652306021744664)))) (node (node (node (node (lf 1204359) (lf 9150296712871999160344) (lf 1204359) (lf 1204359)) (node (lf 16040419495) (lf 9372026955618059157562) (lf 16040419495) (lf 16040419495)) (node (lf 1007691) (lf 1933420) (lf 1007691) (lf 1007691)) (lf 3227907)) (node (node (lf 1155085) (lf 1134999473395925020) (lf 1155085) (lf 1155085)) (node (lf 136351858360472) (lf 101164197019656) (lf 136351858360472) (lf 136351858360472)) (node (lf 16443613413) (lf 104465013653546) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 31337759285257) (lf 139648580960286) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 6789194529629104635916) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1957999) (lf 837759151089598488)) (node (node (lf 31338833174565) (lf 9298275998224501112872) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418185) (lf 8707745989688981749780) (lf 62127843418185) (lf 62127843418185)) (lf 16712130803) (lf 900827140743299136))) (node (node (node (lf 9463472261) (lf 7600896311467144855576) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 9150666030031676768320) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820749) (lf 7010555471708161441828) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 9597722761) (lf 1008908577555300380) (lf 9597722761) (lf 9597722761)) (node (lf 16913006778) (lf 96766150443016) (lf 16913006778) (lf 16913006778)) (node (lf 1908841) (lf 8707746005082144538672) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 972878684850651272) (lf 9298023791147809767454) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729796874249) (lf 127552744914956) (lf 57729796874249) (lf 57729796874249)) (lf 1974385) (lf 107215269134364)) (node (node (lf 57728186064937) (lf 131954281152576) (lf 57728186064937) (lf 57728186064937)) (node (lf 12544308438262711230532) (lf 134151425392676) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 136904835801273) (lf 1135017070347386952))) (node (node (node (lf 11208302727) (lf 927825091357147160) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 1144046255204073548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709823844560) (lf 8707908128071660404772) (lf 123709823844560) (lf 123709823844560)) (lf 3457325)) (node (node (lf 10134659219) (lf 113254932774940) (lf 10134659219) (lf 10134659219)) (node (lf 17114325179) (lf 93467883945996) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803241) (lf 104465953177656) (lf 136905372803241) (lf 136905372803241)) (lf 3375473)) (node (node (lf 1279072873654468620) (lf 9371900839435329765406) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 42336231399437) (lf 129752305074196) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919587504) (lf 1134996726899245086)) (node (node (lf 128105521160329) (lf 16912449612) (lf 128105521160329) (lf 128105521160329)) (node (lf 1540295949652901910) (lf 1392682) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 16980599027) (lf 1144030866671910996))) (node (node (node (lf 11342651529) (lf 9372062965723380514840) (lf 11342651529) (lf 11342651529)) (node (lf 4362543129) (lf 9372081028500401651824) (lf 4362543129) (lf 4362543129)) (node (lf 1990891) (lf 6567833617236861780010) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 954846693886673028) (lf 1144050653250650140) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1597507) (lf 9002749775282748817420) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234301610) (lf 130857453863016) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869)) (node (node (lf 1368227) (lf 8264979106917989695528) (lf 1368227) (lf 1368227)) (node (lf 12322920481182758551566) (lf 93468420816916) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 139104933028083) (lf 14228676692)) (node (node (lf 7315218445) (lf 139653010145376) (lf 7315218445) (lf 7315218445)) (node (lf 8120901705) (lf 127555697705016) (lf 8120901705) (lf 8120901705)) (lf 16980549853) (lf 83567984214040)))) (node (node (node (node (lf 1335435) (lf 102264782405656) (lf 1335435) (lf 1335435)) (node (lf 12819161231) (lf 9371846814931498893376) (lf 12819161231) (lf 12819161231)) (node (lf 1810635) (lf 6789149506826970382372) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 9463480452) (lf 622620) (lf 9463480452) (lf 9463480452)) (node (lf 11585104751532957909018) (lf 134149546344456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547813) (lf 9003074050948594499626) (lf 16443547813) (lf 16443547813)) (lf 3391829)) (node (node (lf 10330573028832560988168) (lf 7822257243650597011486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 6912860231) (lf 8707655913298387664908) (lf 6912860231) (lf 6912860231)) (lf 140203907735787) (lf 954870333587488792)) (node (node (lf 26940786663433) (lf 113262180548666) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178595529) (lf 9003074038853966594068) (lf 132505178595529) (lf 132505178595529)) (lf 17114783975) (lf 954868685058244672))) (node (node (node (lf 10000375941) (lf 9297996766251510611992) (lf 10000375941) (lf 10000375941)) (node (lf 16174686377) (lf 1117002666804346952) (lf 16174686377) (lf 16174686377)) (node (lf 6241755165) (lf 96768029491236) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 14026924169) (lf 927847081589604380) (lf 14026924169) (lf 14026924169)) (node (lf 35738356244511) (lf 129751499767816) (lf 35738356244511) (lf 35738356244511)) (node (lf 66527500509225) (lf 9003074054247129382960) (lf 66527500509225) (lf 66527500509225)) (lf 3440993)) (node (node (lf 1946378251) (lf 9371846796239801221150) (lf 1946378251) (lf 1946378251)) (node (lf 128106595147973) (lf 90169483231246) (lf 128106595147973) (lf 128106595147973)) (lf 62129722695729) (lf 116561319460892)) (node (node (lf 92919941079177) (lf 13422395464) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704470204565) (lf 97867675353126) (lf 134704470204565) (lf 134704470204565)) (lf 9187586568371679461560) (lf 116559171977292))) (node (node (node (lf 1122313) (lf 1143997876692156440) (lf 1122313) (lf 1122313)) (node (lf 7852204083) (lf 9150539936938691559502) (lf 7852204083) (lf 7852204083)) (node (lf 15101264080) (lf 130852890460196) (lf 15101264080) (lf 15101264080)) (lf 3359035)) (node (node (lf 12013756563) (lf 138546787221532) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 107761535320076) (lf 1581121) (lf 1581121)) (node (lf 9150666052579048063144) (lf 9003074058645175894072) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506545)) (node (node (lf 1288046537603203086) (lf 9372062969021915398174) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 59928551661581) (lf 6493992585651732906004) (lf 59928551661581) (lf 59928551661581)) (lf 1085497268139327664) (lf 11275624488)) (node (node (lf 8560118009301034123400) (lf 131955220676686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 2023623) (lf 127555160834096) (lf 2023623) (lf 2023623)) (lf 17114816747) (lf 1135030259721961539))) (node (node (node (lf 7379454317793297612932) (lf 864777994168942620) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639513) (lf 6272523563778688778248) (lf 8120639513) (lf 8120639513)) (node (lf 1990819) (lf 8560081977201117233194) (lf 1990819) (lf 1990819)) (lf 3408201)) (node (node (lf 1237015) (lf 756691603917439006) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 8560036924712169029644) (lf 1630403) (lf 1630403)) (lf 68727060930637) (lf 3506557)) (node (node (lf 335909) (lf 7822320299542938452008) (lf 335909) (lf 335909)) (node (lf 936862535504150670) (lf 9002803822876323872788) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104933028053) (lf 16107462768)) (node (node (lf 7315169293) (lf 138555109113976) (lf 7315169293) (lf 7315169293)) (node (lf 14564368585) (lf 134153170223166) (lf 14564368585) (lf 14564368585)) (lf 69827243729007) (lf 1116976278524887064))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084261376612771282968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243175) (lf 8265042167208377647162) (lf 12819243175) (lf 12819243175)) (node (lf 15101272217) (lf 1605700) (lf 15101272217) (lf 15101272217)) (lf 1720444884563640382)) (node (node (lf 10403029131) (lf 1116979577059786780) (lf 10403029131) (lf 10403029131)) (node (lf 106115288604825) (lf 81372987424776) (lf 106115288604825) (lf 106115288604825)) (node (lf 7047258181) (lf 8707664936990316838954) (lf 7047258181) (lf 7047258181)) (lf 3375437)) (node (node (lf 10268893331) (lf 10603823134) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 7010528436916257636364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104396091621) (lf 3441023)) (node (node (lf 10847144904496058220550) (lf 8265096200508301541416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523156041) (lf 97866467393556) (lf 44535523156041) (lf 44535523156041)) (lf 1135043461982863572) (lf 16912769148))) (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (node (lf 1071953479747289230) (lf 1116998268757835840) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2056347) (lf 6789167521225479897124) (lf 2056347) (lf 2056347)) (lf 3244303)) (node (node (lf 13892706443) (lf 16643981340) (lf 13892706443) (lf 13892706443)) (node (lf 12550824091) (lf 90169080578056) (lf 12550824091) (lf 12550824091)) (node (lf 15638257863) (lf 9002812845468741419056) (lf 15638257863) (lf 15638257863)) (lf 3424599)) (node (node (lf 119309428007061) (lf 9371783745845017919518) (lf 119309428007061) (lf 119309428007061)) (node (lf 8486430125394151096454) (lf 97865930522636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203907735759) (lf 1135014318682636312)) (node (node (lf 31339370061861) (lf 138550948364346) (lf 31339370061861) (lf 31339370061861)) (node (lf 132506252353737) (lf 93469494558756) (lf 132506252353737) (lf 132506252353737)) (lf 13872496543863466164312) (lf 1144021520621748288))) (node (node (node (lf 13221798021) (lf 7822284261949826400280) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 9150666034429723279432) (lf 132504104607913) (lf 132504104607913)) (node (lf 138553499295956) (lf 8560118002699601379364) (lf 138553499295956) (lf 138553499295956)) (lf 3473695)) (node (node (lf 96766553849992) (lf 1135012667535654940) (lf 96766553849992) (lf 96766553849992)) (node (lf 12953575611) (lf 6567707499954620760076) (lf 12953575611) (lf 12953575611)) (node (lf 108807751488355205353373736) (lf 101167015591986) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195235)) (node (node (lf 12550660251) (lf 7822347315643144585246) (lf 12550660251) (lf 12550660251)) (node (lf 8560226109437932765320) (lf 91269397528596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13577312604388730732592) (lf 139651063988252)) (node (node (lf 101716705222821) (lf 136352864600136) (lf 101716705222821) (lf 101716705222821)) (node (lf 1098999269653250196) (lf 96768432144426) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389615731) (lf 1008919579315667022))) (node (node (node (lf 79791760605869319544422404) (lf 9298113859841822457880) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7852204069) (lf 9150593983432754987092) (lf 7852204069) (lf 7852204069)) (node (lf 1990885) (lf 8560081975002093977638) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 5704458261) (lf 1117009263874179100) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 1146892) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040960235) (lf 114362363281476) (lf 16040960235) (lf 16040960235)) (lf 3449251)) (node (node (lf 104464276209814) (lf 11274911784) (lf 104464276209814) (lf 104464276209814)) (node (lf 100344827939107644646129676) (lf 90169885884436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157) (lf 13087752250)) (node (node (lf 15771984011) (lf 131955623329876) (lf 15771984011) (lf 15771984011)) (node (lf 6510288981) (lf 104465550524466) (lf 6510288981) (lf 6510288981)) (lf 1711436586065756268) (lf 1144046259834699888)))) (node (node (node (node (lf 1335429) (lf 7822131139562495524888) (lf 1335429) (lf 1335429)) (node (lf 16040583345) (lf 7822347331036307374138) (lf 16040583345) (lf 16040583345)) (node (lf 761931) (lf 134155988795496) (lf 761931) (lf 761931)) (lf 140204243271870)) (node (node (lf 13624270987) (lf 864783491727163420) (lf 13624270987) (lf 13624270987)) (node (lf 105565532782744) (lf 93467615510536) (lf 105565532782744) (lf 105565532782744)) (node (lf 16443580645) (lf 9002839863767970807850) (lf 16443580645) (lf 16443580645)) (lf 3359055)) (node (node (lf 10671546503) (lf 131951999451166) (lf 10671546503) (lf 10671546503)) (node (lf 125908377182341) (lf 9002776796880513089548) (lf 125908377182341) (lf 125908377182341)) (lf 138554573168874) (lf 1597475)) (node (node (lf 1035920284480454790) (lf 9298167911833444024360) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 101165002326036) (lf 62127843434569) (lf 62127843434569)) (lf 2023543) (lf 900827140340645946))) (node (node (node (lf 1409392645) (lf 138548666662936) (lf 1409392645) (lf 1409392645)) (node (lf 4362477609) (lf 9150539929242110165056) (lf 4362477609) (lf 4362477609)) (node (lf 6510321741) (lf 93469494558756) (lf 6510321741) (lf 6510321741)) (lf 3473689)) (node (node (lf 13892837519) (lf 900822184887795740) (lf 13892837519) (lf 13892837519)) (node (lf 16980123835) (lf 6494019600652427411464) (lf 16980123835) (lf 16980123835)) (node (lf 16577781927) (lf 9002839867066505691184) (lf 16577781927) (lf 16577781927)) (lf 3391835)) (node (node (lf 972878684850667668) (lf 8265006123018195828766) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57729796874309) (lf 8707718963693170966540) (lf 57729796874309) (lf 57729796874309)) (lf 17114718439) (lf 286748)) (node (node (lf 57728185999397) (lf 113262583201856) (lf 57728185999397) (lf 57728185999397)) (node (lf 1080987069898670280) (lf 104464611000356) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 13872496542763149099064) (lf 1008916280780783688))) (node (node (node (lf 2617368583) (lf 900803493458673688) (lf 2617368583) (lf 2617368583)) (node (lf 102266595197074) (lf 1135030259721961548) (lf 102266595197074) (lf 102266595197074)) (node (lf 193520556802136) (lf 8707718976887310499876) (lf 193520556802136) (lf 193520556802136)) (lf 3211559)) (node (node (lf 114361021612168) (lf 1117002666804314140) (lf 114361021612168) (lf 114361021612168)) (node (lf 17114341567) (lf 81373255860236) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803301) (lf 9003074055346641010738) (lf 136905372803301) (lf 136905372803301)) (lf 3309929)) (node (node (lf 1279038238836817932) (lf 8855392005370522796062) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302231115) (lf 101165002326036) (lf 5302231115) (lf 5302231115)) (lf 132507057856689) (lf 107212987531294)) (node (node (lf 128105521160357) (lf 15033172044) (lf 128105521160357) (lf 128105521160357)) (node (lf 974919) (lf 127554758180906) (lf 974919) (lf 974919)) (lf 8523833451) (lf 1080980471888609364))) (node (node (node (lf 11342520455) (lf 9298239960631389061144) (lf 11342520455) (lf 11342520455)) (node (lf 1387172460662915092) (lf 9372063005305799114848) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1990887) (lf 101166210285606) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 117108257235091) (lf 1135039055815114780) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575601) (lf 6789140486433576091660) (lf 12953575601) (lf 12953575601)) (node (lf 16040943787) (lf 127557308317776) (lf 16040943787) (lf 16040943787)) (lf 3187075)) (node (node (lf 319523) (lf 136350717116456) (lf 319523) (lf 319523)) (node (lf 61028197523471) (lf 6789167512429386874900) (lf 61028197523471) (lf 61028197523471)) (lf 8121131109) (lf 1597516)) (node (node (lf 7315267627) (lf 131956428636256) (lf 7315267627) (lf 7315267627)) (node (lf 6510288969) (lf 134152364916786) (lf 6510288969) (lf 6510288969)) (lf 16980599029) (lf 10200776728)))) (node (node (node (node (lf 1335431) (lf 9297870665461944008728) (lf 1335431) (lf 1335431)) (node (lf 12819193999) (lf 9372062984415078187066) (lf 12819193999) (lf 12819193999)) (node (lf 614427) (lf 1949806) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 1946263563) (lf 12482723868) (lf 1946263563) (lf 1946263563)) (node (lf 1116998273120665752) (lf 104462731952136) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 15906676933) (lf 8707746001783609655338) (lf 15906676933) (lf 15906676933)) (lf 3490127)) (node (node (lf 10330428896601853558792) (lf 7379535385880762466334) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670170696942895236) (lf 7010555458514021908492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826572574799) (lf 878307490654584856)) (node (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 107762072190996) (lf 62128917192781) (lf 62128917192781)) (lf 17114800375) (lf 105564055633984))) (node (node (node (lf 10000343173) (lf 8264979098121896673304) (lf 10000343173) (lf 10000343173)) (node (lf 1369155863667154984) (lf 9298239982621621616704) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8389369941) (lf 8560081973902582349860) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 11879440525) (lf 1144016568389681180) (lf 11879440525) (lf 11879440525)) (node (lf 2064570) (lf 8707664918298619166728) (lf 2064570) (lf 2064570)) (node (lf 66528037642313) (lf 107763951239216) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 1269787) (lf 9371810767442782191646) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877828) (lf 9003074034455920082956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856946281) (lf 109964249595932)) (node (node (lf 57727649128457) (lf 136352327729216) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544200349672429617172) (lf 1343524) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1121531563521933528) (lf 1144024267454660680))) (node (node (node (lf 11208417415) (lf 1080947480969445400) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 1144050653250650188) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709823844560) (lf 127554355527716) (lf 123709823844560) (lf 123709823844560)) (lf 3178801)) (node (node (lf 10403094675) (lf 116553870311452) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866527) (lf 96766418878476) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789159081) (lf 107764488110136) (lf 132506789159081) (lf 132506789159081)) (lf 3441009)) (node (node (lf 10478164980977407000588) (lf 9371954882630858309662) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928551710733) (lf 134150351650836) (lf 59928551710733) (lf 59928551710733)) (lf 8892402629997261095088) (lf 1135014319085289502)) (node (node (lf 6789194545579406164104) (lf 17046683724) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1777863) (lf 97868346441776) (lf 1777863) (lf 1777863)) (lf 16980599019) (lf 1080987068958376032))) (node (node (node (lf 13490135177) (lf 9372080980121890029592) (lf 13490135177) (lf 13490135177)) (node (lf 8120705081) (lf 9372081032898448162936) (lf 8120705081) (lf 8120705081)) (node (lf 1925315) (lf 6789194546121779052586) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 116558434312338) (lf 1144052852273938460) (lf 116558434312338) (lf 116558434312338)) (node (lf 565315) (lf 90169349013516) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 134155988795496) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 1400995) (lf 7822284270745919422504) (lf 1400995) (lf 1400995)) (node (lf 12322920481182758518798) (lf 6567833605142233874452) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 136905641320661) (lf 15033720928)) (node (node (lf 3288637453) (lf 136355548954736) (lf 3288637453) (lf 3288637453)) (node (lf 5973286937) (lf 129754720993336) (lf 5973286937) (lf 5973286937)) (lf 16980484317) (lf 927825091356753944)))) (node (node (node (node (lf 1597579) (lf 105563317338136) (lf 1597579) (lf 1597579)) (node (lf 16040583335) (lf 927847081589702720) (lf 16040583335) (lf 16040583335)) (node (lf 2056413) (lf 8560036937906308562980) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 1171471) (lf 13825064988) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957843482) (lf 1114120) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369543845) (lf 129753781469226) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 10330573028832560971784) (lf 8264979101420431556638) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13893181639) (lf 9002803818478277361676) (lf 13893181639) (lf 13893181639)) (lf 16175194347) (lf 1008913529116033048)) (node (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448521) (lf 129752305074196) (lf 14027448521) (lf 14027448521)) (lf 1144050661371822310) (lf 954870336271843392))) (node (node (node (lf 11074117765) (lf 9371783742546483036184) (lf 11074117765) (lf 11074117765)) (node (lf 1581233) (lf 1144024264971223112) (lf 1581233) (lf 1581233)) (node (lf 8389369885) (lf 6789203550022498926628) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 11879424137) (lf 954868679756480540) (lf 11879424137) (lf 11879424137)) (node (lf 69823350956091) (lf 81373255860236) (lf 69823350956091) (lf 69823350956091)) (node (lf 108807751488355205487820840) (lf 129754184122416) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473761)) (node (node (lf 3959660571) (lf 1080950779504328734) (lf 3959660571) (lf 3959660571)) (node (lf 128107132035269) (lf 91268994875406) (lf 128107132035269) (lf 128107132035269)) (lf 62129722499121) (lf 123158389325852)) (node (node (lf 101716705222823) (lf 113263120072776) (lf 101716705222823) (lf 101716705222823)) (node (lf 1098999269854716100) (lf 101166210285606) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1121531562716496056) (lf 116561319460940))) (node (node (node (lf 40133852209159) (lf 9150512885654113337368) (lf 40133852209159) (lf 40133852209159)) (node (lf 3422855189) (lf 9298113889528636407886) (lf 3422855189) (lf 3422855189)) (node (lf 843877) (lf 134151425392676) (lf 843877) (lf 843877)) (lf 3391803)) (node (node (lf 801725406134829203) (lf 139646433067036) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 35738356228145) (lf 114358605185036) (lf 35738356228145) (lf 35738356228145)) (node (lf 8855486620552901755048) (lf 129754720993336) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3252619)) (node (node (lf 1288063580369010710) (lf 9372080983420424912926) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 100344827939109294114947140) (lf 6567779561946705330196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662515) (lf 864783498371137576)) (node (node (lf 8560118009301034107016) (lf 136353267253326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630359) (lf 129754184122416) (lf 1630359) (lf 1630359)) (lf 17114816699) (lf 1135030264486920288))) (node (node (node (lf 1006739467) (lf 900806791724777500) (lf 1006739467) (lf 1006739467)) (node (lf 35737953443865) (lf 6493884492663606050824) (lf 35737953443865) (lf 35737953443865)) (node (lf 8929278100447367282850) (lf 8707655929791062081578) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424585)) (node (node (lf 2080579607) (lf 7822176178857304195102) (lf 2080579607) (lf 2080579607)) (node (lf 1663171) (lf 91268860657676) (lf 1663171) (lf 1663171)) (lf 8389533805) (lf 3539325)) (node (node (lf 92370051022980) (lf 9298059825442386935848) (lf 92370051022980) (lf 92370051022980)) (node (lf 1071971074416656526) (lf 96766955749396) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 136905641205973) (lf 16107044931)) (node (node (lf 1351139265060569100) (lf 139654620758136) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 16711885013) (lf 1556542) (lf 16711885013) (lf 16711885013)) (lf 69826975227967) (lf 1134990677302804504))))) (node (node (node (node (node (lf 1106053) (lf 7379409281792660979736) (lf 1106053) (lf 1106053)) (node (lf 11879637135) (lf 1008908577555447866) (lf 11879637135) (lf 11879637135)) (node (lf 16711885001) (lf 127557308317776) (lf 16711885001) (lf 16711885001)) (lf 140204511772910)) (node (node (lf 11476770955) (lf 1134993975837704220) (lf 11476770955) (lf 11476770955)) (node (lf 136902151184553) (lf 8707529810309797806088) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852630117) (lf 9002812842170206535722) (lf 7852630117) (lf 7852630117)) (lf 3391821)) (node (node (lf 10671562903) (lf 113260301500446) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 7231889365801174908940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135039063399416036) (lf 3473791)) (node (node (lf 10847144904496058220550) (lf 9298113868637915480104) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412365) (lf 8560117993903508357140) (lf 53331750412365) (lf 53331750412365)) (lf 1117027414004498644) (lf 16913031292))) (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (node (lf 1071961176731369614) (lf 1135012667535753280) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 137453719077018) (lf 7010528450110397169700) (lf 137453719077018) (lf 137453719077018)) (lf 3375385)) (node (node (lf 10671480967) (lf 16912449564) (lf 10671480967) (lf 10671480967)) (node (lf 12550758555) (lf 6494001586253917896712) (lf 12550758555) (lf 12550758555)) (node (lf 15638257831) (lf 97868346441776) (lf 15638257831) (lf 15638257831)) (lf 3490135)) (node (node (lf 119309428007049) (lf 7379562407478526738462) (lf 119309428007049) (lf 119309428007049)) (node (lf 1646665) (lf 8707691942095406694412) (lf 1646665) (lf 1646665)) (lf 17114734831) (lf 1144021517937393688)) (node (node (lf 26940786647049) (lf 139650460008506) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206729) (lf 96768029491236) (lf 15101206729) (lf 15101206729)) (lf 13872496543863466164280) (lf 109964249628744))) (node (node (node (lf 7231862348606289805445) (lf 8855301930079440338968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174686377) (lf 9298276015816687157320) (lf 16174686377) (lf 16174686377)) (node (lf 1843297) (lf 8707691955289546227748) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 114358739894408) (lf 1144019866924613660) (lf 114358739894408) (lf 114358739894408)) (node (lf 106115691405471) (lf 6789068428839538032652) (lf 106115691405471) (lf 106115691405471)) (node (lf 136905372803303) (lf 104465550524466) (lf 136905372803303) (lf 136905372803303)) (lf 3309923)) (node (node (lf 12550627475) (lf 8855364983772758523934) (lf 12550627475) (lf 12550627475)) (node (lf 8560262138234951729288) (lf 93468420816916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192107241) (lf 10940039198)) (node (node (lf 97318121808009) (lf 138551887888456) (lf 97318121808009) (lf 97318121808009)) (node (lf 729159) (lf 97867943788586) (lf 729159) (lf 729159)) (lf 8389615723) (lf 1008922871206674467))) (node (node (node (lf 9740205152083657170950) (lf 9371900836136794882072) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7852204053) (lf 9298167936022699835476) (lf 7852204053) (lf 7852204053)) (node (lf 1876163) (lf 96768163708966) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 1946329093) (lf 1135023662652096540) (lf 1946329093) (lf 1946329093)) (node (lf 1441187619047669808) (lf 6272631652368769122316) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16846266603) (lf 127556503011396) (lf 16846266603) (lf 16846266603)) (lf 3473785)) (node (node (lf 104464276209806) (lf 116559507521576) (lf 104464276209806) (lf 104464276209806)) (node (lf 100344827939109294114897932) (lf 8707610881700160389140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8121131123) (lf 12886237248)) (node (node (lf 1053944578863022218) (lf 136353669906516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5973385289) (lf 107764085456946) (lf 5973385289) (lf 5973385289)) (lf 1711436586065756252) (lf 1135043458626453624)))) (node (node (node (node (lf 1597573) (lf 8264852997332330070040) (lf 1597573) (lf 1597573)) (node (lf 12819194023) (lf 9150666026733141884986) (lf 12819194023) (lf 12819194023)) (node (lf 1007709) (lf 1900648) (lf 1007709) (lf 1007709)) (lf 1148555360443678910)) (node (node (lf 11476885643) (lf 1008898681950502940) (lf 11476885643) (lf 11476885643)) (node (lf 136352328261800) (lf 96766150443016) (lf 136352328261800) (lf 136352328261800)) (node (lf 15638241477) (lf 101166478721066) (lf 15638241477) (lf 15638241477)) (lf 3408207)) (node (node (lf 711652314142883974) (lf 136350046027806) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1026937276696404162) (lf 93467883945996) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 138554371817700) (lf 107212584484888)) (node (node (lf 1384489) (lf 9371954888128416448552) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 104463537258516) (lf 62128917192783) (lf 62128917192783)) (lf 8523817079) (lf 107214866579514))) (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 9298113881832055013440) (lf 7583703081) (lf 7583703081)) (node (lf 8389402717) (lf 6567833613938326896676) (lf 8389402717) (lf 8389402717)) (lf 3490073)) (node (node (lf 1695887) (lf 102259682131996) (lf 1695887) (lf 1695887)) (node (lf 1573050) (lf 8707628889501600137224) (lf 1573050) (lf 1573050)) (node (lf 15503777959) (lf 101166881374256) (lf 15503777959) (lf 15503777959)) (lf 3440987)) (node (node (lf 7969822186296669536392) (lf 8855301933377975222302) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 44535120437257) (lf 104463000387596) (lf 44535120437257) (lf 44535120437257)) (lf 17114718415) (lf 1335324)) (node (node (lf 57727112224777) (lf 116561118134336) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 129753378816036) (lf 1744981) (lf 1744981)) (lf 136905775456441) (lf 1080973874818842696))) (node (node (node (lf 9597689991) (lf 7822320290746845429784) (lf 9597689991) (lf 9597689991)) (node (lf 133053390676130) (lf 1144037459110920268) (lf 133053390676130) (lf 133053390676130)) (node (lf 193520556802128) (lf 104464611000356) (lf 193520556802128) (lf 193520556802128)) (lf 3309863)) (node (node (lf 114361021595784) (lf 1135017065582231580) (lf 114361021595784) (lf 114361021595784)) (node (lf 140200686117023) (lf 90169349013516) (lf 140200686117023) (lf 140200686117023)) (node (lf 132506789388457) (lf 129754318340146) (lf 132506789388457) (lf 132506789388457)) (lf 3342697)) (node (node (lf 10478164980977407000588) (lf 9150539910550412492830) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291179273090748661770) (lf 107762072190996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507057660081) (lf 954870333990141982)) (node (node (lf 128104447385737) (lf 16107044940) (lf 128104447385737) (lf 128104447385737)) (node (lf 581655) (lf 129753781469226) (lf 581655) (lf 581655)) (lf 8523833403) (lf 1117009268907638868))) (node (node (node (lf 10268778629) (lf 9372026936926361485336) (lf 10268778629) (lf 10268778629)) (node (lf 1515577) (lf 9372081019704308629600) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 9003074048749571244070) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 117108257235077) (lf 1144046255204073500) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526449) (lf 7010501415318493364236) (lf 12953526449) (lf 12953526449)) (node (lf 16846250155) (lf 9003074085033454960744) (lf 16846250155) (lf 16846250155)) (lf 3219847)) (node (node (lf 352291) (lf 138549740404776) (lf 352291) (lf 352291)) (node (lf 12322920481182758551622) (lf 8707628896098669903892) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8121131093) (lf 13826023502)) (node (node (lf 2885984269) (lf 136354475212896) (lf 2885984269) (lf 2885984269)) (node (lf 8120967257) (lf 1458226) (lf 8120967257) (lf 8120967257)) (lf 16980599021) (lf 864774695634042904)))) (node (node (node (node (lf 1597575) (lf 9371657641756916432920) (lf 1597575) (lf 1597575)) (node (lf 16040583339) (lf 900825483691229248) (lf 16040583339) (lf 16040583339)) (node (lf 1007643) (lf 1998964) (lf 1007643) (lf 1007643)) (lf 3514795)) (node (node (lf 42333143932939) (lf 12885426204) (lf 42333143932939) (lf 42333143932939)) (node (lf 1531963) (lf 114358336749576) (lf 1531963) (lf 1531963)) (node (lf 15906676901) (lf 107763548586026) (lf 15906676901) (lf 15906676901)) (lf 3178833)) (node (node (lf 10330573011789929414664) (lf 837756397210255390) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1026937276495052932) (lf 7231916387398939181068) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438324303) (lf 900827138058944536)) (node (node (lf 57727112241189) (lf 109963645616186) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192777) (lf 8707908119275567382548) (lf 62128917192777) (lf 62128917192777)) (lf 16712130791) (lf 107215269232704))) (node (node (node (lf 11074084997) (lf 8855274908481676066840) (lf 11074084997) (lf 11074084997)) (node (lf 12953460905) (lf 9298276011418640646208) (lf 12953460905) (lf 12953460905)) (node (lf 6241820701) (lf 8707655926492527198244) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 14026924173) (lf 900825483422728220) (lf 14026924173) (lf 14026924173)) (node (lf 2064576) (lf 101164197019656) (lf 2064576) (lf 2064576)) (node (lf 66528037642281) (lf 8707908134668730171440) (lf 66528037642281) (lf 66528037642281)) (lf 3375457)) (node (node (lf 2080612379) (lf 7822320294045380313118) (lf 2080612379) (lf 2080612379)) (node (lf 99135164195684672269221896) (lf 129751768203276) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856946225) (lf 13086851100)) (node (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (node (lf 12544308438262711230484) (lf 93469628776486) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1121531563521933496) (lf 1144024269602144328))) (node (node (node (lf 13356032135) (lf 1116976278525280280) (lf 13356032135) (lf 13356032135)) (node (lf 3825623077) (lf 1144052852273938508) (lf 3825623077) (lf 3825623077)) (node (lf 15101296856) (lf 9003074047650059616292) (lf 15101296856) (lf 15101296856)) (lf 3260721)) (node (node (lf 12013707411) (lf 131948912148508) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 97865930522636) (lf 17114325151) (lf 17114325151)) (node (lf 136904835670185) (lf 8707908139066776682552) (lf 136904835670185) (lf 136904835670185)) (lf 3457393)) (node (node (lf 1279072873654419468) (lf 9150666011339979096094) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 59928820162629) (lf 1212436) (lf 59928820162629) (lf 59928820162629)) (lf 1085498367919390896) (lf 1144003926154002462)) (node (node (lf 8560118009301034123428) (lf 116562057658446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 2023641) (lf 101166881374256) (lf 2023641) (lf 2023641)) (lf 16980598971) (lf 1117015865977405536))) (node (node (node (lf 13490266249) (lf 756691601501437980) (lf 13490266249) (lf 13490266249)) (node (lf 3825541145) (lf 76974940848136) (lf 3825541145) (lf 3825541145)) (node (lf 1925283) (lf 7010555475006696325162) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 116558232961156) (lf 92369580261406) (lf 116558232961156) (lf 116558232961156)) (node (lf 614467) (lf 6272640659568023879692) (lf 614467) (lf 614467)) (node (lf 8389501035) (lf 130857722298476) (lf 8389501035) (lf 8389501035)) (lf 3441021)) (node (node (lf 1466531) (lf 8265006128515753967656) (lf 1466531) (lf 1466531)) (node (lf 114912858300559) (lf 6789194534027151147028) (lf 114912858300559) (lf 114912858300559)) (lf 139104664576213) (lf 15033983072)) (node (node (lf 7315267621) (lf 138554572243056) (lf 7315267621) (lf 7315267621)) (node (lf 8120901657) (lf 134152767569976) (lf 8120901657) (lf 8120901657)) (lf 1139548161054703836) (lf 954846689523630104)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (node (lf 16040386703) (lf 954868679756578880) (lf 16040386703) (lf 16040386703)) (node (lf 1810587) (lf 91270471270436) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 1215988393071165446) (lf 14227767324) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12819325107) (lf 6125057697579801018376) (lf 12819325107) (lf 12819325107)) (node (lf 7449944167) (lf 134151828045866) (lf 7449944167) (lf 7449944167)) (lf 3473749)) (node (node (lf 84122774184073) (lf 8855274911780210950174) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490512007) (lf 6789203536828359393292) (lf 13490512007) (lf 13490512007)) (lf 140203907735783) (lf 1080971123154092056)) (node (node (lf 31338833174537) (lf 123157785346106) (lf 31338833174537) (lf 31338833174537)) (node (lf 132506252353743) (lf 130851816718356) (lf 132506252353743) (lf 132506252353743)) (lf 2039929) (lf 1008913531800387648))) (node (node (node (lf 13221601413) (lf 7379562404179991855128) (lf 13221601413) (lf 13221601413)) (node (lf 16174817457) (lf 8855392028460266979400) (lf 16174817457) (lf 16174817457)) (node (lf 15101305045) (lf 8707664933691781955620) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 14026907785) (lf 1008911876090232860) (lf 14026907785) (lf 14026907785)) (node (lf 69823350956063) (lf 6051198665889813790732) (lf 69823350956063) (lf 69823350956063)) (node (lf 108807456308923179341512744) (lf 134152230699056) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490145)) (node (node (lf 3959676955) (lf 1116979577060163614) (lf 3959676955) (lf 3959676955)) (node (lf 128107668906181) (lf 93468018163726) (lf 128107668906181) (lf 128107668906181)) (lf 13577312605488510992464) (lf 131954482479132)) (node (node (lf 97318121824393) (lf 116561655005256) (lf 97318121824393) (lf 97318121824393)) (node (lf 990910679573102740) (lf 129753513033766) (lf 990910679573102740) (lf 990910679573102740)) (lf 1121530463204868280) (lf 131954482479180))) (node (node (node (lf 40133852209157) (lf 8265096191712208519192) (lf 40133852209157) (lf 40133852209157)) (node (lf 7852154917) (lf 9298276019115222040654) (lf 7852154917) (lf 7852154917)) (node (lf 106994141370981130044981282) (lf 6494019617145101828134) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440955)) (node (node (lf 1220629) (lf 1117005965339246620) (lf 1220629) (lf 1220629)) (node (lf 1441187619047669808) (lf 127552744914956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9150634525732254580904) (lf 134152767569976) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375481)) (node (node (lf 1288063580369010702) (lf 102265856147496) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 100344237589254090412032012) (lf 6789140490831622602772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243) (lf 878307491728326696)) (node (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 2023575) (lf 134152230699056) (lf 2023575) (lf 2023575)) (lf 16846315707) (lf 1144037463741677664))) (node (node (node (lf 2885787659) (lf 86866519113756) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023593) (lf 8559919828922833928200) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 9002803834970951778346) (lf 1876069) (lf 1876069)) (lf 3457353)) (node (node (lf 1677910023) (lf 102265185058846) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 6494019602851450667020) (lf 1613893) (lf 1613893)) (lf 7584194637) (lf 3359103)) (node (node (lf 125355601207458) (lf 1080956277062467624) (lf 125355601207458) (lf 125355601207458)) (node (lf 1071971074416623758) (lf 6789203541226405904404) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 139104664461525) (lf 16107724912)) (node (node (lf 11879669927) (lf 139654889193596) (lf 11879669927) (lf 11879669927)) (node (lf 14564368537) (lf 114362363281476) (lf 14564368537) (lf 14564368537)) (lf 1720444884832141422) (lf 1143997876691763224))))) (node (node (node (node (node (lf 1138821) (lf 711652309108768792) (lf 1138821) (lf 1138821)) (node (lf 16040468647) (lf 1116994970222952506) (lf 16040468647) (lf 16040468647)) (node (lf 14564270233) (lf 1704016) (lf 14564270233) (lf 14564270233)) (lf 140204511772862)) (node (node (lf 13624254603) (lf 1144001175226662940) (lf 13624254603) (lf 13624254603)) (node (lf 136902151184537) (lf 90169080578056) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693637) (lf 97867943788586) (lf 7315693637) (lf 7315693637)) (lf 3457357)) (node (node (lf 10268893319) (lf 116558836432926) (lf 10268893319) (lf 10268893319)) (node (lf 125908377215173) (lf 8560054939110678544396) (lf 125908377215173) (lf 125908377215173)) (lf 1135039063399416036) (lf 3506559)) (node (node (lf 11342766215) (lf 9371900844932887904296) (lf 11342766215) (lf 11342766215)) (node (lf 62127843434573) (lf 8707691946493453205524) (lf 62127843434573) (lf 62127843434573)) (lf 1135041812513980628) (lf 17046986878))) (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731336846) (lf 1144019866924712000) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1810525) (lf 8707628904894762926116) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 1171591) (lf 17046683676) (lf 1171591) (lf 1171591)) (node (lf 16845856939) (lf 8560036922513145774088) (lf 16845856939) (lf 16845856939)) (node (lf 16040911047) (lf 8560118009296671146032) (lf 16040911047) (lf 16040911047)) (lf 3539287)) (node (node (lf 828746454143238280) (lf 864777994974527518) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 40136939708425) (lf 9002839847275296391180) (lf 40136939708425) (lf 40136939708425)) (lf 16175194319) (lf 107212987154460)) (node (node (lf 57727649128485) (lf 109964048269376) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948553) (lf 97867541135396) (lf 16174948553) (lf 16174948553)) (lf 13872496543863466033208) (lf 927851487487967304))) (node (node (node (lf 1006706695) (lf 9298023787849274884120) (lf 1006706695) (lf 1006706695)) (node (lf 16174817457) (lf 9372081006510169096264) (lf 16174817457) (lf 16174817457)) (node (lf 1585320401323098192) (lf 9002839860469435924516) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522847)) (node (node (lf 936845489046913160) (lf 927851479636181020) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 140200686117051) (lf 8707529812508821061644) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904835915977) (lf 8707746006181656166450) (lf 136904835915977) (lf 136904835915977)) (lf 3178857)) (node (node (lf 12550627467) (lf 9298086841542593069086) (lf 12550627467) (lf 12550627467)) (node (lf 8560262142083443769480) (lf 96766955749396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192074449) (lf 13087522846)) (node (node (lf 128104984289445) (lf 139651399532616) (lf 128104984289445) (lf 128104984289445)) (node (lf 974937) (lf 101166478721066) (lf 974937) (lf 974937)) (lf 8389615675) (lf 1008922871206674499))) (node (node (node (lf 9740205152083657170948) (lf 9371954879332323426328) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7852040213) (lf 9298239993616737894484) (lf 7852040213) (lf 7852040213)) (node (lf 1876131) (lf 8707664934791293583398) (lf 1876131) (lf 1876131)) (lf 3440961)) (node (node (lf 5704491029) (lf 1144030862041055260) (lf 5704491029) (lf 5704491029)) (node (lf 175926222979120) (lf 6493992581253686394892) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906726091) (lf 9003074065242245660740) (lf 15906726091) (lf 15906726091)) (lf 3506553)) (node (node (lf 104464276177038) (lf 123156577386536) (lf 104464276177038) (lf 104464276177038)) (node (lf 61028331806795) (lf 6494019607249497178132) (lf 61028331806795) (lf 61028331806795)) (lf 68727597867093) (lf 13087801408)) (node (node (lf 3288686629) (lf 138552693194836) (lf 3288686629) (lf 3288686629)) (node (lf 8120901717) (lf 127555295051826) (lf 8120901717) (lf 8120901717)) (lf 1711436586065690716) (lf 1144052856904466556)))) (node (node (node (node (lf 1138823) (lf 8855148807692109463576) (lf 1138823) (lf 1138823)) (node (lf 11476983951) (lf 9298239979323086733370) (lf 11476983951) (lf 11476983951)) (node (lf 761883) (lf 134156257230956) (lf 761883) (lf 761883)) (lf 3162371)) (node (node (lf 13624500363) (lf 1116985074618007580) (lf 13624500363) (lf 13624500363)) (node (lf 136352328261784) (lf 97865662087176) (lf 136352328261784) (lf 136352328261784)) (node (lf 15638241445) (lf 8707718980185845383210) (lf 15638241445) (lf 15638241445)) (lf 3440975)) (node (node (lf 1253401) (lf 138549069316126) (lf 1253401) (lf 1253401)) (node (lf 954873085387358340) (lf 6567833600744187363340) (lf 954873085387358340) (lf 954873085387358340)) (lf 138554573168868) (lf 13087473688)) (node (node (lf 26940786663461) (lf 9298239969427482083368) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 7674728321559367811092) (lf 53331750395977) (lf 53331750395977)) (lf 8523800691) (lf 900825489529700416))) (node (node (node (lf 4630683653) (lf 837753098675372056) (lf 4630683653) (lf 4630683653)) (node (lf 7583834161) (lf 9150593972437638709312) (lf 7583834161) (lf 7583834161)) (node (lf 6510321693) (lf 6789194542823244169252) (lf 6510321693) (lf 6510321693)) (lf 3522841)) (node (node (lf 13892837519) (lf 927843783054671900) (lf 13892837519) (lf 13892837519)) (node (lf 16913006778) (lf 8560081958509419560968) (lf 16913006778) (lf 16913006778)) (node (lf 9076870068535266164902) (lf 104465416306736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139)) (node (node (lf 972878684850667656) (lf 9150449838557864919070) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729259970569) (lf 107761535320076) (lf 57729259970569) (lf 57729259970569)) (lf 9372026984762366017742) (lf 1597468)) (node (node (lf 31339370061833) (lf 123158187999296) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327135043605) (lf 130852890460196) (lf 64327135043605) (lf 64327135043605)) (lf 136905641238713) (lf 1117002671837872200))) (node (node (node (lf 10134560903) (lf 9150485864056349065240) (lf 10134560903) (lf 10134560903)) (node (lf 133052920774802) (lf 1135039055815114828) (lf 133052920774802) (lf 133052920774802)) (node (lf 193520556769360) (lf 107763145932836) (lf 193520556769360) (lf 193520556769360)) (lf 3326247)) (node (node (lf 3422724115) (lf 1144024264971190300) (lf 3422724115) (lf 3422724115)) (node (lf 12819325087) (lf 91268860657676) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803273) (lf 134152364916786) (lf 136905372803273) (lf 136905372803273)) (lf 3285391)) (node (node (lf 1279072873654468628) (lf 9298113863140357341214) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1053955576127045770) (lf 127553281785876) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1085498367919587536) (lf 1080971123556745246)) (node (node (lf 101716705222793) (lf 16643981388) (lf 101716705222793) (lf 101716705222793)) (node (lf 974871) (lf 134151828045866) (lf 974871) (lf 974871)) (lf 17114833147) (lf 1135023667417153620))) (node (node (node (lf 11342520453) (lf 9298275989428408090648) (lf 11342520453) (lf 11342520453)) (node (lf 4362543145) (lf 9298276037806919712880) (lf 4362543145) (lf 4362543145)) (node (lf 1892515) (lf 129753513033766) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 83572884127876) (lf 1135043453861691420) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115624272048) (lf 8707601870102859120652) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772246187) (lf 129757942218856) (lf 15772246187) (lf 15772246187)) (lf 3375485)) (node (node (lf 1351843) (lf 139649252048936) (lf 1351843) (lf 1351843)) (node (lf 12322785372643846045710) (lf 9002776801278559600660) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 8389566549) (lf 14228414548)) (node (node (lf 7315218469) (lf 138553498501216) (lf 7315218469) (lf 7315218469)) (node (lf 6510288921) (lf 104465953177656) (lf 6510288921) (lf 6510288921)) (lf 16980549869) (lf 900803493189877784)))) (node (node (node (node (lf 1204363) (lf 92369177608216) (lf 1204363) (lf 1204363)) (node (lf 16040419471) (lf 9150485886046581620800) (lf 16040419471) (lf 16040419471)) (node (lf 1558312547454107674) (lf 6494001601647080685604) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 3547567)) (node (node (lf 5167620109) (lf 13422362652) (lf 5167620109) (lf 5167620109)) (node (lf 34638576115755) (lf 129751499767816) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443547845) (lf 8707908131370195288106) (lf 16443547845) (lf 16443547845)) (lf 3375445)) (node (node (lf 10330573028832560988180) (lf 7600896314765679738910) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 5302198343) (lf 8560081960708442816524) (lf 5302198343) (lf 5302198343)) (lf 69826438291535) (lf 107212584878104)) (node (node (lf 31339370061863) (lf 12482871354) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396716465226540220488) (lf 127553281785876) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 17114783987) (lf 927847087293972544))) (node (node (node (lf 13221568645) (lf 9150422813661565763608) (lf 13221568645) (lf 13221568645)) (node (lf 1450153) (lf 1080973869248512072) (lf 1450153) (lf 1450153)) (node (lf 8389369933) (lf 9002803831672416895012) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 11879440521) (lf 105558217064476) (lf 11879440521) (lf 11879440521)) (node (lf 1564735) (lf 9003074032256896827400) (lf 1564735) (lf 1564735)) (node (lf 62129453998121) (lf 127555160834096) (lf 62129453998121) (lf 62129453998121)) (lf 3408225)) (node (node (lf 1946378259) (lf 9150485867354883948574) (lf 1946378259) (lf 1946378259)) (node (lf 99135754527527676485877768) (lf 134149814779916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856913457) (lf 116559171977244)) (node (node (lf 101716168335525) (lf 139650862661696) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510330671253) (lf 96768163708966) (lf 121510330671253) (lf 121510330671253)) (lf 1121531563521802424) (lf 113262784528460))) (node (node (node (lf 7305658333200028598407) (lf 1134990677303197720) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825623061) (lf 8855392031758801862734) (lf 3825623061) (lf 3825623061)) (node (lf 15101296848) (lf 129753378816036) (lf 15101296848) (lf 15101296848)) (lf 3522869)) (node (node (lf 12013723795) (lf 136347495530524) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287689374) (lf 101164465455116) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9150666052579048063176) (lf 127555697705016) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3482023)) (node (node (lf 1302559) (lf 9298239963929923944478) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 6272631656766815633428) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367650955440) (lf 1144021518340046878)) (node (node (lf 8560081976655523119240) (lf 123159127523406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1777815) (lf 114361021104176) (lf 1777815) (lf 1777815)) (lf 17114816755) (lf 1135030259721961507))) (node (node (node (lf 110512261243017) (lf 10603446300) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 6124949611188743929864) (lf 8120639529) (lf 8120639529)) (node (lf 1990851) (lf 7231916403891613597738) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 116558434312324) (lf 7084306415907579953182) (lf 116558434312324) (lf 116558434312324)) (node (lf 1614019) (lf 6494001588452941152268) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 134156257230956) (lf 68727060930661) (lf 68727060930661)) (lf 3473789)) (node (node (lf 1351717) (lf 900812289551695912) (lf 1351717) (lf 1351717)) (node (lf 1071971074416656582) (lf 8707655917696434176020) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104933028069) (lf 16107044899)) (node (node (lf 7315267597) (lf 139654083887216) (lf 7315267597) (lf 7315267597)) (node (lf 15101272277) (lf 1507384) (lf 15101272277) (lf 15101272277)) (lf 2089087) (lf 1080947480969052184)))) (node (node (node (node (lf 1597587) (lf 10201169944) (lf 1597587) (lf 1597587)) (node (lf 16040583311) (lf 1008911876090331200) (lf 16040583311) (lf 16040583311)) (node (lf 2056395) (lf 6494019616045590200356) (lf 2056395) (lf 2056395)) (lf 3326217)) (node (node (lf 10671480971) (lf 15033171996) (lf 10671480971) (lf 10671480971)) (node (lf 12819325099) (lf 6493992579054663139336) (lf 12819325099) (lf 12819325099)) (node (lf 7047274535) (lf 6789203556619568693296) (lf 7047274535) (lf 7047274535)) (lf 3490133)) (node (node (lf 101715094462613) (lf 9150422816960100646942) (lf 101715094462613) (lf 101715094462613)) (node (lf 13893165191) (lf 8707664920497642422284) (lf 13893165191) (lf 13893165191)) (lf 132507192058063) (lf 1116999920173121560)) (node (node (lf 57728185999399) (lf 131953878499386) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206735) (lf 134150351650836) (lf 15101206735) (lf 15101206735)) (lf 66528440393785) (lf 1116998271643877440))) (node (node (node (lf 11074183301) (lf 864774696439644184) (lf 11074183301) (lf 11074183301)) (node (lf 1974449) (lf 9298113886230101524552) (lf 1974449) (lf 1974449)) (node (lf 16980386013) (lf 9002812838871671652388) (lf 16980386013) (lf 16980386013)) (lf 3408159)) (node (node (lf 14027202701) (lf 1080969471201902620) (lf 14027202701) (lf 14027202701)) (node (lf 69823216705567) (lf 6272559594774731063308) (lf 69823216705567) (lf 69823216705567)) (node (lf 108807751456828358694338600) (lf 8707691962986127622194) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3514795)) (node (node (lf 10671579283) (lf 1134993975838081054) (lf 10671579283) (lf 10671579283)) (node (lf 8560262142083443769540) (lf 96766553096206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13577312605488510795824) (lf 136352529055772)) (node (node (lf 128105521160359) (lf 123158724870216) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098999269854716052) (lf 134151559610406) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 2056315) (lf 138551552344140))) (node (node (node (lf 40134926082057) (lf 8855392002071987912728) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852154901) (lf 9372081009808703979598) (lf 7852154901) (lf 7852154901)) (node (lf 1892581) (lf 8707628905994274553894) (lf 1892581) (lf 1892581)) (lf 3277119)) (node (node (lf 1946361877) (lf 1135020364117164060) (lf 1946361877) (lf 1946361877)) (node (lf 1441187619047669808) (lf 129751768203276) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9150666052579047833768) (lf 129755123646526) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408249)) (node (node (lf 1288063580368977934) (lf 105564391079976) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 100344827885064449117683724) (lf 8707601874500905631764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16846315699) (lf 1135014319756378152)) (node (node (lf 12550758539) (lf 139651802185806) (lf 12550758539) (lf 12550758539)) (node (lf 135254427353238) (lf 1441840) (lf 135254427353238) (lf 135254427353238)) (lf 16846250171) (lf 1117024662070427760))) (node (node (node (lf 1812062219) (lf 954849988058529820) (lf 1812062219) (lf 1812062219)) (node (lf 66524816023577) (lf 76974940848136) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 96768432144426) (lf 7315726437) (lf 7315726437)) (lf 3490121)) (node (node (lf 2080563219) (lf 105563719991326) (lf 2080563219) (lf 2080563219)) (node (lf 46734412161093) (lf 6567806579146423091212) (lf 46734412161093) (lf 46734412161093)) (lf 8389501005) (lf 3383707)) (node (node (lf 1026913085091496068) (lf 1144006672785178664) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1071970524325265550) (lf 8707664924895688933396) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9298276040563618513108) (lf 16644333688)) (node (node (lf 12819243179) (lf 7379562422871689527354) (lf 12819243179) (lf 12819243179)) (node (lf 15101272265) (lf 129755526299716) (lf 15101272265) (lf 15101272265)) (lf 1720444884832141374) (lf 86871619387416))))))
set_option maxRecDepth 524288 in
private def p24881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a5620a840d029d3a4e12f814e9d23045c31486669d1f0f9c073856d086a0ed2746ce291b763412745c5250c113a2636b86d49d0f0f5c1ee85b69d0b1094709834e9d07165426285b29d030c1c1dd4e7f8b26181a6e8c5791ba138b61f48e2c8d7b1af435f866b05cd38e671c8e289cfb03840a74e7b9ad2169c731ce630de135ae15c80fb05c235ac6ce4e799b3e199273bc43b1ceb037c70a8e739bbe045a738c2bf1a1939be72685a69cdb038472c4e6b8ad23912734c13b1c29399e2ba847a9ae30fb467e856d1ae1389621685c11c49399607384350ada35fa731c6f30dbd398631c86bf0df1397e21a80e101f6363a72ec5c71cb715a42f24d0d9a1a056a72cc5670769395e21d83f50ace372272ac58d0576369a729c15b1ad60b92728c0dd029d37b604d8dec9aef35dc7144e4f80e63492726c4c10dbd392e0368069004139262b685a69c8f16346c84e4587da35ee2168d7a8cb71bcc32d4e4385fe0ec2720c6df0b4d38fe2948e3a9c7b36d436e4e3b8b2e166423d4e399b760b9271bc3fd077d38d61d183ff08a119b6337866c9c671c14348c6d70d2138c62e786069c5f0f641a24e2d81c2045a715c5690b4d38a61f68e27885e112a712c5ff1c4736dc2254e218752115a681c2d31a05387e1f88e1d896616a2223c3eb072a111a70dc083004138661d0837c9c2f132c709847a9c2b037c0a74e138a02174c2fa4e11891e05f26b1c14f1ac61bf2707c2c51a05374622083be9b5b10bc6d6463d8cc619ac37f86bf0c7a1af46e8815a9c1b36b407d86c102b6191e337864689b701cc26d4e0b885e0fbc6d681171c131ae4314c6e30c51381e27c8cf69c0b16542c8847a9c071bcc37885e69c030e0419b4dff8cc619ac37f86bf0c7a1af40ad840f089535b66b6815a9bfb0b3c6814de7885e379a6fdc2cf1ac137e616681630846181a6e2cdc50c7937de01c80ef002e02626fac0ab06f137ce21686630d6a1bbc171844d0a76179a6f8c09102a137be0a88ded8122030a6f5c6bf0d7937a606a824a9bcf0fbc6f2cdbd0895378e09d814e9bc3053c6efcd750c4d359e09a80fb1ace056a687cd0f022d377607d8d9c9bb70adc1714dd985aa375e292860a9bab0b543034dd38c7a1bfc33182e28a8b128424485449ba30f242254dcf8ae615ec6e6c5290a5611ea6e5c5250c0937260708d7e8a3b171c2f245198a32147423d4dc7881204aa6e2c6ff0d69370e22586b50dfe18f437e8d889b1710ec6c54dc18282027c0b04d8f87d2363a6dfccfd1b7b0b846ddc6bd0d7e19aa6dcc405099e16ea6dbc6b51b6b1bfc37e4db38d6a33f26d8c1e108f5362e15e8d8a9b5f133c2ab4dad87de112a6d5c3fb1b5310f422a4da78bfe1bf437f8da58cc60b826d1c2bd1b4310b46b48d910de20f1c37986b70895367e37986f09b3b0ae409e815a9b371bd434d83b49b331a7c35f86f90bc91a6634c86f30cf1365e2f28d1919f91a6e371869a9b2b10d46c9c3e3076a130c67e4d918b8235a42ff86f10de61c026c7c3b5022e363634c86f30c4d362e2e08d690de21bcc31f87011b1334540ad4d8785a2181a6c2c5db0b26360e16386069b0310046b94d7f876a1a6c3718635029d35f625086049af717942258d199a321bc26bcc5710aee11ea6bbcd1b029d35d637986329ae710fc22a4d718b4e35be35e86bf0dcd35b61708d6b8c7a1bfc3314d698b8217926b3c14f1acb18f46b1c6ff0c6135860828d029abf0fec2db464984fe0fd408c44ad80c219243758618895712b425583de80ab05c4256805484a311c423a80d904a1357601c80988c5b1b9c35f862c9ab712242844d5782e6355a6acc4e91aaf02140f24d558bde12442864d53811a10926a8c43d077d353e20284d50b7133ee01c809919f60ad26a6c0830131352e0ba855b049d19d635986749a9317bc15a4d47863a008267cc2f3075e0c122dec17519f115162a284da80ab01540c545b58b6a0f542de4145828e0514010460f8c1e000a6a2c4ed084933ee2f985ed0105194e32982328c5f05bc67d46178c2e18ba18ac2f70629350e0b7803b02f534c60b78d309a831bac3244d3f89ca139c21246538c921bac3294d3d82de156c24c81810012093a69dc2f70086126c1884d3987f60f0269bc55b04a134d60b78043093605fa699c4ef011e0792698c24b049a002423181808a1f10f41fb84528a17142c230850e830705b402581829a5f1bfc31e4d2d892617d2695c27d04fe205a1a4c0490691147e23d851f0a111b96372867d8dae19f2550c3ff074a114a270c805101e12cc40844df89c2117c26f45df8336063c550433d8802115219cc33d06720f7a2eec5df0bba11ea694c14100410d2624f818486870d241e983429a4f101c0964d25880e04ba261c6b709831bcc34c445b8986116c2604d23886a0ecc0a68d218d361b8c31a4d1f885e34760a684491a3718cc68cc6f30d6d345e4f584f913dd1a4e1a5835c8c2b18543494d15879e17fa689c31b06f934462ed86089a1f18f437f86249a1b17fc322c6450d7e1c1a14cc13b053104c62778424824f04c41eb81269a170a9404681e49a13042409f81689a0f122c26b4d0584e60b82681c14302c534061ec83d500ee0d1267fc129025601c41464cfd87c610a42254087905209c44d940838106021c2124cfb807e060267cc0d5049d) (q (ReplayFast.packedGroup 6 0x1132783c5031e0d3e7e1a586a49f3b0f541ee81289f370f740954f99862e37227cbc40909a20a242dd4f2b88520f8c1c782ff1e553e5626882890b693e4e04f81689f2316845f94f8f830e015a7c6cdc508913e2e1448f8980e2049a7c3c5cf1f0b164c3024f8380e204ba7c0c3d307b604b27bfc0f902b13df6204828902593dee24d83149ef30f740974f778d221aea7bac105025d3dce146812e9ee30e146e4452b8a221832294c52b0a5235e27b7c56f19ed3db617e856307753dae1ec837e9ed339bc1da4f67857e3baa7b2c03d06213d8e29383769c670db471985fc9ec314943064f5f87ba058a6eac5cf1ba93d4e2c68f529ebb0b547adc5db0c0d3d662e085fc9eaf09e408b8f55879e169a7a9c5130bf93d4625883449b1b36340894f4f9d1e15b47374f4d882217f27a5c4150bfd3d261fa82790de13d1e2c685fc9e8b005c07746998d320ec27a1c5cd1e8316342ff4f3f862e0dba355c4bb0d561b22040c08101313cf6200845888a310042284f3b815a0dea79cc0ad01953cde07d813502b13cd626183b09e6717b42124f31885e112c09a86b51a5e0562785c075080a13547854f2f85fe0ecc1ad86870d393cb6214856d1e413cae1d984c11e531adc2244ef388620bfc77983b28c2b0db429e86150db13c9e06981609e4b17042ff45e59d2a1792791c2d51cfd35fe20284d51afe0d12720c4970621162672683b08b07162423185829b1f0fa42b38433076a363c26083cf1c813c8622484c307691bb608480da8c2710e40708e2d05fe1bb22cfc61308b90f462cf83d09e3f12341884f1d8a660db278dc43b0a393c6604280989ddf3bbc2d14ebb8d5a3aec76682fd0ac60f0a78bc4eb03c93c0e021849b030135be6b7844e9ddf0f2c1994ecd896616aa75dc67b0d5a12cc19983cb0b5138562e786049b930d2c1b64d979aea19ba6c9c42f1e2535fe1ec85b88dff0d6c20885e68de7010418846ed9b1a0eca375c51306d91b8e246830c8a3f147c2ab46e186360cfa36dc033006e0ef236bc0dd07811a0e1c384f906b60db408d86828d9f0ff478146cd84e23aea28fc4e30a3d1b1621a8d7e8d8710b46cb46bf886a3722359c4071ddd1ac609e8ecc8d5f10a46c9466f887638522efc1990bbd0d260d0834886070bcc181430585e60c1232bc66f0cad1a9e35f86a68c231afc30846398d7e18e233fc6bf0cfd000e36d80028d571bb435546738dda19ca343c6d70d0d194636b86508d031b8c34046ad8dc61b82351c6f30d451a1637986848d4b1bfc35246598dfe1962330c6610d9919de33086768c3b1acc30e465f8d9e197a1a6c6eb0699183e375860e8c431bac310445d8d8a1172355c6c308b9105e35884168d531ab420b46a78d5e105a352c6a9082d1a8e355841687a31a9c1e846818d460f42308c6a507a10d36340834c800718440014f158b1a39c62e6813d1ce106160b581849e270fbc22440d78ab6035c1274d7d888235f276ec4071db93c462e78e8a9bd305d46f44d3782ea34da0c0c16f03010c3617b830c86270bdc1894d0b82e6342a0bec16f02f905fe0b7817e82f705bc0bd418b82e2062a1a7c2fb069d0c3e17b830e86230bdc188432385f20c8a0f2c17303c9094e0ba8252849f05d4127424b82ea092a126c175049939fe2e78e7e9ab305cc6ac4d3382e634ca787c1030251385e2db85b51d06164470b4f0d856e375a785c31b07360d1a784c405099e16ca740ce3d0b4d35f62be8e808b3316646be45198afa15d428c4eb581c63ad2783c5011c753c1618d83de9e0704ac09780eb1c953bd62b78ef49e0310ec6f14ef18ade3bc277fc6f90d131afc3444ef588763bd2345c68b0df13bf609a814e9df7144429e4ef98b26361a77bc5c10876179277ac5e501ce366a6c3c5db1b0d3bce34c8332813f027c05280209cdb0fd421d8e6c9de310ec6bf4d03820a340a777c3a700e604a41ed83469c8b171c72246338de618cc0aa46f18b1a170421d85690de13bb61f385670de3169c36f86f30de21792775c0fb02b51b5621a80e11bc519a633386690dc61b5c37086d50b5215042c585110c093ba61c48eac9c2305bc70845d38c5204622e8c5d30ba211ea33dc6e30cf53b9e0708de31a420eca76fc5031dbd3b961e38da69dc71b046f1863b8cde18ea770c43f1c413b7e280847a9dbb041403981289db710fc71a4e9b8b9e3a6a6e5c5cf1b953b2e2e78eca9cab173472a4ed98b521b7437ec6ff0dfa17fa765c5251d953b5e2e78ed58b26372a769c42f0b9a3b4609d82bf1b87370c686c3c9078e3432767c105047e02a4034c0cb02c201a4036813f1a513b361f685cd057e370a6fac31b073637d2765c2d50c113b2620e82d502c53b1e21f8ec588061152761c1051d830adc75fc0a902cd3af61dd83070a113aee06f8eb99d220b9a75bc0df086a3ad62b68d8e9d670ea42284eb1879e16a2757c2ff19c93ab618b83368da71b8437186d29ba30fec6e844a38b76128c1ef4eab8b2616da754c0e7029d35fe0738d7e8c27000c35986129d3f175474f4ea7885e04d47064ea581f6045a71bc4411c6d3a8e15e82e09d4308fc1d380ca9d3f0b447454e9d8d6e1bcc31981509d370adc7454e99851a049a74bc40700e603340658081013200f401c83410d3f0f6c094468b8d7e1a7a08dc6ff0d15044e08d83c90225) (ReplayFast.packedGroup 6 0x35cc4f685cf0c124254848852513e5425684a82ef04da425a84ad095212f20a4801c8a31342400c6605095905209d411a896aa1230f741ea909105da04bc09580331342424c5f78297040208d41038bb517462f1c0c8896a97df2fbc12a8baaa12707140bd509185de0a0c5be896b211f08b40bc8ba49ce7329462081f5199933061f78e7297032e046608ca103ce30f2660c1eb03de30b261fc01701e92e066418c7103ea30825bec3dd07aa05ec01a803f02512d6e5be8b81187e09945ad4b8184c609845c04b7d99822df41338c3aa1170f5483183bb0926422a846d08d15d2079c58750678556419c5f6508d83da07a4616508b803a007c71d508995fe31c40f98c20a10f12540be5085807203d2841c43902ab025c0a9414b8296103c0aa508187da112a83fc4410a0615f42fa507d8856112283dc17102de075a83cc03f078541de2588e5ea0eb00fc02183bc860f0c1c1a24e1d812e05426b7c3ed072a35bc70e5073885a1122838c3f5022d36a61fb8da8a0df10441b6506d8d5a387a835c7050d221baa834c4910b01418e1dd9063077d419e126855f0aba181a832c3bf07760354831c04101dd41861d384d3068d12be0c484ae9c7b169c71e85fca0bf0df41bd83db084205a282bc4e7069d414601c803d0779351603580a70185027e084809e9a5307946998d44813f027c085c10902ce05940858d28a08702840538020a08301bc03580209c7f181c71f86089b07176c6c1500980ea032a794c2ff08521a4c3428f289e5f050c0b24e5f87ae0f6c1a24861a082397c1418f2f10ba410c430856d0852038c1da84c10dbe1a8430b8f5690c30a0c43087ea9d03402441688190b9a3a02822c4710b090d0e03a8342a087218444e504190c24102084c13f0212058a820c285114540b62b786aea0430e9c06646ed827e1bb280cc1091c1d404e2d38e630bd1397e4308f2f113d218680c886120263cbc141826d1cbd39d609a8e749cbf20944f090211cbd406680c842f05063cbc430885d08961adc2608e8f10454066809826d1c1703ec7fd4861a0260a14141826d10c2406441480fb1c1540661428f2f13d9404e141828520262184822501384da0a0c7979019208640b4411885d0ada039c809502d859a1ffa80cc2831e5e2174816828504da41042b6843501ce414480c8283205a415c820505d897a416e030861d0d9540661368283050a40b4797904101ce15b421a885d20a23a3c350863b01ce10d442e905b13e23d244f782ab1cd2406282dce8f0982416635b8daca08341044114e7381be10bc7398e68a0ab0d2c1b850519ed22e7c2c58e310b05404e412900920253d3e1f38f4ea09f0f9c7324fd1883e1822430c86111c6038c3fc486181be039c4304f2f850a3f4482788a28dd70e441a583170dd53c761c8834b1e3a3cba827c283050a40b47e890411051412e05481649fa30a0c136904f20a2208c82a904b1ae60f547e8504ba0a20a0c142904f104615b4073902d2095415607384350ada0f9c82a505781ce10d41f3826d0ada0a0c82ad0091ed1414e1cf8456909b0f9c1f8884ca0a3413c14187eaa09f410c44e902d01c62d52826c0fb10ed412e2c18b9ea0930b2475f4455a09211541ea83d71bf1184630885a8a093107420d82cd1ebe411e1668606a08b40b45aa5043a05a410606f8b54a07f0b240b3503d87fe0e9422c503b81c22d5281cc4b3181940de09a8eeaa06b1ab42d4503389f2171c2f3503187fe0e8c22c4e6f9cde0ec2817c4710a1140b614180f2a05715a472250298d4e1be26cccd990769409e27f85e68687134c1d38342a04b00fc811c499030140664d2858d203140862b689e090bb0fb442e5019933a40644cd4d0f81f6343c775501f80820c5280ec40d089521761f383f510b9406e2978222a03315b480950179fea112280ac4950301404e2148f68a02315b42188f68a01f0bfc1d9500d8d1635a2740ce810bfd402e2c689e8a013163441650078b1a27c2802c3f50d5a18a42d483cf022d400e07d890ca0030e7422b48638ada15a44314fff827610ec0a84efd885e3bf27fecdff05c13f7e2178fdf1c513fee06f8e0a9ff304ec0a84ff78c5238b27fac6fd0d69130e2618e8e81ef37147ea40f381ee00240794269876a1a8432b82689fe71014267833e9fe310d47ef8cfc9fdf3c6c6cf863e9fdb1a943184feb87ca3cba7f4c0df04f2382a7f3c0af06fd3f962e08ef49fc7346c6d64fe181c210d46d68fdf8d6e35d477e4fdd873a149c2ab4037806e0c527edc2fb08493f661638fd78a4a34427eac42908913f4e303860b1d5616ec2ec85d70942122c23d4fd1859638c27e7c13d057e17346e14fcd892a3f2e01d81809f9316342d34fc78922138c23d4fc58596181a22ec45d0cea0c0a7e1c4d50b753d9e09e8f669f8306946564fbf99660ebc5bd4fbd89a216d27ddc3bf077617d4076831189260c427dcc0e71de53ede09a815a9f6b0c8c1ef4e4d9c9a168a7d2c6ad0cf61a042d4833701f209b47d246118c221b9a7d9c6810e053c1e2458d0708d6160228cc497061907461f38ef0839f173c22083fd077e146430283dd1e0e04a409581d1039e15427d8cefd1a36112a7d7c6e71f5b37ac2254fab8a060c427d4c6ad0b4d3e9e2ed860c9f4b016409745e59aea367c2f24fa388220d827d0c6f91bd6))) (q (q (ReplayFast.packedGroup 6 0x394c33184150df944c62b4912f89f2178a896c2bd22573d0420a8eeaa25334bc6da815d082a3d02893c3f504fe16a288cc34b062e4462892c58d136d28b62b4856d1459406e237817308ea406a891c1e508c20602890c2f907bd447e233846f09ae41ea787c4410b9e020a658c3fd01d63c3a2c4c3e70b11080e10382030c190c7e0538237030e032c02b831f0755324e1ea83dd19fd18ce3198c9303ea079c64c4c93997207bc63e4c7798ee07dc0f48c9298ef32c40f88c769f37118423484dc81b7040c06d4f8f87aa3e6a18ec0a7063a3e3a879d08702fa12642fa469f8b1a39ba1e9c3d30d3d334e66e8b8b075e334a871c07321e6438a819c2b920650c561a38341091a0c5288ec407025204ac03b828ca23708ac4b34e4987ce392239bc4310d451a6639b87390041019e397872d0041019634c83328003019400080668b4b16941e385aa8b1316242d5507785fa41da3a9c7450e8e00823a8c7510ea60082737c3f108620bfc2b68e6e9e5f0b3c7974dd587aa375288cc58d0b9a144c7194bef8b9e181c71f83d517dd445e27c84b307220d2c18b8614a0230fd40719010a22b0aec453437d815a14b41be46e5877e1afc2b182fd0b561b941995009874e4022889c39f08a60f4c1eb837908420582807c431201d40ce15d89109a8b08dc6a24f2d886e40ca790c3ed1e593bce1f28ef29d9b0fac76646c38ade1b0a1a6c4291e410bd617a834c9b1704d46c54313892e0c4a888c10502c538f60428e3ca12700d4849484d87ea2132887c4011d5544360828e0e8d7f0fdc35f4451887e11426bec3f91af9442e2e682bb1e813fc60738ff0a213170415e8dc2a20f0e2418b836ca20b171c09e86a49cf7163473d4683869610dc34151039de2105477a51018286058287fc105025e370472550ad869642b287ec2f90812164c1ef50fb8b9a1c1a87cc2cb040143de06680c3015a0eaa87ac23b019943ce236846509ba177c26c50f18ada15a43e74d998ade3662877c3f7087a0eea876c2fb05f20e7c0568378a1d70bdc17c846d08ca0ffc1d2833f068201d426c50e98ace33ca873c2cb05dd439617b847708ca0ff42c083baa13b1a2c2f14b6196b62e2412a8b60955f1c7c2598714954f42743e945df874e434a0d6c1ad155e177c60d81a5154d438e17b82f9080e0d1272fce5f1a49438615f8d88a1bf0f3c0ad50dd84aa436e86c8c8903ea31ca86cc1e703de32a286bc5d50849435617b80dd01be0ef41fe87128f6f0e047f987a78f6e0e141c787a68f6f1edc1c487a4a1a70bdc17c8073080e0d02868cb11164a07ac5804aaf835a2abc619819318c53fce17b82f91fe53a762148e9d1fa9433e1fd83bca19b0a1c6e350cb9b26346e68d8e6881ef03dc0ad5071812e052a78ec27f20e11b8618b843907e60bfc07083b31de61a5c08d8f1c87330e6437046bf887a0ef2189c3b9062517a61f486be8bc7178c20685e8a19313ec29f4dc5889a37140ae4521807a124c18a43498a42146c23d416b82d60d22863c13d1dd52a761f88a9ca18b123c0e690bb806a05fa0e0c1c12175430e254818aa1830d2c2e08706a17f12940c550bd8276395a85dc4a5217301440c550b7857a0aec47e4ed18876171c768404b8096061285ac135085e05327eac3e31fa942ce25e90b18cc2193a857c4090b75412e164904aa15b0c5c1c4836e8f731eec3dc8020a15711ac2b98d06a153098412b8c2c823b0474130825718790476622825b197d013e5aa8bb304c22fda019c04f023a00ca853c3fb088215e41dd50a587d60e24224507387d641ca851c3eb089d1c1e1c685130e0a17f41e383cb08923ddc1b647058e0a1c1c3488deb06da0f1422450a187fa01b407681289bcb10bc6f2509587d60e5480b4f2989d212542844e3d80760262552c73d09661cca54fc58d1c790066005801901312a761c78f28835b06b40d3819b03662a720d6ca9f035a06545524a9fa12a2a7a019c03300f1427e00d800d013142763ea84b30f551f0e3e1909d0f5a0e4c3d2509d872a0e3c3de47c38fa61eac1c587c29e430f8c79040f787c603da84dc49902f909ae2b6826aa0cf21841484d2d89d6355a62acca5195a096412b8255197a2dec8128c3897df11042be8d2d07752df609d86c48caf05bc0b98c2a84d73a3c07386a10cae09aa319cc2918aa07ac61b460995e231540fb8c36840318cc8338e310556173c3048e7f04020bbc1488b7d17de13ac0f28d5719be001c00b84410be617c407a8c7f04b6424612e8b9e98ff30e457981f718ad2fbe71886331cfe0804177829116fa419c15585cf0c1231fc4ae8179187208b4292899e840318cc84890670556173c30482ed04022fbc6a1908721332b8c60881f117a12fbe5f7895d02f209dc6244bef99220a5c5f74633846a18ca845c255176532466468255185518ce84890671c620f546b982ab0b9e1824177828310c211046488cdf18fe20644ce83f50c65337e69984eb1a16109263fcb2d052e31fc615825d03ea32742f78c9a992311041ea816f20ea06042308465211518ce3b088190ec6224c06f908b16aa11843178632965b324465781e703d607a46268cdf1f9a2cb284bc23505dd422e22085cf1c7615f484585f48c6710bc5ef844b17661adc12d81f30c6542560d08c16a12338c41ee90491cfe0aac8338e3107aa) (ReplayFast.packedGroup 6 0x3cd44d3435399620082062ca370b3a03141a98ded143e13e42b48c1122a230526f6ca3707da46ac35b8d9f226226a22a6c49309220eea1a9c353018b476451b854d04da26bc09a8233146e0fb48d586b50d6e1ae46978d750d5a206c06283fd00e209147c4812f01ba03e485a8ded02b1197e06e8efc8a9b476451b89af046628dc1f691ab0d6a1adc35c8d2f1aea1ab440d80c500e210ec09a856902a23d5404881590a9a26a2062c43b026a16741468f7f00e6393c32f80c49eff15a44af91b1134d37c61198df09cc31adc6ba86b51a5e10ec09a8073018a04a432fc09b1efd08ce51b89b523b204d472b82328cab044419b4233946e26b46d4823286a728dc4d84233846628dc4d7428188760a02160c3d907aa134c8b7428189fe387473085e684670a0451b823313510a0651b89b484670d4c14a91d922da04d41f691ab0d6a34bc07d815901363a9c35c86290d6e35d42168a37236e0a044af8245046640244d3423392be091429883ed23561ad4216838f17be301c11983a10b823e7c4d5423384660b0432f86549fff0e9c1a34df1946e206a062c3a71be203121a9d1d9146e26a41f691ab146e264c35b8d75026a171c1a98ffea36f04d46f891b6a3b328dc44a51b7826a03ec08c815900b2153604d80c5018615348db51d784ee259a8eac6ad0b45474603891d0a36309dc8d851d38df237ac8d951d1848a03326ccc4331b31473e82180c2a39b13cc86881f103ee31ca8e5c5671c8938362168e0ca393159c75651c7a03a3d028e2c0a10185387621c8e1ca3870ae46f246898d120b828e0c097103d453e08c809b229d46fe06e9004a30b461435b516d8a1645b460843538d6a1adc6cf8352a37b10dc4e451bb8806467a8dcc1eb0bcd162617e8588a36f13fc04b8adea2db13fc27d89cca00313ec2f14dd385fe45b47cc4523845e0b9a022c3090db6414483a8044873b374c0ad4377a002148c1ce841908360ddc1ec86049f4718dc31d86870df63e8a8dac27f104d3e661c18f98a3670fb48d5518982a205641738091231146c625c85a4946f0b6415a497d886614724bbc977146e12e44be4977896a12cc4bb51af81ba3f7a8d6c3a50a1d46ae216844aa353167489b51a783be0aa289cc56904e60b8433386ad1eaa44e42078d6c9eab0f247aa50c9845e4322344c6891ad90d4e21b86a506a6179a81ac3cf2069469616c82aea3470ae44d146ff886e1bfa8d0ce6102a1150e27c83f10966150c2f146e587e210f41fb85ab0dc945fe31d86fb22753ea60a780dd19fd1a2633383c90d111b9637286351ca13db609a83f704e634146b686650cce0f3c6ba86ad0b4e45fc0a7456b89660fc435685ab0796387a2b2c0dd0251039611882e6812b10e409a82730b1a0af47d48f6d1a0a369c2b2856b01fe040433186650cce172c6da8d750d5a180c0a781510b5212740728094a33f0ea422c4ead87223ab204ac0950b3d466e1f3856d233546762b38c14a33704d4362519985720b828cbc2b91a0946561468e4e97fb09dc5fe4979896625e28b6d16d2321464e17f91909d5b10c417f84b31d5946461f384310761463e4f78e9f13d54636249830c9d5b0fc47565189813646228c5c22b05bd3ea615e858d22660b841e48fa90ccd409e21b9026971b33145c6825b189945f6139813d057245f41e48d6ca2fb0ae409e82731a0a35b434486669ddf09cc72a467f8cfe210a756c3b10d3a130433e86df1ddd2ff625a85a48def13bc1a746898d5a3d5233fc2ff17f90d8e8be83628a870c5c1a583910dde1be437b811b0d1219fc744836f06c23ab42a1809b012201648c4c22901853f5e1688fd6a30f0fdc6a84d4785f2351a8c2cd9f0bc5460e1948680a26f0a3c5fb4f6d8b1a44ca2d5c6ad0cf616ac7b68332980b44dc36f4bfd97fa1b8c60251818d4618fa8bfc0dd0ac635428bec2fd0ac643ba26bc48909ad45ee15e89f0a2d745ac4ce44ad82d601242565179857226728bbc22b05cd45d61708d6d22e7199420a8e02a2e315f41df512b9a5e36d48954d138736344a8b7c075068d45b6348869c8da71694369853ca2d709fc6b544ab8956062a2cdc46d08ee166c890501b82e2406a8b4c46508da135a8b3c46708de05c40b784d703a93da61f38f68a04301cc81051659b6a180a7bdc0431ef53ce61cd8f38a2c700fc80a50ab81aa094a19dc33b215643ba817c463205d4586699842486cb13a40f2435f86be102c1b24f1f933a0afc4f84979896a25e219dc33b1e3d457e27c8cdaa157122c8558580a2bb0e7c1a7515b88c211c42c05151a2a241a28abd15717e545662c6896ea2af2d440888a96a28f45448a3515584aa2dfa8a9c49109260f0a8a8c46308e214128a7c059019545361c2907ca297091c1775149893205fa8a3c4910afd39c62c68e70a02309e480851458112089a8a1c3ed085615b479a514183ce2eca7a1c2bf1e8544fe2c689f6a27b1de43be80209e6b0e3c17f8f35089144ee27f85e29d6b09e475a504588c2411275ec4b1068d0c7e1fc8ebc80d701ac18f4e639cc61692738c0fb1ce142de15c89a4a06742dc8198922a2730b846b68665082a44de6cf8e5a9d6b40441e78eb4a26b37343064da5857a3694896cd2f1b6a44b2899c2bd1ada10546d34fa38bce10347d14da584fe369275ac4311d690b962c682bd05ca)) (q (ReplayFast.packedGroup 6 0x46a42d5c27f10490c9e18e8327104e03ec13f8ffa864f0c7471486b71aea10bc09a80c5064e09fc8e08150864f38a4360866d1d360b8218ec0c5064e0c742d5406b846e01c465883fd08823b1c87b90511e1e041c03545ab9d8e227a18ec273064e0c7410183f1018a22842598d6f072a18b41e586b90d5a16ac766856d113916ae1f8844107fa16aa189c04106250ca607d83f10b1a0af489685890dba189420a83290b512a4e11782e286430c8402b4327864e46a2324c39507e2110475d462d872a113a266c62d1c3d0c76139831c866307640e984cd03010c9e13f87ea863b0314770889f018a0c9c74f91d9063a229a196c6dd238e1b9a193c327018a3b8444f432791d246a4038820307e2055c19390b705ae2a4c4538d7d0662428c35a8db52216224a193c8e900e2080c19280c50b3a173c54d8dcb07aa162c6498327180601041898fab0bea1104187432787e20cb4197832721463e9435c43298c923d041948fb29d6307cc57148e984e623a2720c3bd1c820efa750c31721461ad408d8f709ca71ad435c8d2f0d5a3ac40ad4e399c720b82728cfad0cd538e66b690350ccd35f62c6898d0b5210347d7498d8b1a3b624b0c03f02f523a62ce8e508b1309fc07d83f10b1a44b415e86dd0c4a3bac2d486492306190218ed1b705c1080e06288e91d8e23a40628f6d0baa25842c48203131a38e481087730eea01cc06284411962011411b831d17530084050c0a10106030a4c6c89f204204d42ce80731d32037413980c51afa1104022817f22f60a344c68e4f15222ea407c81a51ca526368ca898c840716244748961018a38e41018237063a40843ba87731d41080e47489610b123db471c80c5040640868cd89e0840717546be820312cd3c3e22085d5028a00842128f0f0116030a750c073088232c402291c500410c76039831c9c73227c2c4c96111d246bc8ef8e290b121ad435b86c11a5e35d43368ea11c521ad46978589026a0fb420380731c7205740ad8229013603e406580c302520e0404880dd1a3d3a8615e8ea10a4627da750c135080e01cc750823f2042026c0488159216a03e42b251dfa3b2229c8eed1b71a09476615e88a6a36f0fb48ee51af91d225848db91af0b1301cc2c451af9c521b0433686b71aea1ad4697842f235e04d42038073231304a407c9188a36f09cc8db8bf6a38b3c3c8e251b792c223a47b680c51d3e16748db828c808b101c0768044a36f0fb403982371e72228444d838d089e45be8b786c09ca30a345fb420380e616740c6827d051a2a44727812707ba03b40bf8ba9032606945dd820317a925864b089be9b7b39441df496191d246dc03891d9112e271c4b082bd04fa36f28eec6630cd6471e6da8deb238d476647491b700e23db406288971c521b04336896104fa3a7c8ec51b7a36e47726decdbd1c51477644b89c7057a3a328edc58d1ae146de7b688e9018a3a7c8db812704da225c71486c10cda476629189c0a36f03747ef8896863b041c18e4f7f8186033404d838106dd3db64748f6d1efe2674039889f04e60ae409e84071ada0b8407c8665025235d48ccc0dd1bc610e44e551959a0a16346d391358cca35d474a4f7f91d23db403983ed1efe44d48ca91c30b1309b42c48fdea32b46642158273232946667e788a6a32b395446d513582ae0b5c4d282bd17f53dfe89a813d0572465c7468f7f0c7944d606285cf11d2101c2ce88930ec21d8c746919b1fbe0adc4cd80dd1afa11041df8c930aea44d28c7c135085e451a8b7c66d0a4545b61d38e96a2d70e9c6e583dd0582465285bc2bd216d3db61398f6ca28f18f41704f6d937e0fb44ca91c3112d3cd62068f6c91d33cd447480c5087e2a8440e4f3584fe03ec47480c5087e2a8479a8897213b04d46b6500985a238c279ac0c5087e2a8415b82bd138e38c66b983d51c6137be2b191869aa304d4526c0df1a1d23a66a888251aa20fd413f8def1b4a23a406f81351d4a189c6ba814f087229326f7c0c51aa237bc1fa80fb0bc2463c44f8df1845e1b326f7cd5122d620926a8cd511be23cd46f78e8d0fd53cd680486c10cda09cc79a500987da38a42258f7f8856226279ac0c51d3e148c4134def857a20b26a8cdf11bde3542783cd2f1b393af612290089bdf3c1c35b8d750d6a34bc75e8819027a0ae40ae809b1a561fac03a8237085e37ba783c3ed1c52112c21587f09d7b1b0433691991031398618d837c9cb3038c4734df184fe46a26f6c2291bdd35464df881d04e603ec7fd889697fb037404890b4936b106c30340c5946e03144da458981ba049a2a1d0a1004108ce35b8d751df9031651b89a9018a28dc6f885430466159c2c48d511d5a26c22c4c567080610dc1d28073136213e45fe83d31d7a16225fec3e70ace2ff22c4c3d3024e0d0413685889aa328dc4d34bfd81ba427472c4233846628dc4d64a1f97fa1b7c6cf91308a8703148dd8df086770c5c1c18334846728dc4d48a37046603142ce85430a1e0e941d48569134e26c427c84b31aa203b419d8a1e9aa30fdc6a88f07143f302c8a88c088a87143c1d283a9073e15a421b8845107a150c42040c5946e26bc51b89a9018a287c2ce8a370ad230548a38c1109f226c250fc0c5146e37c44d483ed112a46ac50f86b7098210b41f684071cc2037472c89ac943f0fb421689ad0ace) (ReplayFast.packedGroup 6 0x39fa700c2bd13d137fe2968d0682bf05740af84151a290d36071834c9be3101426785b30b6a0b041454ded9cfe27926b7c5111a0f0b447d34c93871a43225fec38d08992ea626885ba8dfb1bf43314a4d9a5e36d43008603082a437a514c2bd0cc619ac6ff8db51bd6407468a4a278b2a16ea510c56f20012876247862e942b06240ec44c7898e16ea474c5c10bcd132e26585b490db199c291485f84f2206a196c3ed065921261cd8e60908312c477d483d885a39723bdd1650d691dde6158c5703e22bca374c46508ee1612372c42d1ad11ace68c85e68c8315a42b689e6876310a41d8462b8b8e189627d85e68c2b09cc71544d389a60cfa2d3c3ed096618b41ca86b9237e3aea2d1c6730d9108ce21782330891148611b91ce840739341da41cf8ada3ab2062c1071c3501ae06281551d8e189403589a9039e1114101806b228626b21a1c4c319f90c5625c82770b51073e03589a902aa0314220844504060fb4035838f0856112435b86b91aea1ab418a81cf224a225409a85a3096212cc4d880c500d619042ea912502aa01c465883fd08820fb4122907b0dca158c2d3876704da3e2409780ed020e2ea20e7c3ed08561114101838f089201ac06286b90d5a1adc6ba86b5023634bc2e78895026a073c4d884b30c2a168a0e7c0c500d60554222820307da10ac1c78449112a110418a80710d6e35d435a811b048a301c1d089ab0ece1d9418b834b039e2ff47bf43158d721ab435b8d7507fa0c542b183bf01ba3bf444a4315a362257a101c06b135e080c035862b13521ba41f6806b08560c5422586b709823a3c4d64315885616740aa86e9062a01ac892807307da22fc1c984490d721ab441e826d024e0374424431580e60e9c18a824506863af426991d10d66148480f8553093608740eb4315880e0a3474c812f07b60c5402083408dd301ac4d4806b224a05540398cb1080e0fb4062842b112a112c35b86b91aea1ab437285631a96169c5f682571df91b96220865f077d080e03589af02aa01ac1018073134d080e03589a907da01ac21586e50dd2080c4d3884108961adc6ba877701ba1dea3bbc42b07da1ddc225484180d622fc1c9884101ba3c8445d48499e4226b2420c3ed08560e4c224877782aa01ac2ce8f89223a09b43bb483d9c9222ea3bbc6b90d5a1adc26089ad0ada464483b85a484071ba421583ed0eee0374101844b0d6e35d43bdc09721691dde0aa80c508820ff421583ed0b9e01ac7c483bf04da158c44a813508961ad435c8d2f02361ab430a85a68dd305542ce828d024e037421583ed00d63ec444a46e582aa01ac062859d22d6269a33fc3d51ef119064db8ed3132518562c583cf0796056c4d482b70c1a14442968f711355168e2d485a304ca053a2b2c0e107690f4607d83d0899b038477e43d184f23ada1c8c00b003a03ba0aac06b018a159421f8ee11542055441f8845107a0e4425983d110921334420839f0a1e19fa266c4b307220d2c18b851309fa18521e8c43f154220f4770884509660e442e78d731b52115c1ea8843073e181475688410a22158c1a583170bea13cc30a4155840615941e880c51dc201ac3208155144e28842c683f504f2037c2668ea482ab080c1fa81548c831594062843f154218ae03589a687a30fd407d80c5087e2a8409a806b0b9e35cc7188da908ae0f5415b839f0c0a3bac288863f0c82190c32384c10c521a443158a15143a286c21a80e11c5a0c5c1e883b48c570fd44d38f9914520384807456580d6206c2b282028c4b01ac4d7456580d626bc07d8fe8866f025c4d4415584f2037c7528439026a189c6ba815486530efc1e183f91a750c9e1ca839314290c7632d829a84072254035c203065212cc193831d026a23a41f880c500d6159421f840308a60e041cf8337057a09cc71c4337826a274c4ef8273233610e418b86e513d101ae18e8203065212cc29888e9064e04d41f88325018a173c7638273066e38e43ba8773204201ac8bc4329864e0c74474820307e2031419485651dc227344fb87770ef602522b2c071026a09cc3128d6d05c203e41e7866b1bd638a481089f107fa15942a04625826a0af48bd842f1c523f7c8cd86b50d6e1b0406e89e91a5e35d433683fd231115066d3913505c10ca6474823711d20c7419380c51d8e09cc038820307e20c942ce832913d6447c3be91c32336267c03589e286530c9c0628ec704e63a6c18e8327026a16746b682e101f219943358d751bd638a481089cb07fa10e47d4432784e603141948327063a04d410183f10a8218942598e388c4b150477083f10c4a21b48cd858d1b4e3cd442f4625826a0fc452645419dc20af4312882d096604d41f880fb0d9a037c1148ea5200a18ac30b86410c6a19f437481590296150470f4625857a27da194c273064e0c7410186250652463c41243299d4e0ca44f84625857a45ec705882c864f080c19280c50b3a173c19385310966189421f8c0d09af166426b8d070be918961398203063a03142e78327066e0fc441280fb1be10cde6b7858b066d150604d80910796030c06480591c010cde259813507e210bc71483951ade1ad435b86b90d76394c1e783cb1a5e35d433d8e89056e056419b860d013601642888ded0a810c9e06283271dc246d406283271dc21894804899e8c4b35ac4134327864e)))) (q (q (ReplayFast.packedGroup 6 0x410a0e8c073080e026c05189f711420fb40e8899f221a242c8678e2701f21adc8f7812883a32284769815d8152242a051c0a302ba26c488682cd08aa37e44cf89f513d627cc8e981d084fb38a413e86bc82bb22840ae89eb085e028c0828d03133e04ec29480dd029e35d435b8e2913e6164c2048f23061227d2294c1051b821de43be85291c9604fc72ec0a902c114a676e89c107d60414450812704da3b046f240b9820a370405c8e4a861346ac77d83eb13823c1418489d883a3228421d8e5c82bb087c051c0a313d605744d88ec7146d057605189eb1142242c09a8ec713ea36a48c889e3139a039c0ae899f1b0a07444f9415d914210ec81e839f138227648f48eba814747dc05187790efa0b2c10089f502ba27cc8d986b71b3e15a48f585e282bb0b2c14384091fa5028e8fb88a1121610bc09a89b1014603740ae82b723be3e9c29689d9029e35d435b844d06130e144e6415d81ba228421781350ef21df47ef814f13e618c46ba84091a5e1adc7db815d0792026c8d5844913ea0e048f98e7f0a52082c75581210195028e4d8890b014627d418488a1026a47e48fa89f30812374475589e304da0a244b48ea91aea19948c551f38b9e22847c291f2a3f30c2445087790efa47c48f9ce8d13e547c62948f868613228409a82b71cfe47cc4f940c7a3e22282051c90b0146228409a83e31de1028e4d891f71216228409a80a3056e477c7d3852d13b227341c291b71df5028e4f183fd114210bc09a863d05c20b8c136822923f218fc6978d750d6a05447138efb01220fac1c089c100e627347c0812d018e0e141a081070206276418480a3227947e6450842f026a18f4170826d13c60ff47db80f9025a01c41378968a36f46dc35b51f79216164c4f991f5914204d48f9ce290d6e35d48f8ce1d139947be6ba865ea3db01c409642e581f609fc1724f2f81523cba8f5c4ff139947a61a591050d2d479e2028346936b164c4da833c830b061485884ba8c07163430151e585a639fa1bfc2d5015e183420f842306fe0f6c0b44d258b7a157c212407780ee34926c6c27b01c2017c6c64f698ada09e47b451e39a6613a46a9cd5303c9400615c89a09b370f942198d9b2001478612a8ccaa1e312cc4e24a498ade29223e6d0f10f99477e15c899ea3a347445d24c1f83e2307a8e8cbc303da2b4a516ca2d146a15bc51547cd8f9a15bc3f24f73830e01447b940c5820603128e7c58d1c91471e15e81350b82369c793c3cf1ad902de082812f21fe02dc79351c5838e3842163c2c704013c1e09a8ef11d520f2478386309d5310d47544fc388120a247e151c3804e120419783af060a168e2d184bea203041488050f7823636d46e483cb0bf9189621d8624a0fb43dc70e4f4b9b3e18aa68ccd1920f93b262e38298995f32bc17582e9195932be66882ed195d394672882e2843f04147648ec481cb09bc07242098412087c2ab4e2387da388c8854a298cc628a431e8db5078e3d2a686cd0d1c561ad28dfc27f1ca946de6ba8e1ca36b1b6c72051af870a41f47f486b4a35302a40b4445d85e611728cac2c303c9454e8a983c3077e0fe47b25191880611625d8c25b04be2ec202acbb317a207b4571405380aa062c02983dea31f07bc5e8518997a207bc5d9518397be31fe57181f318fd45ae5fd82eb17bd459615e8d669d2f091c74b42cd859a08028a2c5270aa9380e082812f21fe02e605c813f02c11a3627c843b0b821bac701868c9b1b363475d4fb1873e3ec289ac107014a0582896c2e9051d447e88f826104b6330a88fcb8b04aa2e0a0d2c193034a319288ec4971ec9034e0698148a22743ac3ba48d3885210ac21788d289b313640d65109887210ec52550f7882a179a870cd750d6e113250fc569143d08ce1f68232a19f0fb47984dc5826a37126fcc1050b2637e20bfc48f02fd42de7c480710c5e074a85ac2c905dd3cce2f98f32a07f041481f507f8ab6093283dc105209101a608280689ccf110483f8e670be941de241816b060619cc32550679d1e039c350863b029540d68a281e489db13b40f246fd8b820af409a839d05c60f3c37e503387da113a1b9c11b1b6a0dca322c2bd0b8218043228eeaa04310cc7874def887635d46cf8f010a3a03746f744cb8b2a164423d8d790995407e20485b6a03b161c8678580a01f0a847d58253002e448a621cc2f1886066c60c4b5d96ba097c623500985b209cc04346d986921542368c0df1acd102e36886d9023637ac226844f08160f141b64fe988563e7a7ddc4410b9e17d27dccb9f19ba098462d4fb381a603ba7a6c2d900d50dce1b9837107963d327d8c0ab2226106420e83791f5f0f6c0b04fad891213727d5c009000e0a840f2847104a53ea6012847f06b20cbc1814fa5850e42ba7bfc3a91e793de609f90fe9edb164c7cb4f6b878e36427abc27105c13cd60708d0e9e1f03846b3415f857a057a16ec26f05b9343609e85cd1a1a113a0afcdb51a5e057a77dc42d08993b6635b8d9f085a18aa766d067051d3af685b90329d170b2c74543b187c60ec2160c3a705813aee1f2900e9d030fb47404e859fb63a1275bc3f11d753a6e1fa8f569d3311047dd4e61885a4422729c3e51f71184e1f486128dc30e1c3704e4d9ed6182a359c42d0d6538ae09e8db51a5e17348704e1b857a144c5264e0b85a2) (q (ReplayFast.packedGroup 6 0x11fc031899f178625a429c9023179e01f40c681b903922ed45e3849f0b4212ec3638d41009602c459e407d806a05ea031d18f21262e8a021d09b204a12648118fcb031a008c02180350c36267c4ec91c5036a070c3308bcd16a22ffc4f59157177a05b403e82f30092018c30c860f019e34f45f4466183e22d145e48bcb178e2ed41978fa90222012433b861f00c5186e0c68abb12d22b7c56c8a75238a06d40e1848715ba2b3c56b832f093e012408880630c36187c181c6730cc20c0c27e84bc949b0ebc601454b8a96356a0c2c49f0309276654b81f1151511f6812862f08fa12544ec49f7a16212fa4ecd1c5004a00fc4ec817b031a06d42d181f1181227ac5de849f0092416c25f45a3979a2f2c5e48bb51f520cbc24f85a293eb17bc8ad850c93e7070c2da49eb98120cbc5ff49d993d600fc317848f092a05ec0e189d893d700fc0f88bcf0c5e123c0bd8bcb0386278e2d08bc693b3303c7c88c08939b273456881e7159927360f989c183d22e8a4d8c4710a19267e4cf81f703e22f0a4cfcbcd03d22f6a4b4cad315be07ac568412f80e204ba485c0e11b1d22861388ffa904f34d41e0477da36a04b23bdc2bd14991de6380863f0b9a34546ce469d8576379234bce6b1d751a4e02190788cfb10d407082b91acd197e09e839c825f10240974617848201c4061412f851204ba25cc135073a0b8c1e786630cca36d46ba8e950bfd0fce07083b286df11046e88579214e17d402083108677028c41388a101be0d8c450861713d610fc1f989b1067a2a846b98da908ae27cc4e083e113c60e041cf89cd086a276475d82ff06960c5c34b869d1de6046c33e868709720dbc19d869312d2026c02c80910482030a1f9c3630c2e27ac21f80a3104e228432f89f7154227041f9890b1c6236a416989e3139a267c75d8d210da90fce1b1865f13ee028c41388a10ef21df41f982b71cfe27cc5f783d113c50fce45081350146209c30b89eb06c610fc55089c107e609c4687465f9142028c413865f1216273421c91648cbf028c41383630c2e27ac6c089f304fe395432f46178146209c450861713621dec4cf89f513ee37e44858eef828609c47fd8de71cdb03e415b91a89bf30af475349f58c2e1dec4cf8df90d7218a435b8d751362028c41383ef114210bc1388ea5022e053c48580f902660b4c8d4477b8146209c450842f0d7b3f8c6f146178146209c4508fe31142185c4cf8623885e378a30bc2ab06c505363bd8dac80ff01ec03f814c86c7028c41388a113ea10ec1b189e301c20fa430b89eb23561adc6ba84c11b3e3a540a583b30bce0d644e640038006188c04e40fd808e03f408a46179142028c413836313c603844fa8eef13e6159c73686a10982185c36f8dc513623bbc4f986bd06c6278c45080a3104e11541e8890a8d7b27d41b189e31142028c4138e6d0d361bd42b386bc9ddf273445080a3104e0d8c4f180e113ea10ec81e8f3d13820e041cf89d9069613fc7f54e6b8d2e046c7cc4e618b263d6a36dc0a9013e414436d80c286c727344fa88a11cc210ec27f80970a160d8c7354ec19dfe179a1b1c6370c761a1c37d85e70bc610441b14e6b9142025c21e814b01ba1afc8c38aa1223a2b7a730c8a113ea10ec051882713d60fbc4e691ab0d6e35d46cf84ff20f9393670e8415204d38ce09a8e1c9bf3028c4138dad1141159621a85649b8b09fc7aa8f1c9a9f14b47e88e4c8d7b3bdc4fb414d886a03840a644d589aa479a2a1c5931a9d114e164816282b3164c7ae40b9886a04ec36a85cd1fd9028e45080a313ee056405c89f50b82114c4f586c31cd6278c4f9852912160ff416c82af1ac20adc14e8da117da158c12f825d04b22d545d9854117ee03b42c5828902fe16ca294c1351cc1114e2298da913c5114e05189f7017227d42e08159114210ec77a856f078e362c6c8890b056e0aec6b0899e817322840ac80b91b0227ac05189f7085e1024229890b057a28a47f882e113c609b41378dd112d203740388efd025e18c407c85219a5e3eda229c8a102b202e46c089eb014627dc2178f2f133e04ec15d85cd0a5203740a781d78c6235d46da86b70bfe0f1c22540b982b2028c4fb87790efa27cc89f82730a4227ac201843f03ae2a844e684531e9a17344e0890b133e39bc0828dc1017244044f18cb1014a150a290c159014627dc4508e8d1dde0adc15e899f1ac2242a0ebc15913e609cc051913f13ee0b643bc877d080610fc55089cd08a63d344e08381073e242c1f88e6f13b204146e080b91c06278c1a58317051a42846588e33013e44f428882b7014a26347b982370a4212c41118e3d03ad197e797899e8b5304d415e81510c6234bc6da8fb7079e3c92184d1a11ad1056606389eb139a028c4fb89b11d8e27d42e0830905022282063c159018e26c21a0c2b702b9031e1a08d750612031a1a0c6b7114210bc225844d07d60e044e080730476032a184c8a1026a04ec485910d133d074601a812682b326c404d88a1085e028c184815913e60fb489f81d10892270435c86ad0152242c6e282b702ba09b414185a9097225a20aec23b05dd0566184809b02ba2284217844d114204d420482870d6a1adc6978d7502b203e432f812a86130e0418489c1071202b44ec43098ef21df4203807303a227cc1438e4f024e0f6c08183410082) (ReplayFast.packedGroup 6 0x2cf62ea8b3c967f0ff41de4b3d82863f6a59dc43d21c92ce606e813b085e35da589cb5b16c2095c12d8c46960310048904adf87d63ba256ecadd03e607b463a4add9626079c5814adb885e432a088c3f504f2044256cc44107752b4e155850a95a3001c0048148959f025c74e4683862e0bfc3414acd8542448a55dc7011b3e10cc3154a9796222bac0f38b00952b37ac77d4a918b9a3d046db9080951b46ac1e38f249517144c6094a89803e03d2540c11d170d12a6164814181523cbc825904904762a040a083d707ba014c23484a9150f07941124a8181523cbc825823b0442089c0a08f1682cf08ec0b9817101520b24110410b83463192037c24102ca059c08582ef083a0f5c037886120a2030a53ac105025d27de0b084211be927ae6b983d71c1d2636259898c8c1f183c6b944d78b9e135a4f1c3170716144c8378f4693b30c5c729490b8322329a365c0df1df91b263bd8db28d8f10045d44677870e13e42e088e90ceb144c87b86ee8ce740a47964671820a3972330c6a30e01193e13f890a8c970af4102461f81e62d5230dc51309f233d2307c3d7209116ee13880e31d4900de2008e350746133c6dc843d0b6a0f6401b45a38ace374a25fc39f232112f683a9022892f05c40b781d4806f0cfc8f38497006d01961f282ff07060c5c03244bb859626d2242c4cf0909056e09a8efd1aca056a242c409215e0f642da833f068e15e42bb8036826304c4154447d9f2e134411c84cb0a02146c2a8445b85860bba195c55b0b790c962ca84c50b750c162ac8fc70aad0c0e11e90b485e736c4112404b8882429c2bc8dd10b6a357c17b848d00820e442ca85911f6611ec2e8804a840f1b546ef8e2c821b005400f810d2241069e63481a718c1081609a83e91e69071682480f9198106f61d38e968373006c00f81491fb506d609a8ef0830711ac26e416d886a3c3a088c13501f639da060c1351a1d02fe1d4850e81670e8c287406388721b42025cd3f0be9011e14e824c808700f46a64023891a3d92000d18f176600047818c02800300040f881eb231e008c0218bb3008e2b4c0678bd8808f070c8e28d4315b9010e8c78bb3004600040f8804315ba00ec81180470c5e118c2de8bf117ce096460540478076408c6058bf104ca2d3a021c00103e213cc06791c512d100be1fe83ba8047008c195832f000207c4017804314ea030456d4043817602fc54a402f80460cac197800103e207ac5698a8d017a2f5a011c00103e207ac8c78023005e2e946a18ad2805f46240118d430002008c8c4848703e213cc021817b212605f45708005007e29d422f8abb005e19c46a0816b03162b3a014c1a1004d008e00081f1231e011c011802900c6012c56680bb150d012e03181bd093e063424381f103d6070c0e290231522012c54c81830b4227da031c18d090e07c40f58ba5151a408c0dc806303922f745db8bd50b42127c4fb8182808f00040f881eb231e011c24f80b3174a2b4c5db803b036e408c5ea8bdd04ca09647e58b4702222f4a059c047093e00040f880b3038606d45dd8acf0076408c5df826504b23f2c5a18bb90223118c2de40b3a31e011c24f849d040d011e0c68487000207c40f5918f008e04440598ba515a6018c5db803b009606dc8118bd517ba16848e184bf0c1e2d1a059c047022200040f8816d036a2b3c0598b3a82db463c0238111167208145d04047831a05b400081f103d6463c0c182f30d96187418181bd008e0182181c00103d62f7a179c18d090e12fc25e853305e62e945698bb7007606dc8118bd50b422f72179c2f3040f2e841038bae85e7070c0da8bbb159e168401d9023177d06f60de8a89036a2a1a0dec1bd038a2e820b6c4870c960c0c3274111831a009c00081f103d6463c0258063038a02ec566406395a602c459f404b951a29d40598a80804f127c1978029090e41dc0b584fd216500060138bc700962f24243918f174613cc02181110392070c0e58a8b133e2f0c5e5800112d205b40314111979e05ec0be8009007e118c1828b44804f463c5d184f3004e010c5e7817b007e09945a24027831a012c5e48487004e0c948c78ba309e6044402191c5212606d45e78bcb15162ed42d0849f0b4612fc8e18ad102db1b245a2803b097504468c78ba300962f242438027064a0634279899f178625a401d9023179e3f2c2478bcb0a72168422d86c90ce600bc5a2816d00ea2a2a017c02f19f1012e8c78f031745009e8c78ba3004e04448c78ba3090a071c5e581b5176a127c025847f038606342798a8b065e0bf45e38043179e0bcc2d0803f08fa12fc568860f8d9212ee339816c890b463c5d18961231e2e8c5a2817b0012426c0be8bcf08c60c1612f824f17890bce5a28265178d04468c78ba309e6267c4b4803b02f6463c5d184f3133e25a401d8bc320462f3c242804b15160634088862f091e126c5e58bc9065e14e40b686750d96018c4f1845a82db00a41978305075a03d400b8d5c8223463c5d1804b15162d1400080279a762f22000c18d231e2e8c279899f12d200ec5e19023179e121401386750cee1b2c30f8063178e0444000832f1796033e2478fca80c706340db81cb176a2f2c24f832f0a7212f2013c027231e2e8c279899f12d200ec8118bcf090a33e41978bcb091e0602025d18f174613cc01a90c51796))) (q (q (ReplayFast.packedGroup 6 0x28c3c0836308e611b4297876d1516028c8b490390f69134e62b8b3503da326a1b1c3631dc22e821d1c5cf03710d8e3b4876d0eea1dac5d283eb229a081e35b8d75027638720e2c1050806166a086c2f705f20ffc1d184d281470d8c103876d038a136c05187250fba1d0c8658389071a1ed424187e28147003400f801b002a019c1b180a3021a003400f80ef0d4d04361b1870f021a03843b8410d840e1dd409d820706c6028c2c984db0596181c211904b021a10140a78d750d6e1e9c6c946a78b260bdc1fd83bd0836411c08646918f96120c3d4464396262d6c12c825d16b9028e0e280a30f460d8c0518713040e1e743b6873109b6190c3c884051b5a1adc6ba8d9f0d221e8473f82b71d4e0b543ed469185ee3c0478d80dd01c2158c1e0879a8c870e2486541c5814607143b343738d6a45320e2c3730d4e1a442fb847308da0714297829508e6006c3218bd9047602a45434643801a007c00d80150c850716006801f00360054321800d003e006c00a8753001a007c00d8015229609b40e280668d4f1a441038775057e04f41f78e0d1dd634bc32386b50e121db45db8cfd089e1edc3f0469186c61c3a32fcadd186230940f48aec8c870b243a94363840e028c3b6876706c6136c1b9864306760adc006801f003600542ef876900ce0fac1c4865f01f204143a986839f1a3eda32fc5df0ed20fac20490fd0f121734890858b202d190e143914b0675031e06382870c3710247cb83dd1f05136e20b873b087610d43e443638eda0d8c35a8373071a186c7ea84da8c370d8c35a8bfd0ed9136e2168ba889770bdc3d490a70f610d8e10383630ee90dce103877486c71db40518767071a0dcc1b14417885a2f2a1b9cdb5176e144c15f83730136003400f801b002a40fc3a943638a621db40518767050e0d8c20b84298476439a20bc7c10fce1d0c09d8fe886c70a1c17b800d08da11948538a891f163e3c09384db1f49081e05187670ed6081c76284271d8e1db41a584bb1efe1f9c214813b0d4e1be43c28f2d06c5081e05182070ece2d8420b874d067a107482544178ed610c43b682070e1e0d2c200800d003e006c00a8d731e7a105c3938751027603842e386a90d363aec1d28748882f1db405187670ed61c3c0068b61003e03c400d8015082e019a214c7430e821db4239846d08ca14bc282861b0e79105e2008d7308aa1f9c218834b08e6119409d80e1082e1aa431d869b1d7610a428280e108620fa41f9813b02a60d645cd44298ef23c043d842078eda081c6c08b6102ae3dfc81e84290cbe1f9c32187228cbf171c32187190e3a1c5439285130d05190e321865e88531004214465f8e861f443f186e10f69190e1a5813d1ece18fc32187370d221f2c37587a88853164c0864207801a007c00d80150e2e36a4078873520761ee2051c0a3085236043c240a3840e1c3c21480a317b21db409e82b9001a007c00d801500ce10ec32f90fd01f23edc6b6863f04da367c88785631e35197e2e3813d0f122ed4355442988521dd2051c429040e2aec32f8baf0eea3dfc05147e78b9a171c3f34baf8e363dfc38e4abb85762f3c3c4465f8852081c3b6865f0e362d843868719027610d46c087170e4619ce1a585c70ce5197e2148775178a360420481052242162c17b800d003e006c00a87890f0a019c792843b1b22158c8778abb0ee110a65d7800d003e006c00a87530eda2ebc5eb865f05ee10a43c4859321fa03e46ce8d2f0d6a33f45d48bc9089a429c6e58bba975310bc5d4442985721db45d78bd70cbe34347e7838d0f6e10a43f0465f8b8e10b432f8bd9057204f46e1878897b3003400f801b002a1d4a32fd0fd01f2003400f801b002a1d4c21685c7057204f46ce865f0c7e196c6cf91b905352f5e103870e975f081c5d78bcf978a1c3a5e3c3851fd21ad477d4baf840e1db45e3870f0b8e10240829121179e2ebc35a4bcf8812041489085c719fa2f3c3188baf9b6a2eba5e7c409174a10b485281052242162c17b8de3089a03741c08bcf057636442b183c10ee12f3e86987b4978f2f1c3c24bcb885e10a45d44bc98eda42943d8844d0702434a5e3c2070e1e102408291210b160bdc85387890ee2173415d8ff519f92f1608290fc8fc30bdc3e590a70fc11de61d18ff28d7b10fc2008eb2840f081c35e876c8d570aec351877889070e9c7f94335862e0e2456f8119066a120c13d86aa97770e343e54bb78b9a144c30046bd974a1af409d8bb7178617345dd87c91b5a10bc35b8d75177a05425e1c2f70fa2429c3f34bbd8d8219b435a865902760aec14d81e905c51f2617b87c8976f1e245d1c6d51aea199415d8f568d7b2edc5dd800d003e006c00a806705ee10ec35e87710eea1e2406e82bb174636825ddc10f16c21dc25dbc00d003e006c00a80670b8e10cc09d86d50c621a945dac34b0ed52ebe2c58789057617fa3edc727021e0bdc006801f214e1d34078903a8f931f6c85387c897530bdc006801f0036005434c90a70e812e8e2b18d38840f2e8c1038ba501c210d435e4b018b263762103c593160203e45d1800d003e006c00a8067027617a4103856304da443a5d1cba30ee11af6006801f003600543ba86bd00cd2e96006801f003600540334ba385ee429c16c8ba1852a0aba5b0c2f7001a007c5a8c0ef0d7d2d1609a8de11d49) (ReplayFast.packedGroup 6 0x1b2c39a4505848e120c3d284bb885612ea1d5c3ab0f4a1ed43c8842b0a0a11321d5cea1075615fc3ca44db8906136a22ec4830f4e01dc3b68511080e117426dc74b1d421d2222ec48308ba1e941f585110f4e111403b83ab0afe1e5411f82c301e2136c39a871708921adc6ba86ca8aff428c282c77b0d69117628884830f4e1db42158ea108ba091c25dc2c301e21c5478986b71aea1b2c399445d8a223a84241845d075a141425d87910a5214943da45059d421cca22ec511090614c422e850502361ad48a68fd507d61a42282c511090614c47cc86910a4a1b243da445d8f221e6c7cc8f771fa9101e3c6878b06e70fac7cc811b06e50ffe2c98d0687571e3477c87c0874710ac1a5870521ee17f435a83c708910e2621590c0863308f422d4209863211720e2c0770ec503c614382ee8167102c86440a39b2e1ada03bc64f174a1db405980f107da10bc104838d08921ad435b8db51aea0d8c03b80a31cd243e4392410d885e39f2051c76d01e2082421783ed071a112435b8d9f0c56071203bc07704121db4078810d01e210bc3b683ed04120e3422486b71aea028a086c3ed038a188c08641c5885e0fb41c684490d6e35d409d8e1d0f7d04368e587ba81470ff4217813b029e037408640778eda02cc0788209085e0fb41c684490d6a36d41b180a3038a101c03990e3213e0a0c03b86171eea03e404d90cf21f21d5a0e2c389038a03c422283aa87131db40788209071a301a1b1c5cd1ea508260e2833a81e31dd40e2833b001a007c00d801501e208246d4869884131db407881c508e611b41b1852f04122a2c3e842098eda03c4051820916c10d8e1b180b301e20a541d18da90f9d0d8e07882f70ee21afc87780dd0ac60d8a104cec716761ce43e7813b08763b1c3e786730f7503c63b68209071203c41ff870d027619cc38b43ff875a11dc051846501e217842bf8567038a42f42f0847308ca1cd42828e0681e308240e280a30eda1a9c078872321d61ec437087be81e300341d6801f041203c40e280b301460a543b6847308da0e8c297866907fe35ca334d1690d5203843928aaf0cd11aa65cb8b9d0966144c3da43a3887e11541d146a78e6a43ac17b91690e662a947574389886210d439a42098d4e0eb423b80a308ca3b1c2bf919c838b071410480b30eda0fb45d286a90d561b9c10082b70712431c69786b5229a1daa373c7890ed6173409d83ed235d1aae1f6871721f21c942e6813b235d1aa6324872307da188c38b46499b5a10bc68d46238276171c8d74389801a007c00d8015059a1d4a149c3f90467110417b800d003e03bc1de4209974a0714059876d20f6177c09d83ed001a007c00d80150ea61da41c48e6504661dc406e83fd021907163ba91bb0166091c84f80b3206236a4006801f01e2028c14a847708ca00541d48ee1019203342bf807910c20bbc1048253039a190a059c64f038a1d9c05186230d5202cc5d2813b1c5210bc35b8d75029e037408685df0c91043617b83bd078211042b18e450f0902ce006801f0036005403387750d5602cc2ef83ad08ee119476d857f021a0bdc006801f1a560a4c0788cd281671dd437380b30e311b9e76d8b3b0ee11aae355877101661dd2355c13b1cae1e1476d87748d53101c1ff83f90eea1926006801f003600540338e290d6e35d438786d50ee1188e32781c5001a007c00d80150c46019c1f6813b1cca10bc09d8e290d6e35d40a780dd1b3e0bdc19d877107f20ef43b584411e5a1e12311c0a3222607122d3c1050d5514760828e4e87173f8c36a436388763c0431d86fb0a390716051876d06c607141c586e908821bac2d387d50f5e0e34311871f15b61cfa311c3eb05ee0ff439f83bd085e0374771862c8b4f1db4051876706c607141c586e90dd6110417b85a707fa0eec2b186230c921aa425987688d5309cc2d24649801a007c00d80150dce37ac71480668c4707143ba45a78eda028c3b38363038a0e2c37486eb088245a414a82f70b4e2a9c35485cf0372188c6ea83bc8c471c6c13f80dd200a21b22d3c76d01461bac1f6838d089e1db405186eb071a1adc6ba864901ba169c311870c8b4f110413f85a70c461cca324c6b908820bdc1e185630c9209fc75b86b90c521ab46e280df0e65192638a82730c911bae22087ad0fbe1f4c1c486eb0e3a2b6c39e46eb85ee0ff439e8b3907791ba60e283630c9e1ba43d687d30f96450c3de46e9838a0d8c3e183ab0c9e028c8b4876905ee12cc670876b05fe1dc2355c2d51d7d1aa6239846d0fa61db43ee852f0cd3144c678464f81461e021c5c363038a0cec051876d07161f543d787e5071a3b64839438b871604ec05191690eda0eac3e18ceb154e12cc3d887a50b8e2f1a1c5c0a322d21db439d8733154a0e241d58cea838b028c1b191690ece1db417b800d003e071419d86a916a20e2c19d878122d211dc232857f0cd2193c557871921d21c8a327c6ab09661ec432787a88d5711dc232857f0f9a33ca334caa50e1a1d0439c827f0ace398c4be438b86761e048b4800d003e2d84078884d0b9e1ba4355827f0ed20e2c259822f0cd2148a355c2f7155e1c646798b97075e3392354c47708ca3b1c59d857f0f021da425986a721d21dc2353cec70f09071605183630ece1a9c3ef81c500d61d3a0e2c7e30fbe46fc0e2871c8d4f)) (q (ReplayFast.packedGroup 6 0x98c12c8c2c8e3732ac617825d193d1c6622091708e2f04f415c91468bcb10ec2f246f3a1de1bcc8c3471581ce3aa46908eba804b068401244ad8ae21582012c02509591c4e21790e102950d8620984151d820d82387c39f1e75182e76682ee8bb336a407945d78bae176471d860a852f0a5c648470d995e1c2e62682551989148631883c90a411c16624825718811c0e1c98d191e591bde07380df10851bae0038f4487770fec1dd857b0b651ba607188ba8dcf09e4071856d171112362a685510777123424583ba8dc31ad471346c9885e41646ba8e6913451afe09d84391f3e18c473446b38b9e176c15946ab81da03ac7c946a988763a4c78d46a79c9604a234ec0f91ff5182e6e6860a82ff00fc0bf4699845e0cea348c2bd21be3c92347c5350a5d1a0e15082528cd3072c0bf464f83d618bc55f462da39a43440f48c888c47473465446138c2607cc0fb81e9184d184e2fd8aef03ce2c222fdc1eb03ea2b922fcc26323c1177e1f28e428b1f323466d81f11651113e359844e8b132a5c2c48c2f03d2308a2c4c1f303da31ca2bfc9cd23a115962b391928a7f0af4514453d87da35f2297c43b11d10196218806487e70fa41f945179f562b3228ac3e90ac91416217910889b7178451b44bba1da000a241c08f0ded11b61d38df084070f9c101445d870e446220bc3fd1d310c561f88314881710c47f5440787d618b21ffc07520c10f1601f80ee87572fdc5ef81af0756070454d43ab97be2fdc0cb8bc0874710bc341409f820a428404f41aba136209a06cc2a301b234da0d3cfbf1979067e62281f715d506560d381951886065c0cf8c32834f0e8c0d381a30356318a1d1cc19182e06c460d4195831e06544854193956a064c624437f81c622721b8c4e91aa90dae5d8909116c50da60be817b08c2001c0f2429381520a4a1a2c56914910bc65628ac904b22b0a149c2c902ca10742118cdf0476089a13ec27d027610bc6d686b50d6e34bc6ba8ddd02a20a4c48342c78a5a0dfa13ec823058e27a409d842f05e2241c15c863d05c209f435a86b71a5e35d46ce8de301f20374139826f13ca2594169c0711ef909f62178e29089a2794169827d06750bc616385a713d10b1e21785cd0576388c76989e5120e29d44b2826f1dca1a72149c2c713d20bc419d82d51b5a1b0433682931db236b2178cdad085e1adc16389e90d8219b46cf8ecb1602279c4f285c70bce09fc0fb82e685a70e4c4e442c78b9a2ef2149c52313ce09fc6f6427d8b263db44b2826f1e1a0b820e2c3d923cd053607a8021020e1b3a02dc22b04f9000e001814d174a016c3ba8e290d6e35d4169405b80b6000c2ce847708ca160417b90ef0ee2016c3c2919d0005016e163805b05e207140a680030eda2e943b58135068a177c149885d06ba0aac3ce4345868a0e141c187aa868b025c155834486bb46dc8a64345826a1e743c883ed153a347c3cd844121a90b1e77082f080b71db4001814d038a0bc41a28ba5087e016c0998edb07523b1428782c706ba0af41b4871504fe0daa1b4c58906d21c5a1b5c7a9040a1c521b4c2f70706162467182ff0e310d764e987b50e4a1f4407d827f0c250d16001814d058e1dd417b83350e860d0c7ef87d101ba037c22083bd07fa1c9219ac2bd23b90b1e16381c485e3071417882c7858e0534035800285e305340018f4d067611cc236852f0eda0bc454587a285e30aac0e242d3826a38743b5416987ae467a0afc68f0e06278a0a6cbd91e5e071209cc1051d7d04de2208b3c82330b4c0a18f5f1b0d01de1418f8280b70bec21f90d680071e0400180770eda0034239801f003611b400a87631efe44f402d87890a5e2a2a059c2d51369000e001877480bf10dc33b405d9fee199a02dcef90f01000e3c0805f000607140ac8788800701dc3b1878100be1dac3b68169070a050c215815705e21c2c6fd82cf209646a438787670e5e03e41f7844d0d6a1ae408d867b0c52046405985130a2e14540af833b0b1e17e42418fe90ed204dc09c833500b6017400140b3816605320b4c1690bf602ca0b4c2b702860e1421582f71bf602a438781690e5e0fbc78980f90d6a1adc35c811b1aea04640af83a3082a17040868785214e1dc20afc36b0d0104661c2834b215a0dc43b4851309060cea059c38508560f1c1e584491eee372202fc76b00ee1d8c3c0805f0676057c2c9876d070a0bdc17c8d851c16341c288878509f204642048ea1081602cc3c8853d00e63d4208cc4f9070a10ac17b82f9089a3a8420586b50d7214fc29e811b0c5212c47b883cd078a02cc3898791080a0d1402c8075023206c43ae40b3870a02ca0afc15f06750d6e0398d2682bf11cc236852f0f122a2c3b6405f801a007c00d80150ea61db403b878109061e9c22e83ab00be1d8c1ff87670f121e042418769057a1db424187a705ee428c35a86b71b6a057c34283690ed610ac11f8407079e3c943c290a70ee20bfc659835d03ee0d6a203d0a30d6a34bc006801f003600547db806680bf091c241805f0f4a12ec3c5405f8ec60fac203914d0d6e1ae46ba867b00be091c16180f11c661c3202fc24708e61194155850d0aa212c42688adf00be1d7c39481350cdd101e1f58247082d0eae241840707fe136c1d582470a0a0fac7508417858603c438b857f082e11222bfc6b71aea) (ReplayFast.packedGroup 6 0x1bc656818f18d501be0c8810a80c7312461c81af032e2a8c0e08c1c80a701446248c39035e2a8a028c051156a068c558405183523f0200bc2ab048e018c00b886106d23b3402882e912fa08542a885b10b5a131402940639dc201bc123806280a3140402889b50556355400390150f0a1eb2028c247037e0a1415582e900a20d920dfcecd0556005a09ec2f905f6000c1d08f6281133c7c48440179b5201bc12380631b52110412380170152022410b836503ca154470984b10b5e158c174820104da01bc4848f1f0a79005e1748247002e17bc2ba857d0af2242c1488551037e089a00bc2e9040209b46d4844100de07741238e131aae342c0f280c32096005c1fc805920c617d41f085bf104a04f445886d1123504f648480fb027a3c7c14d85d30cb901be12382ab041a01bc2208e131aae079437583f912d101be10682ab0f0a091c10a806f05de084c3f382ab0f5901be1558215048e0ba403788611d9a01441b281e512fa154423485b10b5a014a028c007010a02240284215848e0854181420d855634cc2f585f1041a13ac6a9430385de21843c8420d855617c42f58d33041a11a46a9420d855617c4699820d00de0c0c39d420d855617ac12385ef12fa0e9c2a883a30af205cc1d080031cce3e6c10682e9037e263a106c2ab048e17bc4be82ef041a074c05e91828747122c2588247055617bc4be83a1074e0e042b1895d12c60bbc15b85850ae243e41d145858556091c24585ef12fa258c1d080030be217ac69981730b0a11ec268909b03c6460c04c8009139b052421249c18276387440f43a3888a0e8a4dac2ab03c9267e14285b480a7014c4c7c227016a460a3c8c4eb042e34b40f2800700a101be17482ab1a660da4037886108821cec709879106511f9e3f38551218a38f4061497d8aaa085c69680c892f702648c149698652460a4b1c2ab05260834037830292bb21842d784dc8bbf10c42ef490b82e62192358c8650aa114f629e8909104a227c4f683f51aa114f635883ef121614f4801490b914e354448846b19d0220a21d1c90b12ba0e8c35889e113ca27a44698a908747226448189cb0746207a358c43100ca1ac24aec897137e20741d189008d6324144eb89df0d62276a485c999132a266c032899689431554250855882cf0be40b3800287f31bac00b80070882418c1e183f9062121b66fb915290cb149c00183488a3f0e8428f48439086066c0cc8a7c908729dc0d98af8834329ec57b81a1162d1f9e7e6884320291ee600b87b88ef31dac3bc87b58f6a2d623cec5ef0fa1174607983910ba11e6e30985890f361e743f3479b84c61e6a42ec25d04be2d8a426cd4302f6210e01a80c28fa730ac3de8c388f6f17bc2f687b686f3022410b83650fa60792028c0c901860e9c03c800f00a2079428d822682cf0e841bc406f815241240b3814107ae2184119806e8da33b8478f86d108722812031c2ef06060adc44f88251396018c484401d8016007407a482781ce3a3c69090828fcf1eec61b47b78ac23b7a3b6c7b70ed917462e88e66899710241928d790996407a3f2c011000a03d23f1c7d1010a460a3f0cc9f187607d465f47df8ada080a3b6c76d185d1f761fe87ca8fb71e9c06947d582f625843a647d180021f3e3e887cf17b51f4e2aa8551074e3e6a3e8c00117991f3e0f38bac8e770aac2f5902315a21092309c6130e751f3601a90c5204616d23e5c4411e0612f456c43c388820f0a3e4c0e701be21923e1c1f718e11f063e08b6b1916097c64047c18f822dbc12b8c848f83099412c8b688f7f31f458581f7193118b631681e903e22dda316cac103d62b1a311c62d0c451ef60f381eb18ad1cee39d87bd03f2307a3decae703de2bf23dbd0db0f6d1eee57881e918511ee600480988f6f308c0f58c448f6b1dac0f58b5e823b07d408e915515011c1688f870516c51ec612a8ccc8f5f07d458f825516491eb632180f30dd611041b284ed0be91eae6d69081106d1ea60fa8b9a84c31ea41308b7504b6327a130c26104aa2dca3d4cc2f21522d623d3c007187d1e960428d5c8f472bcc4e08c388ef307740f387788f4307dc622479d84c609945ac8abd23c607a45ab479b84c22de40f981f503ce2b245cc8d5916dd1e567dc879504c609945b147959716099c62447918dd6079236cc5710aee134436c478d89323f2a18ec5cd027a0afc7a18b2d0e02077418e478b98aa32340f381eb03d2312466d8fcd16511e16126824b08e2005c0f247798eda09845b3877183de2dda3b6d0d918e51dae5b68b6703ea2d5a3b4d00f1f56118c0c0475f8696102a3aec22918fd0e8e07d83ef07451d4e4c784b312f51d463a4896c8e9f444420e8ec48c0f164c35986068e9b01b4093469188761bf434885a90c7e367c0fb852e8d2304d434847498e9223d23a5c42d1e5a0e4c7d04749911225742e381350502258a3a1c5930d663f123a0c071048242dc0e9848f03b11cfe126907f0aba407a39ec40d153d1cee3098c3518f607b458c47398866170413f858d1dd919ae17186630cd61cde6da8deb15191cd6800890c8e6710bc398cee319f91cbe12a825918b51ca617582008e4f0a7c392cd0b22c11c8e4cf89688e3f1c7c3918c2503e22bb2391c1f903de2c0a38fcb2b189607b4647471d8106357238dc71b0e3a328c12a8c368e3b))))) (q (q (q (ReplayFast.packedGroup 6 0x279c4de868d13a9114e4e489e51e861c046cf8f2d13cd0e8e76989e0867b114c198c9e70a9a14f44e4416980e63ce2005c89d10460e8c198800b067a050c162816902c50cf6198823d00160b0c1d18fd7139210e401383a91efe0bbc22c826d07c2140c09a80fb012e054431886351a5e18a48a78f368663002c155800b058608ec17788610ba62f7c533822d1309002e198800b0c1e0e8a005c3310a9a266c00588230746272421f833d207a414c229860914b239c44a146098b9a10e41a5860923023d9a304c94b129a117449a451f89ae40e2229d0f913d10cc619885f9074638841d4841d08b20f5c229433190460cc42fc8f7f07450cc6198851f13350cc61d185f90a9a27241d4903d180e27a41bb833114b60e0c51f433186ee0cc45008383141517e64f385d39392142c27f8c108a9b04d409d891887472274411854d1e5e0e8c4f045b1812e1c4a2d6cdad0b13158435b458593ce15866cf8d751c9915364cd889d104627844e482071b5914f6198899a8a3f241c07d8f1513c9140e43f880b12a2253c7a4894c89d711d401044c58d6a1adc32c8d750693367c1a4427d84fa26b2252cdbb206501460288194893f09cc1734487847603c2241ca950df111f607d8e7487ef1adc71343a39b5a1adc6ba86cb120d0dee71083a9083a11641eb8e5c86f341b40af4363851211f21a4c13b0d523b22198c5c705010c0e21f845685371d4c4c842918b1a214442583f1096647540af424b854e0a942418424829b03b40a6421d86c60d2c330421587ee45442a686f2841b100c082812881931bdc37487ec8063032c01880c883c7018c122904101950706469844a837f0b3c293905e835f2dd4655825f193d01be29380ab07420dec70c84211f5d00b63dc9084804f009c123802d00de1f44085c7a52305026604c804d03ea17e204cc25504b21822037c247001601bc177802d004e28743ea855104361d02037c24700160aac013828312c20484143802d00de357404287d080df030c1bc8612805b009c15581af048e002c2808d550bda458c20b87a7136a35746f4802d002d00ee0378cc31882098c6674027804e14046aa800b0556091c01d8d57013206cc843836b0366421c08581bf03ce2dcc1338ca2837f421c5d3403b801606cc1238027210e14042f682ab0be61c942bf4027801606cc1558247007615440138d2d06d2460a026cae9185a07dc61e4027848e00ec2a8804d001606cc0df82e9004e02d400790c30441009e123800b007615440d982ab05b214c40e080c3043a184c781909b1a62009a0e0c06d02f6184a0dfc1b30faa049c05e86128077091c00581b31c2201342a383a100060aac0d781bf007608340f1864305d20a1c7cd8379206a070406141e3855605cc0d985eb0be2122c10a82ef024e1c9c0f18f9b1c96040c866421585d20a1c7cd84dd094a40d2106c1b3017a355c09382871f3500ee123800b055606cc70881bf009a151c3098b81016a00ec0ecc2e9044906fe3c280990c25060e2318182809b002c0d982ab035e091c2ac84a112fa38440df84dd08c6122c126804c837f384415582870e7e00ec5c041b385063e220d7c1bd0015065e60a826716a901be3978c4904ba3372016c02d00de07b43d1406f8f4609740f38b1a805b1e8c12e8b0b03e6097463e4017a11a4222005c02d002e091c2bf800b005a0aac0378099032e17cc6fb886d10c2190a0cbc2ab00de02640168017048e18cc5c0825d04be37dc3da406f805a005c123879c801700b41558017048e002c2f785eb0be241fc3098b81032e37dc037803b8eda095c3bc400b807600b41558017048e002c07984411c2637dc0798441072237a4309908d0bda065c0a08291034316240d0871a8283140c8538e0500823c24188400b805a002c00b8079848e15fa005c247001600b41558017213e026400c87b90c860ba4148804d0a0614042f985ed1c0a12b40a0400b805a0aac00b8247001602643218291098a190c2d6909f00321edc026c63310ba2e02005c6130be617b42a481970f36033406482910b5a013478484c500f2002c004824b0f6d00ee0168247002e00ec2bf41a184aa09643dd41978006018c05581b8807700ec2f685f30a02355428180170556091c84f8df700321ee412587c105d20a4470287b70ac213140a0c51f01063a140a0814882173084642826716d100ee01682ab002e091c309803b170202663dc824a807700b400b82470c26427c01d8df70ed6095c3b6806f852216bc2b885770aa200641a4403b8c2618cc12e825f1bee2d5a016c2ab002e091c16c85311e0634c401d806f213638440bd9087109a258401a8551043a009e013802d0f7e042c04c8c7104be2d9a085c84315f9009e316810b02ce07ac53d8af7162a2c5c0d0802682cf2ccc12f8b1e821707a40f88ca104be32e2037c03b002e042c43090990882140480a8d550d2500b60b38c77005a026463d8c7915563174243832f00dd02660fb8c9718be0264556416796122c1c53c8af5004e2c12085c03b002e091c177810b006a033406187230a9208640ec410b8076005c12390150e4500ee78182470076350c7e58fcd0f1a123c2a88559017a37dc1e1886105de086c19840998366194c0b5400f800a003c04c406f8092127c82e406385f6059a012c32f0049014603180510382) (q (ReplayFast.packedGroup 6 0x2de19e891080d304142048dc7003a02dc70180a900d1158625b89d88a3f147c8d2454d9aea19947ab453d91fa3ec44cc8677132d14ae6da86fb0d1e1802290c4350ade3dac7f243b5a01a0ed228fc51f00fe27f429089d106763cbc4878135057a039c7548715097218c44e282291c3605a44ee452180fe147c4fe882b01c210d47979165121d147e03f8f2f01ce15bc88185e5078e0f9433287010a3e17046c585fd0676240428980e5120a3c2c47a451f8ade244409a8ea90676274c31d86fb225d140e0a58097120501de03b862489e314fc549448793e233f435b89fd0ac2274a228c52910550cf619e8fe110590cf68bd816d10cd087e7f8890c80ff11442438ec7090e114403f843513f2087c8dd833a843f087c117833d0e6a0df44d0433d89f6087c4868135067a273c4ed80971c3a0e1c7d14487890e01fc21a89ed07c6112c35b8d75099b243409a8e1d139d121e2d3845088b3038421a86d5029e04d448f4453812e24f2228c07f01ce0b641479009075a03cc5c542db97be0b6c5fd4419883213c2008c01102063ed21e6c8f512023634481407f80fe1acc76a4301875a03cc3ff80e104e22d2a0e9c13503a501fe03f8d8105bb3be48d241d39d52148436241c18a5a000c6e6407f867601fc21a822f03820f8c22586c10cda376c30341c18c0e1acc7c2820b056e3be4180813503823aa44f78d7503a6199416e896686fb0b8c7a5866486bb179433241d39f0e14b40018e7f043610242c9828900e216dc0e9816f23e10c062d3890883833c1c4ce41158e92262a086c90f01ce40b207ed02113dd02ce6d68fe10d6e35d4086407f80fe02cc03f811503820cec07e859305aa3c8c163882b07c610d422586bb1d121adc6cf85930c56189441885bf0a56324a07ec0e723ca20ac1f18435089603f435b41c180fe209408ac159022a36b435b8d750daa0cec0e08f23134507066d686b701c203f66ba8d9f01f9045619d81151e4627ba08ac435133a1b5431d86fb0c5501fe03f8a371cfe0adc481816d103d03f674a862480ff01fc705811501fa2004407813b038211441d28715100907064068393159d03f609a81c108a20e9407e41c19f0e14b409a882510420f8c1ae411581c20eb430f40fd8e2a207203fcef900fd02762b1912e80ff01fc21a809d022a2004409880f101a04ec33980fd10110456086863b0df6243c47e8f2d0675043636a88fc813b0274719863b0df620ac19d8f2d103103f6296870f083e3e1204ec135086a0fa4070867d029e17a431a85630c521a6c7528ebb04da09ec88789710a86280a03fc593021a0eb41f181c10d7218a435b84c11aea1ad408d837d070a116404e8d6f086a0fcc17f80e1070a0f8c82a8f7101fa0f3403f409d875a0f8c0e086b71aea204c40784f908a6121a03fc43507e603847168301022a09ec03086190c4201fc04e4459875a0f8c0e086b71aea133441583ad07c6070435b8d751dfa0cec229cd9f0d0a13e4229437d86fa0e4c19d445388b244ba1bec3ad07c6070435b8d751a0e14b41be89451012140c4a3437d875a0f8c0e086b71aea1334410410d875a0f8c0e086b71aea1ad421a837d070a0d2c08686d508a64414415410d875a0f8c0e086b71aea043448e88011242140e07084f9090f3a54227410d875a0f8c0e086b71aea04d408683ad07c6070435b8d9f0d0a35d441c883509f244bc77e8459875e1bfa1bec3ad07c6070435b8d7506fa04ec754445390260e8e3a5880e86fb0eb41f181c10d6e35d41be8831099a245a1bec3ad07c6070435b84c110920cc621a8819132a0bfc1f942e593ca208c198827f001603cc14780df17150b7e19d821d93ca0b9410e83a3001601aa10ec37d06620b94005806b08a6266c4e48439080604ec10e8907020a169c05481390976402c0b082b7083a04fc55082df04da1dbc87f42df85be198c3338db50d5a442c70f8a40843b272411888fb0b4e3ec44c3821d1301114e005806b120e08360388237020a02a41068161018604fc8424057814a015a1bec2e506fa002c13e83a39bf6241a1bec9c9026a27841a4d1b71c510b9619d882313ca0d24797834907ea0cc413f837d0bf2241c07d83a3201627a470082e5225640dc36e8647224e1c2429b8602874710fc1688d111eb614b42c58aa113aa26f418b84b30c210d26198837d0bf210fc55083490a3e26f21bec33b10462794198827f13c245bc6d6421d8b9a08721a4c99b237e27a219ec2d1073e14b41be83d91f4d09f64cd827d13c10cc600589ac8347196c1a440779cf2148a005c89d0346009c4e4800b00ee068c0de89bd071e428c2c286b68347002c198910d120e01dc0058135139210e411d81a3089a1adc6ba8151012e27220d1c3850726068c0b48a5683470e4c1c78a3c80ef01dc00591bb13c101de005845300ee002c19881078586121a03bc9c900ee218419e8861207a279c19d84df0b06272427c89e512f2142c2b48cec80ef27844f3823b0a16279419d89c909fe002c81e807712f2137c3ea8cb519aa31440d1896480ef002c81e84bb08063e2403b874122ce1e9c6ae8103020e008430b803f041e184a19eca6114ca298c50f89828663002c83d8331004e0cf483d800a867b266c48383a3067a002c76984539d8e27821d1c33b1336241c19e89c9074640f42298f3d073e) (ReplayFast.packedGroup 6 0x27a41fd8dd101ba02cc07580d1885e19c409c8133056e053c6ba86650d6e0b84225826d07d61474068421b820a37040a185d5067a44d421284eb069d02ce05b8dd101ba02cc41640b79ba215e422083fb016d083604e91a51bf627c44e989fd0b5a20b20acc393089a1adc6ba86851b3e08aa04ecf231602056410686b30b26169c16a82c70c1a000c04e88250676086c10f87211b9d087e2d38593058e207c001821b0e961c446e7409d87f60a6416d8dad07de1adc6ba86851b3e0cec364809d043d0b6e4f789d7133a171c35f4299939619244cb421b8a0a207c1fd8393089a1adc6ba86851b3e086c415422ba25e158c10dc4f90436179a10fc39309f2113c10dc6ff1d2a0bf436b420d82b201a2102c5d506dd05b60b88173044103463d990fe816710bc6d686b71aea02ca05bd06301a237f2059cde3134901a601b82d904f901660a5863b0df6409a01bc0b700d2100c6b9805901660af402c80370a4227e2059c069080635cc059407f820a100c03f801d19fd02ce05991a481fb144c34b40b98006410a05bc0b700b20af40b68037105102de01b80b31052016401b80b701fa153422c40b780d2016401b8fb11342276c05c834b139d02ce01b8f2f121901fe2018105041a02a41468f7902c101a603f803700d226842e682bb01ce10d46f186310cb20a646ba86651b6a17fc17083c704b22df203fc03700d201fc21a8a6b0166284a034c069016e00dc10f41fb85b2021c414869d1bf9074e15e890c81fb0aec15e891e81c304d409d891e816f00dc0348cfd0d6e35d46fd882901c2052c04b89ce80d300dc4f6405980fe27ec01bc0691efe02dc0348059006e03f47f880fd057a04d407381d31d52158c3188d751a5e19944e58fb7012e1c541e48d23137e0bf42678f091a020cc48c58966838b10241448f9707ba47b207ec0fd121233f4360866d045609bc173411380e60e9c8f340fd91ea0a2430d40b7806e0164034807f1efe02dc4f88911134a03f426783e3081201cc1d391e707b216cc2b18b7c81fb04d407e40b7816e044c6c089f08227044c14481c5026a0f8c21a80e71d5225bc31a86371aea1a6c32886b7076611244e9835506ae05e411581fa838b02dc07387570eaa25047958939047e133c03983a7038a0d1a089c0b71b0202dc4f88113026a0f8c2ea84090d8a1e243c385630996385c28081e10a361062089c0b701ce25047958939074e121207ec9d30e2a271a05bcf7f090d00de03480b7006e016403f80fd105a1ffc13691c7105503f601b826d00b201fc07e864b07d201647f2890e81fb0fa4070826d086a2d14488403780d200dc05bc6bd075a03cc81d85e8806f01a402c807f043602dc01b8cfd0d8219b435b8d9f1aea10d416d890f0ffe23d447480e104f60c14173403780fe01a402c821b016e03f401b8113057a08144158435238216a2102d021040a09ec4b64113879a1ffa05bc0b71222044c01b882d12de274c6c689c685b714a46fc882a8437086c03f8059016e33f435b8d9f05b60cfc22887fe867f33f435b8d9f1aea10d40708df9121e19ac474830583ee052a16dc2bd121e17048138902816f111405b421b80d201fc182806909a208e402c83ad01fa3ef436385910b0e126424881d50aa2086c16d8bf681fb0cfc48480fd10490cfe15e8908860b134411c849713e210047de86c71fba0ea4192859100060c12089d17b12a629b4810886680b3044c02c433184de259a18dc2bb13390bee43282fb1fce000a089cdfb00bb0b64156405980d23dfc034807f00b201740898cfd0d6e35d421a881923823fe2089c82500bb10d4070805d1b2a33f42b186b71aea13046f183f305fa265c19884cf080a3c241ec83a7067d01764f883e9086a272c4ce813b01723b9c38a834b05fa26fc4eb84cf080a0e6202cc5e900fe01a418d814300ba01a407089cb04e201642b185150d4218ec838405987d2038421a8097029618d4314869b02260ecc75d805905fa26fc26784051c5e3c2218dc31b10590d1e26784051e120d1c2ab8571094e0c1218dc9f101ce0b644e98f2b138e11b42b1834d070a01bc4ef430181f237f202ec05d01eb09c47368ffa80bb09c4070854105c20f3c02e40b381ce1cc2034c33b0a3e3604059830100fe03d40348ff1063501a61d68105027202a415b8161027e01a41368dbe81eb03d421a899d13e20c6c715863101ce378a07ac3ad020a04e405482b702c204cc09f806904da0b843328d751d5101a6082840900d204ac00680f4860302cc6fd807f06020c6c1178584863710d448483e319fa1adc36084c10cda039c07286af076623d42b182fd00e20a246bf89011e56240a180c9111fe227c2059c51f1b020c0403f831b06b202cc2df431b860201fc18d8359904a33f4360866d103220b415d8a92863702a403f80e1086a0e2c2df8cfd0d6e1aec6ba84c11d121b5474a814f02960fcc20982fd0e0e26644cb839306620d64202839b1a260c6c420833e8b7f01fc1c58ba313390e2e4f8838b13490c0628f807f1b02174c11785bf060210d43ff82bd104a14fc1714301886a03848b2890919fa1b0433682e704da0c022dfc5bf0bd3209467e86b71aea039c8e0814a8b7f37f407c85be8ba708bc05b8dfd01f220b42dfc3e90d9914ae2e086310c7614aa2c2c2bd01ce12e219ec0af2201))) (q (q (ReplayFast.packedGroup 6 0x396c17bd1bb12ad0bce8dd82de837f100c6d48037020a340c6b082b705e63a3c350866d037d0bce01b804105b229a467f856901ba0d740df42dd806e36a402082e51d1e1a84336827304d6419c0f9849e85b71a1c1af42d78966335a14cc2991d9d06fe6828036815f02bc0df42d385da2f7a167c1f70bf506ae4b081aa8537395401b429985f20b4a10dd19b006d07ee746803683af002c45d41d39c5200da020c59d008105b621b8fa2818f0b64063414f892227d2099c0e31ed103867ef803681a301ac48740a9896a0a6a031c5a50a72178a01bc0371b52018a03bc0a902da1b6a031c04100c627b2034c6ed05a9018e0a7804100c61cd4070806903f60b3c220842f0266075c14c8fcf0c7a086c6e583dd03a5018e16c804103f601a41fe822b01ba19c409f81330152018c2d3814f01a201dc4d042cf829e4692034c14f00d1074e1fe80b705c20374136835b0ef9053e02082d7059e074c0fd803707fa04cc0a7842f121a14fc05b82e101ba09b4137896b00e204b47c080f907fe3edc16d89c282b70d2c0ad42d780820b5c4fd42db9a5e0fac37042d79fae04ca16ac1051b821a9a01bc041006e2792169c46508ee0bea099c33b00820b4c099821b03a6053c21784f112190b4e02082d9026600dc16f81fb07fa053c16789fb134201dc06e822a859f37ec0fd422b820a33fa099c33b008208ac01b82df03f604cc22083fd05a6053c21782cf01ba1c641df857513421dfc4868717038209b4137896b00e204b41ee8e14859f053c0208735059d0b4e2d381fa859f02dc48642c78bae38fa115c33b006e010416f82cf03f611041fe822b077a0bdc16882c717dd08ae0a780dd008208ac4e742cf867604ce01b804105be07ec1fe8133029d0b1e020877e826701044fc8133139d0a66020890c83f70104414814f03f636b435b8d75008213320fdc14f008207ec4148041053107ee02081fa853319244d0421b808227ea0ebc0411341053e02089ec828319fc2dc40598af237442208e130baa05042fa404180b23dfc02041318bba04c423d404180b236a4020409d84b22f4a020c0591b02010401b809d120e0b74700813513ce0cec4f4843b238e1bf4295814f04da08c406e8f8912c9027602c8037013a075c700813513ce0cec41189e91dd61bf4322863f0a6a367c29741d783ae04d477c821b0ac6279c411899b1fde3baa10dcef9221e09b44118d6b1335083621c89c883af0adc15c8e61133502760208037120d01660208a37013a01646e880dd03ae0b1c14c820d059e1e1c10d42c7853208343a2821ba14e15e47ca8d3505ee0fec74184411c26374416c81411cce107c21185d51a4a086a14cd0a705ee0fec2bc8e830882384c6e882d9041a0e4483281411cce17442ea849b04370b5c75e81c483af374406e857903ae3e541068331121245ec10d89f083af429c17b83fb0af23a0c2208e131ba20b64484820d072241948bd81411cce17442ea849b05ae07165fc8bab04ba2f8a02cca37013a010401b89e1085e01644838ed71c02075c29f80b705c2037413781c512c9075e76b89e8813b010451b8037013a075c14c8dd101ba0b1c167c2bd016d0b1e217820d1ba2037419d8efd1aea199435b80e5089a101c4b7838d138e3c2c4ef42998676374406e890304570e4c2d841d7841a075a10dc1351e4e1502106d0a705ee37442bc844107f6164c73f8f870b9e3eec75583bb0b66138c2cc820d095a11ec1c88289023e0ce42a2420d853a37a204ec20d13c210bc4e48907026a380402c833b0c7a0e4c22686b50d6e34bc6da8d751f6e27a407c8d1501ca3a5404e8964841b0b6477c827c83af24248bd8dd101ba0cec4f8822f0971068e43282f282b70e0c79f4113899e044a0acc0f905a504ce217815881eb15cc2bd81c11a0d02de77e815b1aea0f241fb4059920e016441140b3887604d48e38d8b0d2209946b1409d81ba0b4a02cc0fb1141010601b809d008210047bf8d811e5e02cc02c850f235a17dc25d8fb102ae0cec07a843b0a7a0aec6f780a906fa1994380822905c22edc80d826d1c06208202cc037013a01047d88d811efe0162059cf2f1f6236047bf8157016646b42878381067602dc07ac9a313ba27444e282bb20d62eda05bc43b0b8214f415d8def06fa199433c87010a560b842ff8601176e378c1e383cb0a6e19544dd40b39f6201664e484390676279c33b89d48083027401b80b300b2010402e4077857610bc2e681d71bc501d626281d7151a068c380404180ea01dc6e890a70082110409b80eb043501de05b807581ea0b646fd8dfd105601d4145881704de3a1c2b18ef70df619b48bb4075905617041ed842f00ea1adc6cf8ef70ac601dc1368e8680eb112c22683eb0702207403a84d480ef20ac1ed83fb103e01dc1ff881d07d60e3c27f844e80ef20ac03b833a81eb37ec4124059813a01641068dad0d6e35d421780df04e2053c6f3813301e9087e20e81331b79083618d899d0b9a083202cceef006e0274059810f01be0fec05482cf1a120164220857920c501664f785c11396025c02c40b385b202cc13e420d81be09c46d382e1079e0f1c74840b38166050c338882281673bbc4f0409d85b202746c08f2f055d027601b809d01660832102cdd10af211040a185d5040a17d469f8141063d02ce2f08bc313e2) (ReplayFast.packedGroup 6 0xf94521421b9b52086c7bf850b182208e443584ff10a508e627d84fd10ad086e005858301e6039c5cf856f10c621ba106c255161d07ee16d863682db02cc76382b480ff07ec03f89f0829b0a1c20482ab0af21f2c39f803a81ff0a0c0a6407f826a01fc10680ff1e7a0e046d5800b1d8e039c7bf903d097e05b45388a55148e297c27e875e82db039c10d8097210613fc0b6421b8ade29446cd8a3a81ff3b1c6d4800b026a039c07f91bb0436209c841917f14e5086e52a8a5314a23a3c3458a20841b083410d8d8110e5086e03f821b026a10ec6d4800b0f9215bc0a9863b0df644ec42c421b812e2162106c07f043636a400582ab0419086e43888730ad236a42c187c905c907ee4f8807f03f608e46d5800b01ce086c20082691ae621ca11cc1fb00fe36a4005820d04373b1c159420d90e220ec09d882710b107ee03f820d03f610ec10d8dab0016039c134910d1e7a25041c0823884d310ec79e838110b208e604b84ff02da087e1b09082843701fc10681fb0436002c073882d221a25641f38d99082a209c4a0421b887a3b14416420d9d8e27ac40a41fb92b6443443940afa00e10d4073856d040627c44df80af096627bc013833a81fb039c81e91bb097e0cec4ee89d101fa27120e9c9f92376039c21a858d0ada0cec101903d21e1070613c89ec8373043c13c8086834709d44b34189806e26a20aac56901be179436f86271d3505460bb89ec820300dc4d740ff8ade15b453940f98ade3bda070c0370ec902ce01b881a815f10ec723407f806e26da02dc2d902a9010614089ca806f016c08780370082083203dc22f1d71018e3a5833a80b7016c057806300f6074c360866d006e087c03f82d903f6086c8cb82b71d7a09f43b0876317dd018e02d807b03a602bc360866d0d721ab435b8d9f006e0fb410f827303f6127c15b8ebd23461acc30a80630b163d8419d40af80b601ec0e986c10cda1adc2608037043e010413982e1056e3af43598e8f015e3c4416f844103721d145f740af80f6074c35b8d9f043e00dc47e883d121d016e03d80b300b60af40fd405b80b601ec07f81d280b703e403d80b301c203740e9805b0d721ab401b83ed015e3a7c11c87890f0e09cc0fd821b056e38041fe8e370e32158c2ba8f5510ca3cc404d82270312068a07fc33b0d8219b416e803680c715a403140f980f602cc0e986b71aea10bc09a81510d721ab401b83ed01f2361c2c58615012e274207cc03700f6074c360866d093e1adc6ba842f026a05446cf89fd0ad207dc2f140b380f6074c35c86ad0d6e13046ba803707da087c057827301663f242b18e8f0de2241c4878e3701ba140a059c03700f6074c360866d043e09cc17082b70d6e13040208a37016624443a387451d1e2fbc16f40b3946e087c74f891080b702cc03d8037043e07ec15e805b11e902ce03d80f9146e1a6401b8e9f00b625ba04ac58b0c2901ee01b8273015e07041358095057a04d401b858d00fe369c17091330a821a2420685cb0b92198c33283c901fe040406e85630ef644a46ba8e39093a0544240802b00f638dc10d87c50f8e167a04ac2bd016600dc03f87d70fb242741e480951495028611b8071014205320e0c1c104d609a4057807f006e0a6c4ce821b13c20ff4220919722fa19942b18d7523320efa14dc07f053505360388cb1029a3e22094c0bb02510ae6652825b18710706057807f04d20ae413582f305f227bc03f82f305a2344429685111b0e165c1ec83d5006e09cc19d877313ae08c410d85690382259c4f0807113960e1c68b91170da60b9c4df42f380fe00dc8bc82f285f300dc03f82731b0e0f541ec858b13de10ec2b489cb22360ffc4df83f109fe404a173c4b1060d0ae601b807f04e602bc13589ef05e6086c2b482b913c20b9c4ce83fd0cca199c6c38d9f0d5a0f642c585e30b4a185425883f1139626fc68b80731ffd0bce89c89ee85370b443ba877304362fbc4f0426b80fe242410fc0af04d60a6c6fd91a503a600dc6fd86b90d5a1adc6ba842f1c460fb42c6810500fe0b643b1876104e607ec7a78fc9056e09f42b183fd0882087a14dc26b015e19c409f8dfb020a370401b858d00fe010416c82730eea1dcc7258f4f04fa1b3c124828d001e3512135c0af04d63b0c0fd426b815e169c134421f843e1aac1df426980fe27c2124d0a106a5087676e80eb1a8d03e60e986c10cda127c01b40af806e0b641348037043a02bc135807f015e20cc10e80370b560a6a057c037043a16346fe83d701f20f6c12483ed03a6016c35c86c10cda205c057833b05bb09cc29140af87fe20740578821062e1a02057c3a1015d087610e824903a61adc6ba89c1103109ae2178e23103109a603587fe849301fc412421d823220b2106c2d904e644da0dfc4350419057e356815e82ef0f9c2b383b480ff00dc16c806b006e09cc6d4804105ba06fc298821d07ce10d4073856d04d609a40bb824900fe3b1c0798ecd0e0901fe01b82dd037e01046d48531043a3a3c34d86f504e63d3c2c582f300fe243c898890280ff100c16c8105224201fa179c2dd037e010429880371b52160c10e856d01ce0b960798b9e85bb00dc1398da9008216347a782df23760b920dfc1bf087e3b1416e41bf85ba0b6417981bf055d0bce16e8da9006e010417984351d1e413c34d84150dea)) (q (ReplayFast.packedGroup 6 0xe0c17f83ad0d2e2e3c28886e3231a153a068c0d10267111401c40d181a204cc21f8ec5154236a446587f911ae238c07980e305fe2e4c28c8f7b061a0c3c8c68b9f16c6118c00485f504ba17541298b828267235c477843711e240f46d488cb0472238a068c0d1028636a4005856d087e2a847638ee120a604cc46d88cf1d5a23b2099c56d0b1a04cc80887ef1d5a1fda099c7f111aa04cc46841439b5203440058583207a050c46d88f3119e15a48e482f9237623b20a1d03d0016163418388d905e6050c8dd88ea82870bdc46c40d18286034421f8ec5154236a40a689d311ce3ad43fe414d8b1a053445b81d720221fb20a6c58d04e605340ab82bd1b4e44cc20a80fb0d1215b43fa415790f639bc43f414d90fa36943f840d1828603446d482e5051605340358886829b40f4035822c8287229c81e8da902860c24222889902ae053410d41579b5209cc02f830503b646ec47041439b5240f47638ee10286055c4e988e7119e073c47641579f62055c18188b682af16347d8815704e6057c128831704d609a218bd01111c1050e6b983d71b8210fc22b8da902861754212915d208a139c2fa43099186233447988d911ca09cc34f430785b2075c2b382e50b8235a40ed86ef04da36d41a08f40860b087c02f873906f62382181c8a9116a22e422e88be85f72d545268c1485f303cc3fe8e59173d0bde80887fa843700e445b88c303ae10c4806821a845b00dc43d83f104590bce0e788cc85cf23bc01b8a3485b724c401b888484f33b342c1886305b6039c5c4413384f2144c09942e5886646f2162c4f9058904ce1fa858d026615b439e42398ade08e46b4427f81f60af413f42bb8576249a14dc5c1204e0a6a170c03711250b76494803710fd0b6e13c882a858b10dc75d840b0d36104437a85e68577249449791c912510a6e47484331391021e42f8086852328b42c180f317110a2e035887884ff13ec1178a9304fe0e72101c037040509fe207917280bf3ec401b805f113509f601b91d884eb0bf43428d9f0dfd042627c810884d709fc1fa8037057617344c6889684d322cc45588af0b1a0de2128c27f006e274c72a88ac82bf00dc3fb87fd0fd21fbc3fa858d04e63ec4724815f0fe508e634585de845b17042c68c050c29087e01b87ea843722dc2b288b4843300dc4524203857a21da0edc4330ace0f9c73d41c188be07020e9c3d509190706234850c8373134414281d481b7036c72541a388120a2a0ccc749112106162498f6482ef1224286416d87d216ea0aec895222a224a0a8c25108490536460856703ad042621b88e881ff13e444c40fd81fa235427f88ea81fb13ec27e88d881f314e423f818481832d1c3d48b4080ff00dc21c843b1449012e3da876b03ce1dc2020c43b061100e603f80df021e187c03f80f901fa043c020803907f6012c3e58285029900e615580df021e07044f683f517ee44b401c89091e3e030201cc10f021200e2020c07f01fa03fc4f889ef008224220a6c177176504060fb8ad681ff0acc03f80f901fa0b1407f826d212e068a07fc2b301f201fc08780df203200e45fb40ef8332307201ccb5505a60f140778bb300723ac207ec0df021e36a430f40f980fe00dc4d782b51b02037c08781b9051e17645c540af83e61e82050c03712bd01fe08080fd00fe0a1c07f82b3029a02840d98741048204bc0788103210a086430b40a181f203fc080807f01fa0acc14380270faa057203fc0fd01fe0acc013810101f201fc4f687730b1a0284136828305d20bb47a7800b015e242418e8f1f067625c41168cae815f0ff4082859b013d028607c80ff0ee627b407e82b3020201fc0b681b300e2090417782b701423c0c50e87dd1cbe02bc00540a1856609040d98de918aa054401d800b0be217ac2f7875d213e02820b6c7d523ae05dc624414181ce002a083d09b00fa38440a040ff81fe03f4083810082bb08ec19d908f12cd03fe07e82ab01fd054607384350b1a15b41018f4f096209b48eb80710482076a07fc07f01f203f4412877302a2002c1fe82c302ba05b40d5841b083a06cc317846308ca16f48d380fe82bb03f407c88251396057414189ef13da259c2b484ff02f2316c0a78c5682bb03f4161815c837f118c4d8417782f2259a0a8c43501ce05444f74041826a1704020416d87fa3c0c25e802e820303e441240fd820203e603f816d043e03e4763843f026a36046d4800b01ce3b84550905306060e0407e8177104e13f442d875f109d05de42a856d052103f6429882710d103e610f821b02ee36ac005903d01fa039c09a8fe501f20f9437c8639210626e20bbc1351b52002c0df903d237608e40e980e714423f940bb86f907ca18e48418a38847308e4527882714dd087e10f8d81043e3b1c21f82690a6236a400581bf01ce35cc55083d720922044270858d0fbd09a6763843f1ae60f5c8248e21101d087e10d8da90016039c10f85310a1609ac134893f012e13f459a802d173509ae298850b0016039c21a856f09f605dc1358287173633dc66d902506561ec462b426b8b062e64159802d221a114c599421f843e0bdc134d10d0565087e6d4800b01ce10d42e08fe501f205dc1e383e50dde1be46da86390bfe0adc1348f3d0e9e0e047bf893b012e13fc10f42698e9e255481889368473039c21a8fe502ee) (ReplayFast.packedGroup 6 0x37c005401191fa000e0598dfb006e052c4c980570276052c0598105006e00441f680031dba02ac06e80130f2e1e4c8a686b71aea420a009c3a70531000e059801d07fa00441f680570296041401b806f0006004c237817102e61e3c3c98797064645341ef86b50d72162c08d86ad062a056c7cc875b013614441228222800702cc02b806f000600741fe801107da16740828dc10276052c21786cf051a08ac038824501ba03ac12480a503c6030c1c080911a3900760598057003a02cc2d3814b006e26b4059805700220fb42ce8295029610bc01b814d228626a2008c0b300ae052c01b8011074e038403981052142370401b81130eca0872070c0b30022007402b40738f3e0a6200ecedd074e007414c40118166015c0a5807300de000c08290a107fa370414a80e100221b3c06e80eb0242008405280b300ae04ec0a5842f006e08fc14c80c3070202440a98d750d6e11241f589a680e7052c01b89b30166015c0378003029600dc14a840900e626b40a5803704360622008c01105a901ce01b80dd01ce00443cc82d480af0cec09c812f07da167409d814b0166041421780371dba147405580dd051a04fc16f823308921adc6ba81530122015c841879280af3b740758105214202ac00180730a3a37041248057014a06ec061423387260e3450d413f825e04e40598edd01ba0414055814b027e0e34790413f806e26aa09cc12f07da16740a580b3085e00dc5d0813f00e204e416f83fd08823dd4136832708921ae42b589a6827304e4097413f816604146e0859d029600dc146813905be1d9c3b286ce827300dc0a5842f0986111c4d3412f8166169c09740578042351c02b412f829600dc3b2814b006e26cc01b842f0166052c3388421046604140978409136e0cec4af8139134e37d44d590fb069626a209cc14b006e26dc2e680b3027610bc1f58447072a12dc35b86b91aea19ec09c8671056e04fc84a82d50796037419986a302a60d444d440ab815627da119c0370ecd05868458bec8023041409f86ed02c20934055846b0aba00420a5d07b01650426241810881bf039c39940758b9a10bc03a40b3816608cc01b8dad0d6e35d406f8337029502ce059823384720b24824823b07ae0944305823300ed094611d82c905de0a1425442399e5e0aca116cdad0d6e35d4324866f141d086e79589a680ef0b248248077209508160fb8204817f00dc05f421580160b7204cc2290131081632782ce83b716542514137826e08120e9c899112e0dcc44d414d82720adc50b878f13fe286489282990b9a05320aac2bd02a9050e0a189ae839f221c01b893280a7014485c805282330bbc15b8118836b23a437787370df106c658681f91855055e495803711010556331853f1a5e36d4207840d1b1105361c09016828700dc44f4077883a0f5c03b4133806e03f208ccbf722d60eac0d88c0c810f08f40434111856e452a087c4370ce503f602f889e81a3000460840a9815a353a043c5251d160b2c6eb82c70836074a03fc589236501ae5948cad03ee336a032c20f0525017e035805f0e8601ac02f90f900d601946d4800b207a017c09980870152034425f919100fe0e0419d80fd148a29742b0899081fb017c032813300d6021c27c8da90b06002c2858f6e81a301ac02f8da91d9a10a2054c13306760344099806b207a017c07e807f09be36a42c180a90c8233ca068cda90b06034207ec06500d636a42c1800b01e63b3406886e704f103460358da9233a002a043c9cf1b52160c005903d08aa043c03f84df12ee27441a28cf280ff0a0c214406b80d63604035843f1d8a01ac032805f026636a401b82df01e6053421f8aa109ae021c1478b850676269c25989b280d7019402f8133055e3be408c803700fe3b1407e9191087a0e0416f80d100d628c451182e7142e039c162407f823200dc043828f02860b7c287843d074a08540aa89b300fe055c088915f006e211c1fa847c822300dc41f81111449055e01b8a33022221120aac037125e200c0aa82da828700dc1d6814d0521034606882da821f0f9c08783d1036a215a087c59d100e043c1d6858301e63b3437341338266050c77082b08267017c710841b1d15034615d892c80cb017c0ab90f902ae017c3a18da9001640f406884bf2376226444b833b114615b48e484b300ca237a068cda90b06002c81e80f31d9a034409987f10ff21fdc4318ead0fdd04ce37388a281a31acc81e8da900163b34079858306ee0ea48cf83d50c0a144409980d10fe104ce37388d7119604cc46e415782ae360444a8157087e2a840e7805f09ae3b1414780bf0676225c16b88a2839f3b840abc05f055e04640ab806b10ed055e77c88a282873f5c02f40d18ff21fec3fa87f30b461fba02fc4450072229c2228039207a034402f81cf1e7a36a46c0800b1132076c0ab814283b70e0446688c9073e17040848675118d073e7bf80d08287360445241338a1e002c07980e30285017e099805e81fb0e948c8405f81a2360402f40bf84e21faa02fc8a7112a017c8dd850b01fa304202fc7eb017e017c452887704fe0cea05fc7eb01a2100402f8eb3084e02fc1018899209a229427f829b10ee45d4377826d04f636d44448f250b161b1a02fc0d11efe2264452805f0675057e06e8dd11cb1055e21b8238829b0eb401b80c88287)))) (q (q (ReplayFast.packedGroup 6 0x7400b82b30f72094c69b855f0bea110401687d300cb0bb43ca4063809a00746ab84710f721a0a026c0170125007600b801d009a08ec5c090dd0fa5013617687d0803b0074026806300ee0192040c25b0f522dea03bc2b3001a02141768d330f7202040a484a900ee2182040c5f10849019602682ed00c9018e02682ed002e018a026c23b05de0074699801705d20bac15985f10bd6022404c808d009a1ee404282c913990136026808116c50236699808c813334cc130808d884a023416480d2811302243d28099015e07e41068b10815f328412a8ca8813307cc3d74089823a0982040c257033d019600b9182808b0bb401d401d802e0acc00e84410bea13b411d87e2803b01143d280170566017c3d381e521f21184234823b003a0ba438d80990fc202bc593825d15d5007607987e505de0074091811f0242218414384ab09b1011600b82b30c860bb402284410bea018e3f184ec808b0acc32182ed05d208043f184ed0bea1074005804500ca0592022c0c101ce018a00ec861001609b4143801d12ce45646b840178a162b4c2f685f323c60204059828305d20bb4569902f0a16005c022805f165a12a404440b395a640bc126850b010217bc059803a802f17bc2f985ed04021ca412682e9002e02ce8b181d12029005e321871d002d020628585ef15a640bc062908701020804394824d05d202ca040c0c5210e0204022850b0bde2b4c817824d0076017c044908705d20712062c081008a142c2f785f315a6017c06282ed05d22184100810710da022432f40c58a1617bc569902f018a094c8558009202a1e52062c04501e2142c2f785f301fa025c01d8fcd22c6041c0a082f081030114040850a8167190c6fb801681030b3405940458a160114005808122c63c0c2f782fa81032b4c28585f30bda478c0408ad3205e093428585ef018d0206022810915a640bc126850b0bde00b432182e910c2080425480639126018c0e24045801a142c2f785f30bda00540868417008a0c7c27484e3021e02040628e4f05da0762087c50b0be617bc2f6810d082e0c7c274810715a640bc12680c6802f068400b410d8a1617cc2f7810715a640bc12683f910da0d94063c0c700750426078850b0bde17cc56984f3012e004c001833b0726042447e813b15b61ffc71b802f01ba0bf40fd90828213025c21581351c3a18dc6ba86870d6e0d7c22482fd07c22b62083d163065103c644c850b15a6017c4e58003132e240c76990f913a5019e11a836880a307b4624401f99fa38240b6401997662fb412e8c14802b006400a8764803300dc3964015802a0bb40b9816f003215fa00ac015055605cc0b78175007617bc00f822905d61c340288c41190e07bc666405182e605bc14b8760803f00540b78175007617bc0b9878b18aa2e0412a87bd0cad005600f806705d200540b7817100a21d6200fc16f00ce0ba400a817103aa11d423380f109a2007a033c01502de05c40338107037203c63c1847908ce1604078877e820f05cc0b781710eb208842bf80b18162015a078c17302de15a465e8c9d03ce316a033c01508ea119c00fc50702e605bc3c1833b09f61f3a00ac47502de119c0ba82ed0f0608f4283833b09f6333466d825518ad003609e847308ca142484f8015230611940068180802b08ec00a401b86320aca00ac00d003e006c00a8767006e019a056c0ad018503be0aa8ea281c323dc01b887481bf09bc139888e818f0bb42bf40b9976645ac0f38bd0816f421c6a1872281272ecc60881f915c5010609a842d0b82010437282811af6024c37786f9078e0fac6da8deb0d4a3d6477d836705ea1a541cb40b380be00e444f406380c6229a056c0ad017102ae2648a14814b1fac0018824814731ac55481a91839026e2648a268123165420284c6810f0644551407f8812041a008c1150022066203ac8890026259a039c0030071018e15f887680af018c02b81a501dd01be2a481ac80c7015c551818f1551015e55881a5187100764c48013111d0046008801d13f200444e88057040e38a202bc9a3002301fc815807f0b8e04ec008801d00060a0449e4011802200748158ed10026015c3c0877f010e27ea02bc063139d00460088057003a000c4d091b30d6e1ae46ba86ad1dfa03742b481bd132a46c40d9874880af0074009805707fa01bc4cb91b30d6e367c898833a80df281c0488a0c80af007409a805700ea01cc35b8d9f226201bc41b407f803a265c03f89a080eb10bc3d5401d8e8600744d1801d000623f400e8011050e004c1fd80750e7e091c0788bf717da0adc12b80b680eb004c001842f00ea2454491891d0b8213e41c485e7122e1be46f5823b02d2111c489407580ea28245088091872613e477d86b71aea367c77e85e30ac6026a03ac99700ea0cea008c011026a024204dc0dd04ea0f0203ac3930211015e037882e803b01d402b801d00eb01d4001809b0a62028c14380c7048e04643a840a39da61924416409b80ea3b4c03189d280eb000c04d86490ffe2444143811100e9026e324833b013604ec00180a31282043c381823b12920fac0b489388147000c48183890e0608ec48283eb02d2240204dc0030746201a048c06f103101ce116883480df028c6d640579da627f2009c00b1fe2004c155800b0006043200ec003121d004e0058ff10022) (q (ReplayFast.packedGroup 6 0x6e05c801b213502e62f7850a803717bc0a78d49050a006a05bc1cf040623fa03ec1c900f902d615384ec8163002c15a40ad8e163342051c16117ed025602f80a4811716d40d185b280ff17bc02c404781ae156c06c804702c501ee43a801f111501be15c8b7a80bb022c82b405986d6310402c8cce80b7065c5d9405984ce2e0a029cff11391010611b828c803f007c14a805c807b00dc06f401f85c2007c01b803d0812014c45280590bb63b5401e82e1003e102401b8053114a01642c985db00be0b640a1872b067601ec15b860d1bfe144444d838d1df61ad435b86c10236130433680e511120a24020889d0d8601bc2b7902d082217142e184f709f20ec407480b48083017c16c8143002a010402d407b867600dc02988a500be0b640a1842d00f6222405182311ca20f2407f917480f700dc19d805f05b2050c02988a5085a0b8401e801f08120164144807b113a0f8c361806f205a394420a80dd0a76056407b407b8b26017c16c8143002a03d402dc593006e150c6838dff0a22074a02cc05f05b2050c01b88a704fa03bc6d180b70b8219ac13680a30ac6016403f833a80b313442dc858b1c4a0fac160889680a7007c170803d00be0b640a18037002a382c453827d02aa03bc17180a3045e014c19d403d807a00dc16c805f0286229c19a88a2807b0b8401b82d900be01640a188a304e600f42c58e9f1bfe0cec44d8523071a129201ec2e1006e017c16c814304e635c444e801505a200f202cc2e1006e0b6402f8143114a228c1f691b30d72361c3568094803f016401b889d026600dc00f87ea80b30b8409984db0432087c05882b7006e016c02c8e7f1145016602d821f04e203bc07d83ef006e0054056805902be01ec19d40b7885a0af40da40b5a20e08241b640b187de03ec1388ffc815b00dc07788f0813f47142da407f9be614d43bd4079817e225203bcb231596097c59b407596f6329412f8cbc80df33f42b79184800300045d6406d847a005a034c017048e1f4403480dd05421c145d98c1103ea0b4a034c017048e002c8c18df701810036006806880b3003402c4067801a04c2032c00d0f6d015e00686d880a700341b14041801a373a01ec00d17dd00c600691f0805f00346bc4023801a11ea010c00d0041004e269877703de06c2005c00b0506003c120801188b60aca007c027002d002e033800f2376002c03a400f801e091c00887d50fc6460c0098d5d0e990046007824722da0ff48dd80270016008c3a68127025639041888103020a106c20e83c1092242ec248850d09d200440df824f05520adc05c4023801a003c1fe801501d643fc4b080272376002c008914b056e0a7c05c400f801a091c8b683fd2376009c0058287002a003c011831105d206fc04f906900220f04017812101d616f420d841d05523c640564023801e0ff40d58287004e091c076814f07820c2c01e850d09d215fa007c3fd0356091c00780138fc625ea007c00d002a0ba404f800f004e0acc1fe81ab048e14c4005806d01da3e746c19183007200f41e08563182225b427f84f511f201044bf400f9112002e00b807f1fb202dc037807f048e063403c80b50162003405b824700a601fc03c82c300de0634013916d016a002c03287b90306093c011800f002a015c0188077028a1374154848b083618cc017801280af02f402b407780a601bc05b807f00f2063405a800b048e009c8b684a100cb07047d6400b848e45b48dd8027032a06b4090812500da02f42ac8311029e0f04005844300ee019205ac00f004e091c861818b217e032c0e080b50aa5032e86182c3044901e605b806f00f1004e00980ca816f01bc123818d016d01be03f8247053e01bc17740cb801615bc452406f80fe0a84152829f002a009c123818d03be078406d80f11a8603f4065800f00de04040d68547044d040610890bf0aa101be0c6806f0382062a07ec0b5042e155c0bb855481e3091c87a80c3041e085c078806f831a421c03740f1831a1544708918281b7003409080da80ff009c1594053848e0634143807f08120c9402940d384ee26ca063c0a11111031600b82b4815f16f401d40a3912a09bc444408780e62252009c013007101de0ee857f22a6002c0d381e718b6313c1d78b6280cb32745b883af1929012e62d81ed166d00760518193033a021a00bc0170096005c00e807700ca00fc1559123000102660808bd480ef0074781807701320bec005409980ee005c00e8f030786012a044c25f17e9019e00b801d1a86022400e817b000e05f42308067002e00048ca82ee80cf005c00e80c50132019a03bc01d213608d400e9023015e00d43c680c500ee0bbc10980c2818b000400b40b38166031412b820516cd03163e18afe816718b40f581f104ae2c3a057c01701330aac025408d97ee02261768bdf03ee2b8a040ca7f03ee2ac203bd09b036e0a148118009000e34cc0f284ed0526456c2f889cc80cb1e9c3ee86ea80c7188c032825700c501360268077197e097c66c4077809a099412b8cca80cb328458f81e91905005e00b8c1080c718b45b6404d97322dfc12c8b86803b005c00e82ab0476012c62b91831976079c64d82a10f4a0204739404b867613f427d89d0803b01dc031804d003a005c15987b904a634dc2af85f5088200b4032804b04ce18ca03bc063009a) (ReplayFast.packedGroup 6 0xad40039163210e405479485f3006a018406080091f3a0f4c12580650a4e12ba004c2a1004e001c8b1828f00c1001e150800700c2001c0138e3d12c208dc0294007800e009c00480d7004a2f7a004c0270542009403a81c30519001e0138e3d15c5000630382ad000e0054000813705690006003800100be01cc004800d001e09b4052889d00e6017c44f83e900e633f46df86b902ba18a41808116801f00040798009000e01cc03c8b8a801b021c0034009800e00240008094801301cc1bf40078002001c07980c916a9001e007800700120032003c007001b374415a400780020fec00390a70569002600083c5007e03545f6902322c6167460a800904b22fdc00681b703920122007c2b507f600042bc8441214e419469a8018801b00fc3344009838e27ca003c3b9076e419400c4001803a00340318007081241fc1958d4b05420a7400481031cc2452405885ef001e008c094871f0126257c0bc800080471ee4309401d801a011c031400d803a0a1c15a8063003a16bc00a85ef0aee15c401180630bde15e400e85af050e001c2048031067600b484d802100be00540068033171a0a7c033817901b2038403d801f1fe225ca033cc5318ae1f4c299820b18b100ce049889512be05e45b18c5701ce13f44e4402d805a0072018c03100c5007600e8ef900160ab200ec00b055a002c0318007081200546fd909b056a17c42f785eb0aee15c438280831aba460c00982a503fe07f403380ad03b602440498033003a257a031c071000e0a1c0314071856a001c0448071001e01f406089611f3a022a049c01f0406073a044c08902f22eca044c089000e003c0498d610141024e14e80188113003c1564071800e018e80f85b50b223e3c0bf80ae800f1024144800700c616d4743812d039a1e52031c071046e001c1448f7d0206352c05e8704800f08dc144800700e219fa017c5f31a7d001e7cb80c51f86102414485b70626429c3d38d5d00e23f0c20482890b6e0c4c85387a70bde026c00a802f0be20a242048f75000e184c0f087db1a51014e05e87230ed2014a030c08900c22d4c12b8bea80c309641328b48805301845a78b43150600a45a6406181ba018412f8bbf01b62a62030ca8f177200a45f2405380a601840fb809915aa0964570406197d2303c12c8bf280a72f7404e8bd4805700ac031400380be000c01c801f02ae220c0e78215016e0cb48e7403980c22302001c0370072000c029809281af070c4b040c9819200dc06b40dd9816097c5f3408997c202245a540db80523002050c0a100f5035e00f87e901c60852065c2a11a66032a059c00f0565029e2aa808f8742092a041c14701061094047801280a7014c09a834880c3017c0eb80611189000e4608003145501868ed88bc809b013403081f701ae06ba030c06105e1000e01b805f0006029c4974025845207dc0f48c9b017a33dc012803f1f5602ca012c1f71e0633a411480bd19ee07a464d818102f6118c247900f19de333412c8cdb00fa06dc55c802518dd035e06b826504ae328a06bcb7904b22dca030c0611642095c593406184ca097c58e402b809a06340e581b701b600ac06b8ab719da31b40308ce681b72e545c88a85004a2d9206bc02b04be331c6648c6700c22aca060c1cb1c21024e02f892b125e21e41a182148043008404982ac814f3fc45174093801e035a016c2870559008e11f86b08043008406b9025005a0302010c0d7204a17bc04980d70bde0aac2bc828d002a15f406d80ed01d615d408f80dd01a202140f080210046061c053832081b7035c15580da81bb035c155812101b703cc2bc828e81af0ad406b82b280932f7c6088c0d1782012454d40578676015c6088539181903664ba80371119026e20482890135012e0258c9c81af01b400880d3817a01a201ec03d01a6257a065c1510e4903062f78092817f33dc059cccd04be2e6a055cc8716e2097c64e406382ce2b1a018c015006101260248062810316846294011802213a4007850d09221254159802785420062008c01700220ba41768027210e405405580bd10c20024349847109ca140420e824f05520aca008c011004f020402a4011802e421c1218027002102ae6aa9163092a421c781850d07862182040c081001637dc7e68705001e005c12382b301020a74177408181560dc404040ab801637dc7e6805a81030ba400b800f037e0acc3dc800b1bee091c6aa915b0922139427180811a960614154841d203902061d38dae80c7066c07c405785a62fda00dc07d0f99001e0358007003609b481180350f1a426c812816f0bde015c69e806309de02aa02bc0570be217ac2f7800700361e348128d3d04da018c152842480af17bc035909b02de0ab402b801680d7001c0a78c10800f001c279801b0f1a409424c8d3d0165000e4608003145d001e81180070a2e006c3c69025010207dc035408184da3152035cb2304ae2b2a030c16b0c9a1874024832f00c1006e00d878d204600d484d806b036e072c0408cbb01821e3481180352136006c03581b7039602047818cb7017e32ca060c78d204600d484d801b00d606dc0e58ab1010303040408ab881833c0c0608b3518de33bc0128ce8818307dc5988b2f03ee00a457d40bf8052319205ec78d003602e65718c1103ee2f7a035c78d003601aa055c0ab005d))) (q (q (ReplayFast.packedGroup 4 0xe0368002800b000c00282a1001a001c0048044801b001414f82a1000600340078001002a010438240158002008411b803d189205e4063400f800608dc84d400d800a000c17682a1046a426c051400581660ab2001c00d000a352400680bd0006460a006c0050019000e0028003001b001c1564003810a357400180050559000e006829f000a02f400780c5000241142f882a50542021405a842500020d3c054833b0e0a01bc117826d007201cc001400f800a0ad400285ef055a17c400791450495003e002808f055900360028015001a003c2f7857d0aea17c41568865014d003e00282b4801b03143d280bd000a15e42f88085016a032c0218b3f051e1c12002c011001a02cc00280d301650036059800d00d601a2006c0092306002415087a500b10026003800901820bb400782170019003e2a88016801b001c00482ed109a0034003800900fa09b478182a11c7a0234015400d800e002417680c100fa09b400682170f4a030a006c55100ad0026003829f05de0a840308007046a2582002c007001a0014176809e800b001c006800f054200142da8a1d009900161508007001a006c78180c1050a05f40bd896108be00140c58008801f350c067899e801b001c150804502160162003c29f0002001a004c029017d001e01382a1002a) (ReplayFast.packedGroup 3 0xab2004c01301ae02e2003c0030b1e2ca4646916300a1001600b800b056a0ab400282a30be61754212800b056a004415680050546001c2738009210e12541228508801300440044007800e03340618f3306ea0172002c01100160ad415685d5002e17cc2f7807f21e600140e180608023005c0058cfb00160ad47e685ef00b5001600180048017002c0368011017237dc00180d11f9a013c1768014800f006400380bb0029006600c8007800e002200ccfcd002f000c068401580062f448a08bde801f000c2bf400d8006012a004c00300a9001e8498035202a02e2002c0ab00ee07a403a4003800a000c1568d49000d)) (q (ReplayFast.packedGroup 1 0x3c006803b04c60a8c14e8af3005e00042a58081001200dc04b8a228013220c00f88c080070014008800300120014008800322c60152009c00b1e5e) (ReplayFast.packedGroup 0 0x582ad056a004400280130006001c00b85ef22c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24881 : (runProg 6 (evenMask 217) (s24881,get4 s24881 0) p24881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h26 h27 h30 h64 h72 h78 h80 h87 h90 h91 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u94 := (R (R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80) u128 128)
  have good : Claims4 f s24881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4926,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1178 87),Z5719,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2274 107),(R (R Z7381 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z5068 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1433,(R (R Z6732 u16 16) u80 80),Z1433,Z1433⟩,⟨(R u49 Z2524 49),Z7578,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3661⟩,⟨⟨(R u43 Z530 43),(R (R Z5249 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1749,Z6961,Z1749,Z1749⟩,Z2762,Z3882⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5397,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2049,Z7246,Z2049,Z2049⟩,(R Z2994 u90 90),(R (R Z4504 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4995 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1195 87),(R Z5764 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z2326 109),Z7412,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u94 Z1497 94),Z6788,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u113 Z2602 113),Z7639,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩,⟨⟨Z605,Z5266,Z605,Z605⟩,⟨(R u107 Z1830 107),Z6990,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u87 Z2820 87),Z4114⟩,⟨⟨Z999,(R (R Z5660 u27 27) u91 91),Z999,Z999⟩,⟨(R u72 Z2085 72),(R (R Z7293 u16 16) u80 80),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z3067,Z4584⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5014,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u72 Z1244 72),Z5806,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2361 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3463⟩,⟨⟨(R u72 Z398 72),(R Z5154 u78 78),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R Z1594 u23 23) u27 27),Z6905,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨Z2653,Z7695,Z2653,Z2653⟩,Z3764⟩,⟨⟨(R u109 Z659 109),(R Z5291 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1885,(R (R Z7173 u16 16) u80 80),Z1885,Z1885⟩,(R Z2865 u64 64),(R Z4184 u78 78)⟩,⟨⟨Z1025,(R (R Z5676 u27 27) u91 91),Z1025,Z1025⟩,⟨(R Z2205 u105 105),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R Z2205 u105 105),(R Z2205 u105 105)⟩,(R u45 Z3108 45),(R Z4648 u102 102)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5044,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1321 26),Z5853,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u113 Z2507 113),Z7502,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨Z472,(R Z5179 u78 78),Z472,Z472⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6930 u16 16) u80 80),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2680,Z7818,Z2680,Z2680⟩,Z3860⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5354 u27 27) u91 91),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1967,Z7200,Z1967,Z1967⟩,(R Z2942 u105 105),(R (R Z4470 u27 27) u91 91)⟩,⟨⟨(R u87 Z1083 87),(R (R Z5693 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2242,(R (R Z7343 u16 16) u80 80),Z2242,Z2242⟩,Z3158,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4930,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1182 87),(R Z5731 u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2278 107),(R (R Z7388 u16 16) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1459,(R (R Z6765 u16 16) u80 80),Z1459,Z1459⟩,⟨(R u113 Z2549 113),Z7593,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨(R u107 Z551 107),(R (R Z5253 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,Z6967,Z1772,Z1772⟩,(R (R Z2783 u86 86) u102 102),Z3886⟩,⟨⟨(R u87 Z969 87),Z5409,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2054,Z7255,Z2054,Z2054⟩,(R Z2998 u90 90),(R (R Z4512 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4999 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z5768,Z1201,Z1201⟩,⟨(R u45 Z2330 45),Z7421,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R Z5138 u78 78),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1518,(R (R Z6805 u64 64) u128 128),Z1518,Z1518⟩,⟨(R u113 Z2614 113),Z7648,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩,⟨⟨(R Z613 u80 80),Z5271,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1847,(R (R Z7000 u64 64) u128 128),Z1847,Z1847⟩,(R u87 Z2828 87),(R Z4128 u78 78)⟩,⟨⟨Z1003,(R (R (R Z5664 u27 27) u91 91) u102 102),Z1003,Z1003⟩,⟨(R u72 Z2095 72),(R (R Z7297 u16 16) u80 80),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R Z3077 u64 64),Z4600⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5825 u102 102),Z1254,Z1254⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7452 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3498⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z5161 u78 78),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u87 Z1606 87),Z6915,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2663,Z7723,Z2663,Z2663⟩,Z3794⟩,⟨⟨(R Z665 u78 78),Z5297,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1889,(R (R Z7177 u16 16) u80 80),Z1889,Z1889⟩,Z2878,Z4220⟩,⟨⟨Z1029,(R (R (R Z5681 u27 27) u91 91) u102 102),Z1029,Z1029⟩,⟨(R u43 Z2214 43),(R (R Z7325 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3117 45),Z4676⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5051,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5862,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u113 Z2511 113),Z7526,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩,⟨⟨(R u26 Z479 26),(R Z5186 u78 78),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u94 Z1652 94),Z6935,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2714 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3864⟩,⟨⟨(R Z776 u111 111),(R (R Z5359 u27 27) u91 91),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z2012,Z7216,Z2012,Z2012⟩,(R u26 Z2959 26),(R (R Z4480 u27 27) u91 91)⟩,⟨⟨(R u22 Z1098 22),(R (R Z5697 u27 27) u91 91),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u43 Z2246 43),(R (R Z7349 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3184 u30 30) u64 64),(R Z4904 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4934,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1187 87),Z5749,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z2309 45),(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3321⟩,⟨⟨Z247,(R Z5086 u78 78),Z247,Z247⟩,⟨(R (R Z1463 u90 90) u91 91),(R (R Z6769 u16 16) u80 80),(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,⟨(R u113 Z2553 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨Z579,(R (R Z5257 u27 27) u91 91),Z579,Z579⟩,⟨(R Z1780 u102 102),Z6972,(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2787,Z4078⟩,⟨⟨Z991,Z5415,Z991,Z991⟩,⟨Z2061,Z7274,Z2061,Z2061⟩,(R u107 Z3028 107),Z4556⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5005,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1219,Z5783,Z1219,Z1219⟩,⟨(R u45 Z2334 45),Z7426,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩,⟨⟨(R u72 Z380 72),(R Z5143 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u94 (R (R Z1569 u78 78) u86 86) 94),(R (R Z6828 u64 64) u128 128),(R u94 (R (R Z1569 u78 78) u86 86) 94),(R u94 (R (R Z1569 u78 78) u86 86) 94)⟩,⟨Z2628,Z7669,Z2628,Z2628⟩,Z3741⟩,⟨⟨(R Z617 u80 80),Z5275,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1856,(R (R Z7030 u64 64) u128 128),Z1856,Z1856⟩,Z2840,(R Z4152 u78 78)⟩,⟨⟨Z1007,(R (R Z5668 u27 27) u91 91),Z1007,Z1007⟩,⟨(R Z2176 u41 41),(R (R Z7305 u16 16) u80 80),(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z3098,Z4616⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5029 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u90 90),(R Z5834 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z2482 u111 111) u128 128),Z7479,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3531⟩,⟨⟨(R u65 Z434 65),(R (R Z5165 u78 78) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1613 87),(R (R Z6919 u16 16) u80 80),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2672,(R (R Z7747 u64 64) u128 128),Z2672,Z2672⟩,Z3826⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5302,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1950,(R (R Z7184 u16 16) u80 80),Z1950,Z1950⟩,(R Z2888 u128 128),Z4246⟩,⟨⟨Z1035,(R (R (R Z5685 u27 27) u91 91) u102 102),Z1035,Z1035⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u109 Z3137 109),Z4692⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5055,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1425 26),Z5871,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2515 113),Z7567,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨(R Z507 u78 78),(R Z5191 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1678,Z6944,Z1678,Z1678⟩,⟨Z2731,(R (R Z7847 u64 64) u128 128),Z2731,Z2731⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5368,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2020 u47 47),(R (R Z7226 u64 64) u128 128),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2973,(R (R Z4492 u27 27) u91 91)⟩,⟨⟨(R u22 Z1105 22),(R (R Z5701 u27 27) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u43 Z2250 43),(R (R Z7357 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u94 Z3203 94),(R (R Z4913 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4991 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1191 87),Z5760,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z2315 109),Z7401,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R Z1489 u30 30),(R (R Z6777 u16 16) u80 80),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2557 113),Z7628,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩,⟨⟨(R Z590 u16 16),Z5262,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1801 43),Z6978,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2815,Z4100⟩,⟨⟨Z995,(R (R Z5656 u27 27) u91 91),Z995,Z995⟩,⟨Z2081,Z7288,Z2081,Z2081⟩,(R u107 Z3042 107),Z4566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1234 87),(R Z5793 u102 102),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 Z2338 45),(R (R Z7433 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R u72 Z386 72),(R Z5150 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1575,(R (R Z6880 u64 64) u128 128),Z1575,Z1575⟩,⟨Z2648,Z7683,Z2648,Z2648⟩,Z3760⟩,⟨⟨(R u45 Z627 45),Z5284,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1866,(R (R Z7053 u16 16) u80 80),Z1866,Z1866⟩,Z2853,(R Z4168 u78 78)⟩,⟨⟨Z1018,(R (R (R Z5672 u27 27) u91 91) u102 102),Z1018,Z1018⟩,⟨Z2201,(R (R Z7309 u16 16) u80 80),Z2201,Z2201⟩,Z3102,(R Z4626 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5035 u102 102),Z141,Z141⟩,⟨(R u26 Z1311 26),Z5840,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z7487 u64 64) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3589⟩,⟨⟨(R u65 Z449 65),(R (R Z5170 u78 78) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1625,(R (R Z6925 u16 16) u80 80),Z1625,Z1625⟩,⟨Z2676,Z7764,Z2676,Z2676⟩,Z3831⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5311,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1962,Z7190,Z1962,Z1962⟩,(R Z2892 u128 128),(R (R Z4266 u27 27) u91 91)⟩,⟨⟨Z1040,(R (R Z5689 u27 27) u91 91),Z1040,Z1040⟩,⟨(R u107 Z2238 107),(R (R Z7338 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109),Z4703⟩⟩,⟨⟨⟨Z191,(R Z5063 u78 78),Z191,Z191⟩,⟨(R u26 Z1429 26),Z6718,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u113 Z2519 113),Z7573,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3653⟩,⟨⟨Z512,(R Z5200 u102 102),Z512,Z512⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6954,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2748,Z3878⟩,⟨⟨(R u26 (R u22 Z894 22) 26),Z5384,(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨(R Z2044 u111 111),Z7236,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2984,(R (R Z4498 u27 27) u91 91)⟩,⟨⟨(R u22 Z1114 22),(R (R Z5705 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z2270 107),(R (R Z7375 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3222,(R Z4918 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4927,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1179 87),Z5720,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2275 107),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u65 Z225 65),(R Z5070 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1456,(R (R Z6748 u16 16) u80 80),Z1456,Z1456⟩,⟨(R u49 Z2525 49),Z7584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5250 u27 27) u91 91) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,Z6963,Z1754,Z1754⟩,Z2771,Z3883⟩,⟨⟨(R Z959 u23 23),Z5403,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2050,(R (R Z7247 u64 64) u128 128),Z2050,Z2050⟩,(R Z2995 u90 90),(R (R Z4506 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z4996 u27 27) u91 91),Z35,Z35⟩,⟨(R u87 Z1197 87),(R Z5765 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2327 109),Z7413,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3385⟩,⟨⟨(R u72 Z330 72),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u94 Z1498 94),(R (R Z6792 u64 64) u128 128),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u113 Z2604 113),Z7641,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩,⟨⟨Z607,Z5267,Z607,Z607⟩,⟨Z1833,(R (R Z6991 u64 64) u128 128),Z1833,Z1833⟩,Z2821,Z4116⟩,⟨⟨Z1000,(R (R Z5661 u27 27) u91 91),Z1000,Z1000⟩,⟨Z2092,(R (R Z7294 u16 16) u80 80),Z2092,Z2092⟩,(R Z3073 u64 64),Z4588⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5015,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1245,Z5811,Z1245,Z1245⟩,⟨(R (R Z2381 u78 78) u102 102),Z7448,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3464⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5155 u78 78),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u87 Z1600 87),Z6906,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2654,(R (R Z7696 u64 64) u128 128),Z2654,Z2654⟩,Z3767⟩,⟨⟨(R u109 Z660 109),Z5292,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1886,(R (R Z7174 u16 16) u80 80),Z1886,Z1886⟩,(R Z2866 u64 64),(R Z4188 u78 78)⟩,⟨⟨Z1026,(R (R Z5677 u27 27) u91 91),Z1026,Z1026⟩,⟨(R Z2206 u105 105),(R (R Z7320 u16 16) u80 80),(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R u45 Z3111 45),Z4656⟩⟩,⟨⟨⟨Z165,Z5045,Z165,Z165⟩,⟨(R u26 Z1322 26),Z5854,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u113 Z2508 113),Z7507,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨(R u26 Z475 26),(R Z5180 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2708 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z5355 u27 27) u91 91) u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1968,(R (R Z7201 u64 64) u128 128),Z1968,Z1968⟩,Z2946,(R (R Z4472 u27 27) u91 91)⟩,⟨⟨(R u87 Z1084 87),(R (R Z5694 u27 27) u91 91),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u43 Z2243 43),(R (R Z7345 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3180 u30 30) u64 64),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4931,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1183 87),Z5732,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z2299 45),(R (R Z7390 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u65 Z233 65),(R Z5078 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1460 u90 90) u91 91),(R (R Z6766 u16 16) u80 80),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u113 Z2550 113),Z7595,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩,⟨⟨(R u107 Z556 107),(R (R Z5254 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1777,Z6969,Z1777,Z1777⟩,(R (R Z2784 u86 86) u102 102),(R (R Z3926 u27 27) u91 91)⟩,⟨⟨(R Z986 u91 91),Z5410,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2055,(R (R Z7256 u64 64) u128 128),Z2055,Z2055⟩,Z2999,Z4520⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5000 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1212 22),Z5776,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u45 Z2331 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3436⟩,⟨⟨(R u72 Z335 72),(R Z5139 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u94 Z1549 94),Z6806,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2616 113),Z7650,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3735⟩,⟨⟨(R Z614 u80 80),Z5272,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1849,Z7012,Z1849,Z1849⟩,(R u87 Z2831 87),(R (R (R Z4141 u27 27) u78 78) u91 91)⟩,⟨⟨Z1004,(R (R Z5665 u27 27) u91 91),Z1004,Z1004⟩,⟨(R Z2096 u102 102),(R (R Z7299 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z3078 u64 64),Z4604⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5021 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z5830 u102 102),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7464,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3500⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z5162 u78 78),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u87 Z1607 87),(R (R Z6916 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2665,Z7728,Z2665,Z2665⟩,Z3799⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5299,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u45 Z1892 45),(R (R Z7178 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2879,(R Z4224 u102 102)⟩,⟨⟨Z1030,(R (R (R Z5682 u27 27) u91 91) u102 102),Z1030,Z1030⟩,⟨(R u43 Z2222 43),(R (R Z7327 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3119 45),Z4680⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5052,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5867,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u113 Z2512 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩,⟨⟨Z489,(R Z5188 u78 78),Z489,Z489⟩,⟨(R u94 Z1653 94),Z6936,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2720 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5360 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2015,Z7217,Z2015,Z2015⟩,(R u26 Z2961 26),(R (R (R Z4484 u27 27) u91 91) u102 102)⟩,⟨⟨(R u22 Z1099 22),(R (R Z5698 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u43 Z2247 43),(R (R Z7351 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u94 Z3191 94),(R (R (R Z4909 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4935,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1188 87),Z5751,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z2310 45),(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨(R u22 Z255 22),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1464 u91 91),(R (R Z6771 u16 16) u80 80),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u113 Z2554 113),Z7614,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3686⟩,⟨⟨(R Z586 u16 16),Z5259,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1781,Z6974,Z1781,Z1781⟩,Z2795,Z4084⟩,⟨⟨Z992,(R (R Z5653 u27 27) u91 91),Z992,Z992⟩,⟨Z2063,(R (R Z7277 u64 64) u128 128),Z2063,Z2063⟩,(R u107 Z3031 107),(R Z4558 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5007,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5784,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u45 Z2335 45),Z7429,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨(R u72 Z382 72),(R Z5147 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94),Z6835,(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94)⟩,⟨Z2645,(R (R Z7672 u64 64) u128 128),Z2645,Z2645⟩,Z3756⟩,⟨⟨Z618,Z5276,Z618,Z618⟩,⟨Z1858,Z7032,Z1858,Z1858⟩,Z2841,(R Z4156 u78 78)⟩,⟨⟨Z1008,(R (R Z5669 u27 27) u91 91),Z1008,Z1008⟩,⟨(R Z2177 u41 41),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R Z3099 u128 128),Z4618⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5032 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1306 u91 91),(R Z5836 u102 102),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7482 u64 64) u128 128),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3545⟩,⟨⟨(R u65 Z437 65),(R (R Z5166 u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1614,(R (R Z6920 u16 16) u80 80),Z1614,Z1614⟩,⟨Z2673,(R (R Z7753 u64 64) u128 128),Z2673,Z2673⟩,Z3828⟩,⟨⟨(R Z696 u30 30),Z5306,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1953,(R (R Z7186 u16 16) u80 80),Z1953,Z1953⟩,Z2889,Z4248⟩,⟨⟨Z1036,(R (R (R Z5686 u27 27) u91 91) u102 102),Z1036,Z1036⟩,⟨(R u107 Z2228 107),(R (R Z7332 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3139 109),Z4696⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5056,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1426 26),Z5872,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u113 Z2516 113),Z7568,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5192 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6945 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2734,(R (R Z7848 u64 64) u128 128),Z2734,Z2734⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5376,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2021 u47 47),Z7227,(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2975,(R (R Z4494 u27 27) u91 91)⟩,⟨⟨(R u22 Z1107 22),(R (R Z5702 u27 27) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u43 Z2251 43),(R (R Z7358 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u94 Z3204 94),(R Z4914 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4992 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1192 87),(R Z5761 u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z2316 109),Z7406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨Z300,(R (R (R Z5131 u27 27) u78 78) u91 91),Z300,Z300⟩,⟨(R Z1490 u30 30),(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2558 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨(R Z591 u16 16),Z5263,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1815 107),Z6980,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u87 Z2817 87),Z4104⟩,⟨⟨Z996,(R (R Z5657 u27 27) u91 91),Z996,Z996⟩,⟨(R u72 Z2082 72),(R (R Z7289 u64 64) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z3047 u91 91),Z4568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5011,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5795 u102 102),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u45 Z2339 45),Z7434,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨(R u72 Z391 72),(R Z5151 u78 78),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1576,(R (R Z6901 u16 16) u80 80),Z1576,Z1576⟩,⟨Z2650,(R (R Z7684 u64 64) u128 128),Z2650,Z2650⟩,Z3761⟩,⟨⟨(R u45 Z628 45),(R Z5288 u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1875,(R (R Z7054 u16 16) u80 80),Z1875,Z1875⟩,Z2856,(R Z4172 u78 78)⟩,⟨⟨Z1020,(R (R Z5673 u27 27) u91 91),Z1020,Z1020⟩,⟨(R Z2202 u105 105),(R (R Z7310 u16 16) u80 80),(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R Z3103 u128 128),(R Z4628 u102 102)⟩⟩,⟨⟨⟨Z150,Z5039,Z150,Z150⟩,⟨(R u26 Z1315 26),Z5841,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u49 Z2490 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩,⟨⟨(R Z455 u105 105),(R (R Z5171 u78 78) u102 102),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1630,(R (R Z6926 u16 16) u80 80),Z1630,Z1630⟩,⟨Z2677,(R (R Z7765 u64 64) u128 128),Z2677,Z2677⟩,Z3854⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5312,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1964,Z7191,Z1964,Z1964⟩,(R u113 Z2928 113),Z4274⟩,⟨⟨Z1041,(R (R Z5690 u27 27) u91 91),Z1041,Z1041⟩,⟨(R u107 Z2239 107),(R (R Z7339 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3147 109),Z4704⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5064 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1430,Z6719,Z1430,Z1430⟩,⟨(R u113 Z2521 113),Z7574,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3654⟩,⟨⟨(R u43 Z519 43),Z5202,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6958 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u22 Z2749 22),Z3879⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5388,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R Z2046 u111 111),(R (R Z7237 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2986,(R (R Z4499 u27 27) u91 91)⟩,⟨⟨(R (R u22 Z1121 22) u30 30),(R (R Z5706 u27 27) u91 91),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u107 Z2271 107),(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3229,(R Z4919 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4928,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1180 87),(R Z5727 u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2276 107),(R (R Z7383 u16 16) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z5071 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1457,Z6760,Z1457,Z1457⟩,⟨(R u49 Z2527 49),Z7586,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3672⟩,⟨⟨(R u107 Z545 107),(R (R Z5251 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,Z6964,Z1755,Z1755⟩,(R Z2781 u102 102),Z3884⟩,⟨⟨(R Z960 u27 27),Z5406,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2051,Z7252,Z2051,Z2051⟩,(R Z2996 u90 90),(R (R Z4508 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4997 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1198 87),(R Z5766 u102 102),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7415,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3432⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u94 Z1500 94),Z6794,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u113 Z2605 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3722⟩,⟨⟨Z611,Z5268,Z611,Z611⟩,⟨Z1837,Z6997,Z1837,Z1837⟩,(R u87 Z2822 87),Z4120⟩,⟨⟨Z1001,(R (R Z5662 u27 27) u91 91),Z1001,Z1001⟩,⟨(R u72 Z2093 72),(R (R Z7295 u16 16) u80 80),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z3074 u64 64),(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z87,Z5017,Z87,Z87⟩,⟨(R u72 Z1246 72),Z5814,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2435,Z7449,Z2435,Z2435⟩,Z3465⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5156 u78 78),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1601,Z6907,Z1601,Z1601⟩,⟨Z2659,(R (R Z7711 u64 64) u128 128),Z2659,Z2659⟩,Z3773⟩,⟨⟨(R u109 Z663 109),Z5294,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1887,(R (R Z7175 u16 16) u80 80),Z1887,Z1887⟩,Z2867,(R (R Z4206 u27 27) u91 91)⟩,⟨⟨Z1027,(R (R Z5678 u27 27) u91 91),Z1027,Z1027⟩,⟨(R u43 Z2212 43),(R (R Z7321 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3113 45),Z4673⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5046,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u26 Z1323 26),Z5855,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u113 Z2509 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨(R u26 Z476 26),(R Z5181 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6933,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2712 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3862⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5357 u27 27) u91 91),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1969,Z7211,Z1969,Z1969⟩,(R u26 Z2950 26),(R (R Z4474 u27 27) u91 91)⟩,⟨⟨(R Z1093 u86 86),(R (R Z5695 u27 27) u91 91),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2244 43),(R (R Z7346 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3181 u30 30) u64 64),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4932,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1185 87),Z5747,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 Z2300 45),(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z237 65),(R Z5083 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1461 u90 90) u91 91),(R (R Z6767 u16 16) u80 80),(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨(R u113 Z2551 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3682⟩,⟨⟨(R Z559 u91 91),(R (R Z5255 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1778 u102 102),(R (R Z6970 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R (R Z2785 u86 86) u102 102),(R Z4052 u78 78)⟩,⟨⟨Z989,Z5411,Z989,Z989⟩,⟨Z2057,(R (R Z7271 u64 64) u128 128),Z2057,Z2057⟩,(R u43 Z3005 43),(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5001 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1214 22),Z5777,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 Z2332 45),Z7423,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3437⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z5140 u78 78) u102 102),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u86 86) u90 90) 94),Z6814,(R u94 (R (R (R Z1566 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1566 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2617 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3737⟩,⟨⟨Z615,Z5273,Z615,Z615⟩,⟨Z1850,(R (R Z7015 u64 64) u128 128),Z1850,Z1850⟩,(R u87 Z2833 87),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨Z1005,(R (R Z5666 u27 27) u91 91),Z1005,Z1005⟩,⟨Z2155,(R (R Z7303 u16 16) u80 80),Z2155,Z2155⟩,Z3087,Z4608⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5023,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5831 u102 102),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7467 u64 64) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3505⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z5163 u78 78),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1608,(R (R Z6917 u16 16) u80 80),Z1608,Z1608⟩,⟨Z2667,(R (R Z7729 u64 64) u128 128),Z2667,Z2667⟩,Z3800⟩,⟨⟨(R Z693 u16 16),Z5300,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1913,(R (R Z7181 u16 16) u80 80),Z1913,Z1913⟩,Z2882,Z4232⟩,⟨⟨Z1031,(R (R (R Z5683 u27 27) u91 91) u102 102),Z1031,Z1031⟩,⟨(R u43 Z2223 43),(R (R Z7328 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45),Z4684⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5053,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1413,Z5868,Z1413,Z1413⟩,⟨(R u113 Z2513 113),Z7562,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩,⟨⟨Z500,(R Z5189 u78 78),Z500,Z500⟩,⟨(R u94 Z1662 94),Z6938,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2725 113),Z7844,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5361 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2017 u47 47),Z7223,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u26 Z2962 26),(R (R Z4488 u27 27) u91 91)⟩,⟨⟨(R u22 Z1101 22),(R (R Z5699 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u43 Z2248 43),(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u94 Z3193 94),(R Z4911 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4936,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1189 87),(R Z5753 u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z2311 45),(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3337⟩,⟨⟨Z256,(R (R (R Z5128 u27 27) u78 78) u91 91),Z256,Z256⟩,⟨Z1466,(R (R Z6773 u16 16) u80 80),Z1466,Z1466⟩,⟨(R u113 Z2555 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3689⟩,⟨⟨(R Z587 u16 16),(R Z5260 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1782 u102 102),Z6975,(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2801,Z4088⟩,⟨⟨Z993,(R (R Z5654 u27 27) u91 91),Z993,Z993⟩,⟨Z2066,Z7283,Z2066,Z2066⟩,(R u107 Z3033 107),(R Z4560 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5008,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1232 87),Z5786,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 Z2336 45),Z7430,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨(R u72 Z383 72),(R Z5148 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u94 (R (R (R Z1571 u78 78) u86 86) u90 90) 94),(R (R Z6847 u64 64) u128 128),(R u94 (R (R (R Z1571 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1571 u78 78) u86 86) u90 90) 94)⟩,⟨Z2646,Z7678,Z2646,Z2646⟩,Z3758⟩,⟨⟨(R u45 Z622 45),Z5279,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1859,(R (R Z7033 u64 64) u128 128),Z1859,Z1859⟩,Z2844,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨Z1016,(R (R Z5670 u27 27) u91 91),Z1016,Z1016⟩,⟨(R Z2178 u41 41),(R (R Z7307 u16 16) u80 80),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R Z3100 u128 128),Z4620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5033 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1309 26),(R Z5837 u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z7484,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,Z3548⟩,⟨⟨(R u65 Z440 65),(R (R Z5168 u78 78) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1618 87),(R (R Z6921 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2674,Z7759,Z2674,Z2674⟩,Z3829⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5307,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1955,(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),Z1955,Z1955⟩,(R Z2890 u128 128),Z4250⟩,⟨⟨Z1037,(R (R Z5687 u27 27) u91 91),Z1037,Z1037⟩,⟨(R u107 Z2229 107),(R (R Z7333 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3141 109),Z4700⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5057 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1427 26),(R (R Z6715 u16 16) u80 80),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2517 113),Z7570,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5196 u27 27) u91 91),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6946,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u22 Z2743 22),(R (R Z7850 u64 64) u128 128),(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5377,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2026,Z7228,Z2026,Z2026⟩,Z2978,(R (R Z4496 u27 27) u91 91)⟩,⟨⟨(R u22 Z1108 22),(R (R Z5703 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u43 Z2252 43),(R (R Z7360 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3205 u128 128),(R Z4915 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4993 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1193 87),(R Z5762 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2317 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u94 Z1493 94),Z6779,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u49 Z2576 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3712⟩,⟨⟨Z593,Z5264,Z593,Z593⟩,⟨(R u107 Z1819 107),Z6982,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2818,Z4108⟩,⟨⟨Z997,(R (R Z5658 u27 27) u91 91),Z997,Z997⟩,⟨Z2083,(R (R Z7291 u64 64) u128 128),Z2083,Z2083⟩,Z3052,Z4572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1236 87),Z5803,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 Z2356 109),Z7440,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R u72 Z392 72),(R Z5152 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1582,Z6902,Z1582,Z1582⟩,⟨Z2651,(R (R Z7687 u64 64) u128 128),Z2651,Z2651⟩,Z3762⟩,⟨⟨(R u45 Z634 45),(R Z5289 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1877,(R (R Z7055 u16 16) u80 80),Z1877,Z1877⟩,(R Z2861 u64 64),(R Z4176 u78 78)⟩,⟨⟨Z1021,(R (R Z5674 u27 27) u91 91),Z1021,Z1021⟩,⟨(R Z2203 u105 105),(R (R Z7316 u16 16) u80 80),(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R Z3104 u128 128),(R Z4636 u102 102)⟩⟩,⟨⟨⟨Z156,Z5042,Z156,Z156⟩,⟨(R u26 Z1316 26),Z5850,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u49 Z2505 49),Z7489,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3593⟩,⟨⟨Z459,(R Z5175 u78 78),Z459,Z459⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z6927 u16 16) u80 80),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2678,(R (R Z7768 u64 64) u128 128),Z2678,Z2678⟩,Z3858⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5352 u27 27) u91 91),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1965,Z7192,Z1965,Z1965⟩,(R u113 Z2934 113),Z4276⟩,⟨⟨Z1042,(R (R Z5691 u27 27) u91 91),Z1042,Z1042⟩,⟨(R u107 Z2240 107),(R (R Z7341 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109),Z4708⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5065 u78 78) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1431,Z6726,Z1431,Z1431⟩,⟨Z2522,Z7576,Z2522,Z2522⟩,Z3656⟩,⟨⟨(R u43 Z521 43),(R (R Z5247 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1731,Z6959,Z1731,Z1731⟩,(R u22 Z2750 22),Z3880⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5393 u102 102),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R Z2047 u111 111),Z7238,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2989,(R (R Z4500 u27 27) u91 91)⟩,⟨⟨(R u87 Z1175 87),(R (R Z5707 u27 27) u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2272 107),(R (R Z7377 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3232 u47 47) u64 64),(R Z4920 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4929 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1181 87),(R Z5729 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2277 107),(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u65 Z227 65),(R Z5072 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1458,(R (R Z6764 u16 16) u80 80),Z1458,Z1458⟩,⟨(R u49 Z2528 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩,⟨⟨(R u107 Z547 107),(R (R Z5252 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1771,Z6966,Z1771,Z1771⟩,(R Z2782 u86 86),Z3885⟩,⟨⟨(R u87 Z968 87),Z5407,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2052,Z7253,Z2052,Z2052⟩,(R Z2997 u90 90),(R (R Z4510 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4998 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1199 87),(R Z5767 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2329,Z7419,Z2329,Z2329⟩,Z3433⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u94 Z1501 94),Z6801,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2613 113),Z7647,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3724⟩,⟨⟨(R Z612 u80 80),(R Z5269 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1841,Z6999,Z1841,Z1841⟩,(R u87 Z2823 87),(R Z4124 u78 78)⟩,⟨⟨Z1002,(R (R Z5663 u27 27) u91 91),Z1002,Z1002⟩,⟨(R u72 Z2094 72),(R (R Z7296 u16 16) u80 80),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R Z3075 u64 64),Z4596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5019,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z1247 72),Z5816,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7451,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3467⟩,⟨⟨(R u72 Z402 72),(R Z5158 u78 78),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1602,Z6913,Z1602,Z1602⟩,⟨Z2662,Z7714,Z2662,Z2662⟩,Z3793⟩,⟨⟨(R u109 Z664 109),Z5296,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1888,(R (R Z7176 u16 16) u80 80),Z1888,Z1888⟩,Z2872,(R (R Z4208 u27 27) u91 91)⟩,⟨⟨Z1028,(R (R Z5679 u27 27) u91 91),Z1028,Z1028⟩,⟨(R u43 Z2213 43),(R (R Z7322 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45),Z4675⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5050,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u26 Z1327 26),Z5858,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u113 Z2510 113),Z7518,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3616⟩,⟨⟨(R u26 Z478 26),(R Z5182 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6934,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2713 113),Z7828,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3863⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5358 u27 27) u91 91),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1999,Z7215,Z1999,Z1999⟩,Z2958,(R (R Z4476 u27 27) u91 91)⟩,⟨⟨(R u22 Z1096 22),(R (R Z5696 u27 27) u91 91),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u43 Z2245 43),(R (R Z7348 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3182 u30 30) u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4933,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1186 87),Z5748,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z2301 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3317⟩,⟨⟨(R u65 Z239 65),(R Z5085 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1462 u90 90) u91 91),(R (R Z6768 u16 16) u80 80),(R (R Z1462 u90 90) u91 91),(R (R Z1462 u90 90) u91 91)⟩,⟨(R u113 Z2552 113),Z7608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3683⟩,⟨⟨Z565,(R (R Z5256 u27 27) u91 91),Z565,Z565⟩,⟨(R Z1779 u102 102),Z6971,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R (R Z2786 u86 86) u102 102),(R (R Z4076 u27 27) u91 91)⟩,⟨⟨Z990,Z5413,Z990,Z990⟩,⟨Z2060,Z7272,Z2060,Z2060⟩,(R u43 Z3011 43),Z4554⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5004 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1216 22),Z5780,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u45 Z2333 45),Z7424,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3439⟩,⟨⟨(R u87 Z346 87),(R Z5141 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z6824,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨Z2626,(R (R Z7666 u64 64) u128 128),Z2626,Z2626⟩,Z3739⟩,⟨⟨(R Z616 u80 80),Z5274,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1853,(R (R Z7021 u64 64) u128 128),Z1853,Z1853⟩,Z2834,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨Z1006,(R (R Z5667 u27 27) u91 91),Z1006,Z1006⟩,⟨Z2175,(R (R Z7304 u16 16) u80 80),Z2175,Z2175⟩,Z3093,Z4612⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5026,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5833 u102 102),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7473 u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3506⟩,⟨⟨(R u1 Z414 1),(R Z5164 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1612 87),(R (R Z6918 u16 16) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2671,(R (R Z7732 u64 64) u128 128),Z2671,Z2671⟩,Z3823⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5301,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1939 u102 102),(R (R Z7183 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2887 u128 128),Z4240⟩,⟨⟨Z1032,(R (R (R Z5684 u27 27) u91 91) u102 102),Z1032,Z1032⟩,⟨(R u43 Z2224 43),(R (R Z7330 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3134 109),Z4688⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5054,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u26 Z1424 26),Z5869,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2514 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5190 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1676 u80 80) u128 128),Z6942,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u113 Z2726 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5362 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2018 u47 47),Z7225,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u26 Z2965 26),(R (R Z4490 u27 27) u91 91)⟩,⟨⟨(R u22 Z1102 22),(R (R Z5700 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u43 Z2249 43),(R (R Z7354 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u94 Z3202 94),(R Z4912 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4940 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1190 87),Z5758,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z7399,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3339⟩,⟨⟨(R u22 Z267 22),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1477,(R (R Z6775 u16 16) u80 80),Z1477,Z1477⟩,⟨(R u113 Z2556 113),Z7623,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3707⟩,⟨⟨(R Z588 u16 16),Z5261,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1789 43),Z6977,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2804,(R Z4092 u102 102)⟩,⟨⟨Z994,(R (R (R Z5655 u27 27) u91 91) u102 102),Z994,Z994⟩,⟨(R Z2072 u8 8),(R (R Z7286 u64 64) u128 128),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u107 Z3037 107),Z4562⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5009,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z5792 u102 102),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u45 Z2337 45),Z7432,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩,⟨⟨(R u72 Z385 72),(R (R Z5149 u78 78) u102 102),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1572,Z6879,Z1572,Z1572⟩,⟨Z2647,(R (R Z7681 u64 64) u128 128),Z2647,Z2647⟩,Z3759⟩,⟨⟨(R u45 Z625 45),Z5282,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1862,(R (R Z7036 u64 64) u128 128),Z1862,Z1862⟩,Z2847,(R Z4166 u78 78)⟩,⟨⟨Z1017,(R (R Z5671 u27 27) u91 91),Z1017,Z1017⟩,⟨Z2199,(R (R Z7308 u16 16) u80 80),Z2199,Z2199⟩,(R Z3101 u128 128),(R Z4624 u102 102)⟩⟩,⟨⟨⟨Z139,(R Z5034 u102 102),Z139,Z139⟩,⟨(R u26 Z1310 26),Z5839,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z7485 u64 64) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,Z3570⟩,⟨⟨(R u65 Z446 65),(R (R Z5169 u78 78) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1621 u91 91),(R (R Z6922 u16 16) u80 80),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨Z2675,(R (R Z7762 u64 64) u128 128),Z2675,Z2675⟩,Z3830⟩,⟨⟨Z724,Z5308,Z724,Z724⟩,⟨Z1956,Z7189,Z1956,Z1956⟩,(R Z2891 u128 128),Z4252⟩,⟨⟨Z1038,(R (R Z5688 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u107 Z2230 107),(R (R Z7337 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3143 109),Z4701⟩⟩,⟨⟨⟨Z187,(R (R (R Z5061 u27 27) u78 78) u91 91),Z187,Z187⟩,⟨(R u26 Z1428 26),Z6717,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2518 113),Z7571,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5198,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6947,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2745,(R (R Z7851 u64 64) u128 128),Z2745,Z2745⟩,Z3877⟩,⟨⟨Z883,(R Z5382 u102 102),Z883,Z883⟩,⟨(R Z2043 u111 111),Z7234,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2983,(R (R Z4497 u27 27) u91 91)⟩,⟨⟨(R u22 Z1111 22),(R (R Z5704 u27 27) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u107 Z2269 107),(R (R (R (R Z7361 u16 16) u64 64) u80 80) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3211,(R Z4917 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4994 u27 27) u91 91) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1194 87),(R Z5763 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z2325 109),Z7411,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u94 Z1494 94),Z6781,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u49 Z2579 49),Z7633,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3713⟩,⟨⟨Z594,Z5265,Z594,Z594⟩,⟨(R u107 Z1828 107),Z6988,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2819,Z4112⟩,⟨⟨Z998,(R (R Z5659 u27 27) u91 91),Z998,Z998⟩,⟨(R u72 Z2084 72),(R (R Z7292 u64 64) u128 128),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z3056,Z4578⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5013 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z5805,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u109 Z2358 109),Z7442,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3462⟩,⟨⟨(R u72 Z395 72),(R Z5153 u78 78),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1588,Z6904,Z1588,Z1588⟩,⟨Z2652,Z7693,Z2652,Z2652⟩,Z3763⟩,⟨⟨(R u109 Z657 109),(R Z5290 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1884,(R (R Z7056 u16 16) u80 80),Z1884,Z1884⟩,(R Z2864 u64 64),(R Z4180 u78 78)⟩,⟨⟨Z1024,(R (R Z5675 u27 27) u91 91),Z1024,Z1024⟩,⟨(R Z2204 u105 105),(R (R Z7318 u16 16) u80 80),(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z3105,(R Z4644 u102 102)⟩⟩,⟨⟨⟨Z161,Z5043,Z161,Z161⟩,⟨(R u26 Z1317 26),Z5852,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u113 Z2506 113),Z7497,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3610⟩,⟨⟨(R u26 Z471 26),(R Z5176 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z6928 u16 16) u80 80),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2679,(R (R Z7814 u64 64) u128 128),Z2679,Z2679⟩,Z3859⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5353 u27 27) u91 91),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1966,Z7198,Z1966,Z1966⟩,(R u113 Z2937 113),Z4308⟩,⟨⟨(R u87 Z1082 87),(R (R Z5692 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u109 Z3151 109),Z4712⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z5067 u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1432,(R (R Z6730 u64 64) u128 128),Z1432,Z1432⟩,⟨(R u49 Z2523 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3658⟩,⟨⟨(R u43 Z525 43),(R (R Z5248 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1742,Z6960,Z1742,Z1742⟩,(R u22 Z2754 22),Z3881⟩,⟨⟨(R Z932 u86 86),(R Z5396 u102 102),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z2048 u111 111),Z7244,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2993,(R (R Z4502 u27 27) u91 91)⟩,⟨⟨(R u87 Z1176 87),Z5708,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2273 107),(R (R Z7379 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4925 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24881 ok24881)
