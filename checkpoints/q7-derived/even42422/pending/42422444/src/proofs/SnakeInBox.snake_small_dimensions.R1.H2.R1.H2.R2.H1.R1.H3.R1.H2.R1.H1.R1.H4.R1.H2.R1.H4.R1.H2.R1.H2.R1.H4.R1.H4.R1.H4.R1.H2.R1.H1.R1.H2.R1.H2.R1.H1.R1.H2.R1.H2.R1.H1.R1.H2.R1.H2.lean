import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s28289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 855780697969049742) (lf 9372081028500401651824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 115458116829196) (lf 14027448519) (lf 14027448519)) (lf 16577880275)) (node (node (lf 918820095555379338) (lf 8043618164838932889616) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639145) (lf 11141390374) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 9076545764274534137878) (lf 14832804037) (lf 14832804037)) (lf 140204713140467)) (node (node (lf 30238650327047) (lf 7822338307344378200092) (lf 30238650327047) (lf 30238650327047)) (node (lf 9371806279240076607646) (lf 7748263089678137262088) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 9224281855247157641254) (lf 138003407855819) (lf 138003407855819)) (lf 3449251)) (node (node (lf 270367) (lf 8043618181331607306286) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 9076743914961557405704) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 9076897070334237114436) (lf 1777873) (lf 1777873)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 16174686381) (lf 1107974028146950152) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 82472901722126) (lf 5436465169) (lf 5436465169)) (lf 136905641074869)) (node (node (lf 113811198697611) (lf 7527109335172172431384) (lf 113811198697611) (lf 113811198697611)) (node (lf 8254873651) (lf 141303619682354) (lf 8254873651) (lf 8254873651)) (node (lf 122609976631495) (lf 9224254824853300346902) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019261)) (node (node (lf 963857191877664914) (lf 7527046288075924013086) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548465) (lf 9224011622776840503304) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 945863679390810162) (lf 6241755165) (lf 6241755165)) (lf 3457297)) (node (node (lf 3154436103) (lf 9372026953419035902006) (lf 3154436103) (lf 3154436103)) (node (lf 129207314784459) (lf 7453124193896525578252) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056427) (lf 9076861042636729712710) (lf 2056427) (lf 2056427)) (lf 3539273))) (node (node (node (lf 110512261243017) (lf 963877533244899358) (lf 110512261243017) (lf 110512261243017)) (node (lf 2007221) (lf 1107974028415385612) (lf 2007221) (lf 2007221)) (node (lf 50033618231379) (lf 7453367389375915655182) (lf 50033618231379) (lf 50033618231379)) (lf 13798732086666477617206)) (node (node (lf 82209907429036952849072136) (lf 8043492070646436053020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107757) (lf 17248600134) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 129752439291926) (lf 5973401685) (lf 5973401685)) (lf 115457138711704186634616894)) (node (node (lf 6107389983) (lf 7896044219945569435678) (lf 6107389983) (lf 6107389983)) (node (lf 46734412128261) (lf 9002758780282980319240) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 1062964968028782642) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 12416524425) (lf 9150566947541339553850) (lf 12416524425) (lf 12416524425)) (node (lf 44535388872717) (lf 7748380185467472363532) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 137453047332946) (lf 132507057627309) (lf 132507057627309)) (lf 3293523))) (node (node (node (lf 42334217707533) (lf 6715317483540607893520) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 882794047717539862) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 8707809036785230168078) (lf 1744981) (lf 1744981)) (lf 66528440393785)) (node (node (lf 14295474323) (lf 8043591149838238384156) (lf 14295474323) (lf 14295474323)) (node (lf 8523341883) (lf 17248977012) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 7453367402570055188518) (lf 16711885001) (lf 16711885001)) (lf 1056881)) (node (node (lf 4228112399) (lf 9371927861033094037534) (lf 4228112399) (lf 4228112399)) (node (lf 12027664488512367419398) (lf 9224254817156718952456) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 761945) (lf 8707755023276515573828) (lf 761945) (lf 761945)) (lf 3326251)) (node (node (lf 12684992653) (lf 9372026965513663807564) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 107761535320076) (lf 130305886822541) (lf 130305886822541)) (lf 139654084772014) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 3288703017) (lf 2105377) (lf 3288703017) (lf 3288703017)) (node (lf 13893198023) (lf 134149814779916) (lf 13893198023) (lf 13893198023)) (lf 68727597867093)) (node (node (lf 1171471) (lf 9372026932528314974224) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 1107976778603741222) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 945838390623223830) (lf 65426915254355) (lf 65426915254355)) (lf 140204578791643)) (node (node (lf 10256777031044749778950) (lf 8043708243428550230044) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 499769) (lf 9076428662987640897544) (lf 499769) (lf 499769)) (node (lf 1126021967399051466) (lf 9224317884044176670758) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3178761)) (node (node (lf 1319071) (lf 9371864822732938641460) (lf 1319071) (lf 1319071)) (node (lf 7969930299079227113608) (lf 135249057988616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 111063962566726) (lf 1712289) (lf 1712289)) (lf 3473729))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 13745036271623) (lf 13745036271623)) (node (lf 32439284441139) (lf 747686058225090572) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 7748380186566983991310) (lf 7583965201) (lf 7583965201)) (lf 1117027414004367540)) (node (node (lf 927837191354318991) (lf 7896107267041817853976) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705696443) (lf 141304022384690) (lf 137451705696443) (lf 137451705696443)) (node (lf 118211661586583) (lf 8707754997987748134934) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419772)) (node (node (lf 1253401) (lf 6862999530218191224862) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 7748308125674411048968) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 909835981346619442) (lf 16980353243) (lf 16980353243)) (lf 3277079)) (node (node (lf 100067236446375) (lf 8043681238323460374586) (lf 100067236446375) (lf 100067236446375)) (node (lf 8043708269824413548682) (lf 9002650696090946486284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 115462277578826) (lf 68727060930637) (lf 68727060930637)) (lf 3260747))) (node (node (node (lf 109962438312073) (lf 963877534855512118) (lf 109962438312073) (lf 109962438312073)) (node (lf 34638307680279) (lf 88520215904270) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823505596499) (lf 9002893891570336563214) (lf 185823505596499) (lf 185823505596499)) (lf 140204444672183)) (node (node (lf 97316510998665) (lf 9371657643955939688476) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107357) (lf 13557309514) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 9224434968838395494422) (lf 8120901717) (lf 8120901717)) (lf 140204578889919)) (node (node (lf 1286173) (lf 9297996769550045495326) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246212) (lf 891787497708077064) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070927) (lf 16375513138) (lf 14967070927) (lf 14967070927)) (lf 3359007)) (node (node (lf 163831125229612) (lf 9372080998813587701818) (lf 163831125229612) (lf 163831125229612)) (node (lf 130306155323595) (lf 9076545758776975998988) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 134156257230956) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3473749))) (node (node (node (lf 42334217805837) (lf 6862900443329807499280) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986675685179542) (lf 17248206870) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12544308438262711230532) (lf 134149948997646) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1153058410315284696)) (node (node (lf 14295670937) (lf 9371765730346996776988) (lf 14295670937) (lf 14295670937)) (node (lf 4228243487) (lf 16778535034) (lf 4228243487) (lf 4228243487)) (node (lf 6241869907) (lf 7453376409769309945894) (lf 6241869907) (lf 6241869907)) (lf 2105585)) (node (node (lf 52231030431767) (lf 9371864816135868874792) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661167575234) (lf 8707754990291166740488) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056849) (lf 111063828348996) (lf 1056849) (lf 1056849)) (lf 3359023)) (node (node (lf 1433647) (lf 9298140911126400680014) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 9224254819355742208012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385) (lf 3285391)))) (node (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 1157502079175065608) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 9076897039547911536652) (lf 13893197967) (lf 13893197967)) (lf 1675407239156768820)) (node (node (lf 43433863667727) (lf 7895909108658213191704) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 108862456250418) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 1107967979624480790) (lf 65426781003799) (lf 65426781003799)) (lf 9372081034555501134042)) (node (node (lf 118207768879251) (lf 8855419025868775440412) (lf 118207768879251) (lf 118207768879251)) (node (lf 1056817) (lf 639585917232857096) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 137450094542886) (lf 6241869909) (lf 6241869909)) (lf 3293453)) (node (node (lf 12148121769) (lf 9150422830154240180278) (lf 12148121769) (lf 12148121769)) (node (lf 972891882211803272) (lf 9224434961141814099976) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990851) (lf 9224281872839343685702) (lf 1990851) (lf 1990851)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 945844441829752844) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 9076545759876487626766) (lf 14027448465) (lf 14027448465)) (lf 8523817079)) (node (node (lf 26939175854093) (lf 6420178592157042720796) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548349) (lf 1157554859760517188) (lf 1548349) (lf 1548349)) (node (lf 135804653068439) (lf 7748542320551616135190) (lf 135804653068439) (lf 135804653068439)) (lf 139105067245805)) (node (node (lf 10268893321) (lf 7527091324072197799966) (lf 10268893321) (lf 10268893321)) (node (lf 2105505) (lf 9076473698983914684424) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 1098987168514752562) (lf 14832803997) (lf 14832803997)) (lf 3473689)) (node (node (lf 1384489) (lf 8043699252721969889338) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 7305586270103599759372) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 134153975529546) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3490125))) (node (node (node (lf 13624270987) (lf 981897981551394894) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258007) (lf 10805690382) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361377491) (lf 108861181181966) (lf 133605361377491) (lf 133605361377491)) (lf 135805995245751)) (node (node (lf 7674638256168252833928) (lf 6715389547731715719196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091061) (lf 14094180434) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 891803990382493734) (lf 8120901657) (lf 8120901657)) (lf 17114783967)) (node (node (lf 12684861581) (lf 8043699237328807100446) (lf 12684861581) (lf 12684861581)) (node (lf 116561655931074) (lf 1107960283043086344) (lf 116561655931074) (lf 116561655931074)) (node (lf 17114587351) (lf 1108015258624950322) (lf 17114587351) (lf 17114587351)) (lf 3424553)) (node (node (lf 1417261) (lf 9371909869724328706120) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 945832893065084940) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 137455329034356) (lf 17114734799) (lf 17114734799)) (lf 3539287))) (node (node (node (lf 112709673787531) (lf 8043492064049366286352) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825655833) (lf 1157559254720086038) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 9076897040647423164430) (lf 121510330785989) (lf 121510330785989)) (lf 2056315)) (node (node (lf 116560313385106) (lf 7822257242551085383708) (lf 116560313385106) (lf 116560313385106)) (node (lf 12819325103) (lf 1157562559026380908) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 9002902911963730853926) (lf 67626072694859) (lf 67626072694859)) (lf 3227907)) (node (node (lf 122606218043535) (lf 8043618180232095678508) (lf 122606218043535) (lf 122606218043535)) (node (lf 40136939708425) (lf 111059801817096) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 8707809066472044118084) (lf 1827033) (lf 1827033)) (lf 3227955)) (node (node (lf 4228243471) (lf 9372026969911710318676) (lf 4228243471) (lf 4228243471)) (node (lf 43435743043599) (lf 8707754992490189996044) (lf 43435743043599) (lf 43435743043599)) (lf 16175177937) (lf 3457393)))) (node (node (node (node (lf 4764803079) (lf 3342715) (lf 4764803079) (lf 4764803079)) (node (lf 11879702673) (lf 945844441561317384) (lf 11879702673) (lf 11879702673)) (node (lf 14966972559) (lf 675618012786769934) (lf 14966972559) (lf 14966972559)) (lf 139104664576181)) (node (node (lf 9961593105864873598982) (lf 7895918115857467949080) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516155) (lf 1318962) (lf 516155) (lf 516155)) (node (lf 135804250415315) (lf 107762206408726) (lf 135804250415315) (lf 135804250415315)) (lf 9372076526007534436538)) (node (node (lf 100615985488019) (lf 9372026939125384740892) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564849) (lf 7748272096877392019464) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 9224471006431507546150) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 1474728) (lf 9371864823832450269238) (lf 1474728) (lf 1474728)) (node (lf 181425459003467) (lf 6124958620587021942796) (lf 181425459003467) (lf 181425459003467)) (node (lf 581671) (lf 129755660517446) (lf 581671) (lf 581671)) (lf 3342661))) (node (node (node (lf 79791760605869319544422404) (lf 878288799225069596) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515701) (lf 1157554856002420748) (lf 1515701) (lf 1515701)) (node (lf 16174948553) (lf 9529868302) (lf 16174948553) (lf 16174948553)) (lf 66528440148023)) (node (node (lf 26939175837705) (lf 7526983236581629083676) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107771) (lf 945864784204152902) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 115458787917846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513899808129212)) (node (node (lf 7969822190145161576584) (lf 7379535385880762466334) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 7453232278088559411208) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 1098989367538040882) (lf 6376087631) (lf 6376087631)) (lf 3277083)) (node (node (lf 11342766217) (lf 8043735281518988918842) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710789) (lf 9224047653772882788364) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 9224480033421971603530) (lf 139104127639725) (lf 139104127639725)) (lf 3162451))) (node (node (node (lf 24740152582149) (lf 5829855753602429288464) (lf 24740152582149) (lf 24740152582149)) (node (lf 135802102669479) (lf 1125988427059118094) (lf 135802102669479) (lf 135802102669479)) (node (lf 8043744303020015894674) (lf 111060204470286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1117028513516011702)) (node (node (lf 10537345171) (lf 9297933718055750565916) (lf 10537345171) (lf 10537345171)) (node (lf 9298010295745849426076) (lf 1108000967859552338) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384921) (lf 1062940778772709414) (lf 14564384921) (lf 14564384921)) (lf 2105473)) (node (node (lf 1302559) (lf 8043744273325080887326) (lf 1302559) (lf 1302559)) (node (lf 4899528711) (lf 7748515291257270468616) (lf 4899528711) (lf 4899528711)) (node (lf 17114587295) (lf 1126035154961088562) (lf 17114587295) (lf 17114587295)) (lf 3195179)) (node (node (lf 7315234829) (lf 9372081006510169096264) (lf 7315234829) (lf 7315234829)) (node (lf 114912724033677) (lf 1125976880844259340) (lf 114912724033677) (lf 114912724033677)) (lf 17114685615) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 9297933711458680799248) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825541145) (lf 882796797234806822) (lf 3825541145) (lf 3825541145)) (node (lf 16443416787) (lf 7305658333195195957270) (lf 16443416787) (lf 16443416787)) (lf 69827243499579)) (node (node (lf 17044108140551) (lf 9150422815860589019164) (lf 17044108140551) (lf 17044108140551)) (node (lf 17114325175) (lf 6124949611188743929864) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 111061815083046) (lf 121510733439179) (lf 121510733439179)) (lf 3318163)) (node (node (lf 999903581619609750) (lf 9371864818334892130348) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912455614661) (lf 9224281838754483224584) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 135253084520516) (lf 1810649) (lf 1810649)) (lf 3391797)) (node (node (lf 105015105872015) (lf 9298239996915272777818) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588720590862) (lf 8707773006888699510796) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16577896691) (lf 3178869))))) (node (node (node (node (node (lf 17314136068) (lf 3408249) (lf 17314136068) (lf 17314136068)) (node (lf 1450033) (lf 9372081032898448162936) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 8707809035685718540300) (lf 114912858267791) (lf 114912858267791)) (lf 16846315731)) (node (node (lf 918828891648401546) (lf 9150422809263519252496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639129) (lf 11141128230) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 9224119716864478986262) (lf 16443416773) (lf 16443416773)) (lf 140204713140459)) (node (node (lf 47830836371463) (lf 8043699236229295472668) (lf 47830836371463) (lf 47830836371463)) (node (lf 516153) (lf 76974940848136) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 115459861659686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 270365) (lf 9372026949020989390894) (lf 270365) (lf 270365)) (node (lf 114912455598217) (lf 9224317867551502254088) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 9224471022924181962820) (lf 2105561) (lf 2105561)) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 11879653521) (lf 725157614727577612) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 9224047654872394416142) (lf 5436448785) (lf 5436448785)) (lf 139104664330421)) (node (node (lf 783713206245908618) (lf 7822257240352062128152) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1007675) (lf 135250735710258) (lf 1007675) (lf 1007675)) (node (lf 135804653068499) (lf 7453376400973216923670) (lf 135804653068499) (lf 135804653068499)) (lf 68727329366109)) (node (node (lf 963870386017198226) (lf 8043555122140730982430) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548449) (lf 6124994647185017716744) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 13153894450) (lf 8389369885) (lf 8389369885)) (lf 3490065)) (node (node (lf 3691307015) (lf 9372062982216054931510) (lf 3691307015) (lf 3691307015)) (node (lf 120410282221707) (lf 7748272099076415275020) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925323) (lf 9224434995226674561094) (lf 1925323) (lf 1925323)) (lf 3162443))) (node (node (node (lf 92369178460297) (lf 981891931754414110) (lf 92369178460297) (lf 92369178460297)) (node (lf 1499191) (lf 1125988426924900364) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 7748515294555805351950) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204444672243)) (node (node (lf 82209907429036952849055752) (lf 8855148809891132719132) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107741) (lf 1157554859894734918) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 134150485868566) (lf 5973401673) (lf 5973401673)) (lf 14093889002893577273406)) (node (node (lf 155035032076316) (lf 8043618172535514284062) (lf 155035032076316) (lf 155035032076316)) (node (lf 1459212463857270853) (lf 9076545756577952743432) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 1098993765584617522) (lf 6375989279) (lf 6375989279)) (lf 3440925)) (node (node (lf 828759099802173576) (lf 9298140900131284402234) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59928551661581) (lf 91268860657676) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 9076861049233799479378) (lf 139104127393965) (lf 139104127393965)) (lf 3342675))) (node (node (node (lf 24740957888517) (lf 6862891436130552741904) (lf 24740957888517) (lf 24740957888517)) (node (lf 855785096552431766) (lf 891801246972297238) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51132995625029) (lf 9002956941965119864846) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955258445950812216)) (node (node (lf 14295670931) (lf 6863008536317934354460) (lf 14295670931) (lf 14295670931)) (node (lf 4228309039) (lf 16509747233) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 7748515307749944885286) (lf 14564270233) (lf 14564270233)) (lf 2105599)) (node (node (lf 6375596047) (lf 9372026940224896368670) (lf 6375596047) (lf 6375596047)) (node (lf 118211393167559) (lf 7453376393276635529224) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 9002902928456405270596) (lf 761937) (lf 761937)) (lf 3391789)) (node (node (lf 15906349229) (lf 9298276018015710412876) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629901) (lf 8707745985290935238668) (lf 130306960629901) (lf 130306960629901)) (lf 131957100495022) (lf 3178861)))) (node (node (node (node (lf 13020315786) (lf 3506553) (lf 13020315786) (lf 13020315786)) (node (lf 3288702993) (lf 141303619682337) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 135249326424076) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867061)) (node (node (lf 25840603766799) (lf 5829873772398985314328) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 1157560355305472038) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907539) (lf 10066739222) (lf 65427317907539) (lf 65427317907539)) (lf 140204578660539)) (node (node (lf 10256777044239291965446) (lf 8043735265026314502172) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499761) (lf 9224002615577585745928) (lf 499761) (lf 499761)) (node (lf 1126020867820241098) (lf 129753513033766) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3211529)) (node (node (lf 1319069) (lf 9372026952319524274228) (lf 1319069) (lf 1319069)) (node (lf 936859236700815496) (lf 137448081276936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9445732885817342951584) (lf 8707773038774536716358) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506497))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (node (lf 168228903354419) (lf 88520081686540) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 91268994875406) (lf 14027448525) (lf 14027448525)) (lf 1135041812513849524)) (node (node (lf 927837191354310794) (lf 9371864807339775852568) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451705696443) (lf 13154656324) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164759) (lf 9002902903167637831702) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658288700)) (node (node (lf 10330573028833030774806) (lf 8043591150937750011934) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105529) (lf 82472499068936) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 945864778902454322) (lf 14832853149) (lf 14832853149)) (lf 3375385)) (node (node (lf 11678318759) (lf 8855337977568157040698) (lf 11678318759) (lf 11678318759)) (node (lf 8634004080183119200394) (lf 9224011624975863758860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 9076743951245441122378) (lf 68727060930605) (lf 68727060930605)) (lf 3293515))) (node (node (node (lf 900812294652559497) (lf 1144021519950659638) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65425170161715) (lf 882794047180668942) (lf 65425170161715) (lf 65425170161715)) (node (lf 120410953392339) (lf 9076680867865308987406) (lf 120410953392339) (lf 120410953392339)) (lf 136905775308983)) (node (node (lf 114908697043081) (lf 6346436651858344083484) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091067) (lf 17248632906) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 9224470997635414523926) (lf 5973385241) (lf 5973385241)) (lf 17114816735)) (node (node (lf 4093878285) (lf 9371783745845017919518) (lf 4093878285) (lf 4093878285)) (node (lf 117111747322053) (lf 945830694041829384) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 16509747250) (lf 17114587355) (lf 17114587355)) (lf 3408159)) (node (node (lf 19998818348) (lf 8855355999663247949896) (lf 19998818348) (lf 19998818348)) (node (lf 114912724082829) (lf 9224119711366920847372) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930401964) (lf 135255768875116) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539285))) (node (node (node (lf 9887797121270329483268) (lf 7379409277394614468624) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1107989974220062870) (lf 1062938032812687382) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307530437) (lf 135249460641806) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302812229816)) (node (node (lf 14295670941) (lf 7379535384781250838556) (lf 14295670941) (lf 14295670941)) (node (lf 8523341871) (lf 17249026170) (lf 8523341871) (lf 8523341871)) (node (lf 8255152219) (lf 7748524314949199642662) (lf 8255152219) (lf 8255152219)) (lf 3162371)) (node (node (lf 52231030431759) (lf 9372026945722454507560) (lf 52231030431759) (lf 52231030431759)) (node (lf 117661570228418) (lf 9002902895471056437256) (lf 117661570228418) (lf 117661570228418)) (node (lf 663585) (lf 9076707919149887209540) (lf 663585) (lf 663585)) (lf 3457327)) (node (node (lf 3288719399) (lf 9371927887421373104206) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 7453376395475658784780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577380161132188794928) (lf 3375473)))) (node (node (node (node (lf 1006706695) (lf 3244411) (lf 1006706695) (lf 1006706695)) (node (lf 7583703057) (lf 725162012505718792) (lf 7583703057) (lf 7583703057)) (node (lf 14966972615) (lf 9224470992137856385036) (lf 14966972615) (lf 14966972615)) (lf 1675405039931916340)) (node (node (lf 9961448981879765196806) (lf 8043483061248158040088) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 499771) (lf 141300532297778) (lf 499771) (lf 499771)) (node (lf 65426780905495) (lf 1125982378402398230) (lf 65426780905495) (lf 65426780905495)) (lf 9372081034555501134010)) (node (node (lf 100615985504407) (lf 9150566931048665137180) (lf 100615985504407) (lf 100615985504407)) (node (lf 96718788214909369626001440) (lf 7231763262812585050120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 9003074048749571244070) (lf 6241869901) (lf 6241869901)) (lf 3326221)) (node (node (lf 12081004712) (lf 9371783759039157452854) (lf 12081004712) (lf 12081004712)) (node (lf 1663051) (lf 9076897037348888281096) (lf 1663051) (lf 1663051)) (node (lf 16242262210) (lf 115462009143366) (lf 16242262210) (lf 16242262210)) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 1387141674337476658) (lf 1157540562351046668) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14027432137) (lf 882783596854001678) (lf 14027432137) (lf 14027432137)) (lf 69827109511223)) (node (node (lf 44531361898509) (lf 6641539521041959993372) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094124085) (lf 1098986072023400516) (lf 4094124085) (lf 4094124085)) (node (lf 135804116066455) (lf 111060741341206) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131228)) (node (node (lf 14563877015) (lf 7896026205547059920926) (lf 14563877015) (lf 14563877015)) (node (lf 9445588753034933305504) (lf 9224047651573859532808) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 1126008766681628722) (lf 16980353229) (lf 16980353229)) (lf 3490073)) (node (node (lf 1333096279248805896) (lf 8043708259921224646714) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 44535388921925) (lf 7453160222693544607756) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639371844329504812) (lf 135253487173706) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3359055))) (node (node (node (lf 111060205011083) (lf 1144031966183538774) (lf 111060205011083) (lf 111060205011083)) (node (lf 93694038668630720082395158) (lf 17248141326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605092909203) (lf 8707754993589701623822) (lf 133605092909203) (lf 133605092909203)) (lf 140204310192311)) (node (node (lf 1237139) (lf 6862963500321660567580) (lf 1237139) (lf 1237139)) (node (lf 12684992669) (lf 17248698450) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 909818389160411174) (lf 14564384981) (lf 14564384981)) (lf 17114783935)) (node (node (lf 14832345229) (lf 9371864810638310735902) (lf 14832345229) (lf 14832345229)) (node (lf 116561924366530) (lf 1125974681821003784) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967038111) (lf 1126029657402867762) (lf 14967038111) (lf 14967038111)) (lf 3457321)) (node (node (lf 3288702989) (lf 8855419050058031251528) (lf 3288702989) (lf 3288702989)) (node (lf 130306960629963) (lf 9395650572) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114734767) (lf 137455463252086) (lf 17114734767) (lf 17114734767)) (lf 3318163))) (node (node (node (lf 95118293049483) (lf 6715389541134645952528) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639543) (lf 1107974029086474262) (lf 8120639543) (lf 8120639543)) (node (lf 14832804051) (lf 9224470993237368012814) (lf 14832804051) (lf 14832804051)) (lf 69827377979483)) (node (node (lf 116560313417874) (lf 7896044218846057807900) (lf 116560313417874) (lf 116560313417874)) (node (lf 12819325087) (lf 1157562559563251828) (lf 12819325087) (lf 12819325087)) (node (lf 6107586635) (lf 9076689888258703278118) (lf 6107586635) (lf 6107586635)) (lf 3260675)) (node (node (lf 122608365592727) (lf 8855274919476792344620) (lf 122608365592727) (lf 122608365592727)) (node (lf 44535120437257) (lf 8707773004689676255240) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827025) (lf 9076743947946906239044) (lf 1827025) (lf 1827025)) (lf 3277107)) (node (node (lf 11142112670088899641358) (lf 9372026971011221946454) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232104534031) (lf 9002902897670079692812) (lf 52232104534031) (lf 52232104534031)) (lf 16175177905) (lf 3482023)))) (node (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 10805641224) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 7305586271203111387150) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 134706483601589)) (node (node (lf 87420906365067) (lf 8043492068447412797464) (lf 87420906365067) (lf 87420906365067)) (node (lf 8254906427) (lf 1056818) (lf 8254906427) (lf 8254906427)) (node (lf 119311441748119) (lf 8707745990788493377558) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 118209782145171) (lf 9372080982320913285148) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564833) (lf 78074452492296) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 9224480013630762303526) (lf 8389369941) (lf 8389369941)) (lf 3375377)) (node (node (lf 1474732) (lf 9371900852629469298742) (lf 1474732) (lf 1474732)) (node (lf 181425459019851) (lf 639588116256112652) (lf 181425459019851) (lf 181425459019851)) (node (lf 1941739) (lf 134153707094086) (lf 1941739) (lf 1941739)) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 878304192388087836) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443187381) (lf 1098966829160628236) (lf 16443187381) (lf 16443187381)) (node (lf 14027399313) (lf 1062927584633176078) (lf 14027399313) (lf 14027399313)) (lf 8523800663)) (node (node (lf 44533509398537) (lf 7600770212876601507868) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094074909) (lf 1157540566243360838) (lf 4094074909) (lf 4094074909)) (node (lf 9076770979996205891734) (lf 8707809041183276679190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872510601273245884)) (node (node (lf 3959676957) (lf 7527109338470707314718) (lf 3959676957) (lf 3959676957)) (node (lf 1728707) (lf 7748380183268449107976) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 1107996566926999602) (lf 8523604059) (lf 8523604059)) (lf 3293467)) (node (node (lf 97318121824393) (lf 8043744288718243676218) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 747674507313201164) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 129756465823826) (lf 130307900154029) (lf 130307900154029)) (lf 3195219))) (node (node (node (lf 42332338626565) (lf 6715299469142098378768) (lf 42332338626565) (lf 42332338626565)) (node (lf 105015642742935) (lf 1157562552718147598) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929188018558074372242) (lf 8707773007988211138574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1144050661371592886)) (node (node (lf 12147957907) (lf 6862972507520915324956) (lf 12147957907) (lf 12147957907)) (node (lf 4228341815) (lf 1157560358258262098) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 1098969576328544294) (lf 14564368585) (lf 14564368585)) (lf 1056895)) (node (node (lf 2080563215) (lf 8855419026968287068190) (lf 2080563215) (lf 2080563215)) (node (lf 5839118407) (lf 107761266884616) (lf 5839118407) (lf 5839118407)) (node (lf 778333) (lf 7453376426261984362564) (lf 778333) (lf 778333)) (lf 3244331)) (node (node (lf 11068532865974057410572) (lf 9298113888429124780108) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323533) (lf 7305793435686459179020) (lf 130306155323533) (lf 130306155323533)) (lf 15772278959) (lf 3473761))) (node (node (node (lf 112711552868493) (lf 7896026197850478526480) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639529) (lf 891803996489564198) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 7748380190965030502422) (lf 14564368581) (lf 14564368581)) (lf 1702429936701104186)) (node (node (lf 30238650343447) (lf 9297996768450533867548) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 630578717978099720) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 8707773021182350671910) (lf 138003542139083) (lf 138003542139083)) (lf 3326211)) (node (node (lf 999903581619609742) (lf 9298140892434703007788) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125765) (lf 115457848393736) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 137452107808836) (lf 1810641) (lf 1810641)) (lf 3424565)) (node (node (lf 12819226791) (lf 9372026973210245202010) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300615) (lf 9002920912068589207564) (lf 114912858300615) (lf 114912858300615)) (lf 16846332147) (lf 3309941))))) (node (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 3288719405) (lf 88520082333708) (lf 3288719405) (lf 3288719405)) (node (lf 14027448463) (lf 9002956940865608237068) (lf 14027448463) (lf 14027448463)) (lf 1126035163149394130)) (node (node (lf 918828892453707914) (lf 9371864802941729341456) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16711622839) (lf 17248337958) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 891795194289471510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204713140443)) (node (node (lf 47832447049751) (lf 9298077833243826683932) (lf 47832447049751) (lf 47832447049751)) (node (lf 516145) (lf 8707493781512778776584) (lf 516145) (lf 516145)) (node (lf 999920078253867210) (lf 8707809049979369701414) (lf 999920078253867210) (lf 999920078253867210)) (lf 3514795)) (node (node (lf 270361) (lf 9371765743541136310324) (lf 270361) (lf 270361)) (node (lf 119310502109321) (lf 129751499767816) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777825) (lf 9224480030123436720196) (lf 1777825) (lf 1777825)) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 16174686377) (lf 725162012774154252) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 747675606824828942) (lf 7583965257) (lf 7583965257)) (lf 1135043461982863572)) (node (node (lf 927828394321764490) (lf 7896044216647034552344) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12752224443) (lf 141303753916466) (lf 12752224443) (lf 12752224443)) (node (lf 122609976631447) (lf 7748524306153106620438) (lf 122609976631447) (lf 122609976631447)) (lf 68727329366077)) (node (node (lf 963870386419859607) (lf 6862972508620426952734) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105533) (lf 675614714251886600) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 1062957271447273522) (lf 14832853205) (lf 14832853205)) (lf 3522833)) (node (node (lf 10846928735012546469894) (lf 9372080996614564446262) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129207314800843) (lf 78074720927756) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 9224471024023693590598) (lf 16846250187) (lf 16846250187)) (lf 3195211))) (node (node (node (lf 109961364504713) (lf 963877534318641198) (lf 109961364504713) (lf 109961364504713)) (node (lf 31339772796951) (lf 725162012908371982) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823237144659) (lf 107761669537806) (lf 185823237144659) (lf 185823237144659)) (lf 136905775538359)) (node (node (lf 79724190736521) (lf 9150296715071022415900) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107381) (lf 1107994370789785670) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 135249997512726) (lf 8120901719) (lf 8120901719)) (lf 14093889002893308837950)) (node (node (lf 155037179789340) (lf 8855274911780210950174) (lf 155037179789340) (lf 155037179789340)) (node (lf 1459208065542299652) (lf 9224119709167897591816) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523603999) (lf 1126015363751493682) (lf 8523603999) (lf 8523603999)) (lf 3473693)) (node (node (lf 3959808045) (lf 9371927876426256826426) (lf 3959808045) (lf 3959808045)) (node (lf 100344827939109294114897932) (lf 8707610877302113878028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416012) (lf 9224435001823744327762) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3391829))) (node (node (node (lf 42333143932933) (lf 8043483056850111528976) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107989974287311014) (lf 909815645481811990) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135158341) (lf 9076743918260092289038) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710259286072)) (node (node (lf 12147990681) (lf 7896026204447548293148) (lf 12147990681) (lf 12147990681)) (node (lf 4228309023) (lf 16510099574) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 107763280150566) (lf 16711884953) (lf 16711884953)) (lf 2105597)) (node (node (lf 6375858207) (lf 9371765736944066543656) (lf 6375858207) (lf 6375858207)) (node (lf 963883583378350274) (lf 7748524298456525225992) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 729169) (lf 9224263857341322543172) (lf 729169) (lf 729169)) (lf 3457325)) (node (node (lf 15906218125) (lf 9372062994310682837068) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 9002893890470824935436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654084542638) (lf 3244397)))) (node (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 7583703085) (lf 137449759055994) (lf 7583703085) (lf 7583703085)) (node (lf 14966972619) (lf 137448349712396) (lf 14966972619) (lf 14966972619)) (lf 68727329169461)) (node (node (lf 43432789811215) (lf 6715317487938654404632) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 1125991177113255974) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 1062931982679687190) (lf 65426781003847) (lf 65426781003847)) (lf 138005018534075)) (node (node (lf 87421443301523) (lf 9298113862040845713436) (lf 87421443301523) (lf 87421443301523)) (node (lf 466993) (lf 5534662808028219293704) (lf 466993) (lf 466993)) (node (lf 1126021967331868874) (lf 134151559610406) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178765)) (node (node (lf 1319065) (lf 9372080995515052818484) (lf 1319065) (lf 1319065)) (node (lf 972888033719779464) (lf 9003074032256896827400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990891) (lf 9002920943954426413126) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 40133315338245) (lf 3408255) (lf 40133315338245) (lf 40133315338245)) (node (lf 168229171789875) (lf 882794047046451212) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 8707610878401625505806) (lf 14027448521) (lf 14027448521)) (lf 1135043461982617780)) (node (node (lf 1187857) (lf 9372026936926361485336) (lf 1187857) (lf 1187857)) (node (lf 16778756283) (lf 17248583748) (lf 16778756283) (lf 16778756283)) (node (lf 135804653068487) (lf 9076689879462610255894) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792889672121417788)) (node (node (lf 84628054252200188107210760) (lf 6863008537417445982238) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 8707538817509052563464) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 13288128562) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 12215189671) (lf 9298059835337991585850) (lf 12215189671) (lf 12215189671)) (node (lf 8634058123378647646346) (lf 6124994649384040972300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722466349) (lf 9224317903835385970762) (lf 62129722466349) (lf 62129722466349)) (lf 3342667))) (node (node (node (lf 9597722763) (lf 981891933633462330) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 891801246435426318) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605092925651) (lf 9224254820455253835790) (lf 133605092925651) (lf 133605092925651)) (lf 140204310421719)) (node (node (lf 7674638256168252850316) (lf 6862945485923151052828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 1157559258209747018) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 9224480004834669281302) (lf 8120901705) (lf 8120901705)) (lf 17114816703)) (node (node (lf 6241361933) (lf 7896107270340352737310) (lf 6241361933) (lf 6241361933)) (node (lf 954875284611965122) (lf 9127215112) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 16778215474) (lf 14967070879) (lf 14967070879)) (lf 3490079)) (node (node (lf 19998916652) (lf 9298077857433082495048) (lf 19998916652) (lf 19998916652)) (node (lf 121509793849541) (lf 882782497342373900) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399170220) (lf 137454792163436) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3359063))) (node (node (node (lf 9887797121271134789636) (lf 7526983229984559317008) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3825655861) (lf 1157554856673509398) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 137448483930126) (lf 134704738771155) (lf 134704738771155)) (lf 1153058410315055288)) (node (node (lf 98966516727954) (lf 7527109337371195686940) (lf 98966516727954) (lf 98966516727954)) (node (lf 8523341855) (lf 1157559260491448428) (lf 8523341855) (lf 8523341855)) (node (lf 6376087627) (lf 108862791794726) (lf 6376087627) (lf 6376087627)) (lf 3187075)) (node (node (lf 86441664369572614550765582) (lf 9371765739143089799212) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 9224263824355973709832) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9224281871739832057924) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162419)) (node (node (lf 3288719375) (lf 9372026966613175435342) (lf 3288719375) (lf 3288719375)) (node (lf 1695823) (lf 7748524300655548481548) (lf 1695823) (lf 1695823)) (lf 1657395039200477232) (lf 3408241)))) (node (node (node (node (lf 1543577607) (lf 3277179) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 882794046778015752) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 9224479999337111142412) (lf 122609439662223) (lf 122609439662223)) (lf 1675407238955171892)) (node (node (lf 9961593097067841052678) (lf 6862900447727854010392) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8254890043) (lf 115459526115378) (lf 8254890043) (lf 8254890043)) (node (lf 103367511432038939215151126) (lf 7305793441184017317910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372081034554964132026)) (node (node (lf 118208171548823) (lf 9298140883638609985564) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 7305550239107557474312) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 9076861025044543668262) (lf 8389369947) (lf 8389369947)) (lf 3162383)) (node (node (lf 12081004712) (lf 7896107283534492270646) (lf 12081004712) (lf 12081004712)) (node (lf 50033081294923) (lf 9224470989938833129480) (lf 50033081294923) (lf 50033081294923)) (node (lf 974919) (lf 9002956972751445442630) (lf 974919) (lf 974919)) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 963877532305375248) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136882) (lf 10805673996) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 891790796242960398) (lf 16174948557) (lf 16174948557)) (lf 8121147479)) (node (node (lf 26939175854089) (lf 6715326497336932417564) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124077) (lf 1157559257807093828) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 9076707893861119770646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131196)) (node (node (lf 119307280507017) (lf 8043600158137004769310) (lf 119307280507017) (lf 119307280507017)) (node (lf 1614019) (lf 747672308289945608) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 945866977925742642) (lf 14832738461) (lf 14832738461)) (lf 3522841)) (node (node (lf 11879653543) (lf 9298086856935755857978) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162635) (lf 7748308127873434304524) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639378441399271468) (lf 137452510462026) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3457359))) (node (node (node (lf 1155085) (lf 1144046259834699888) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 1098966829294845966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361344659) (lf 9002902898769591320590) (lf 133605361344659) (lf 133605361344659)) (lf 1144050661371822294)) (node (node (lf 1728659) (lf 7527046286976412385308) (lf 1728659) (lf 1728659)) (node (lf 16980091053) (lf 1157554860700041298) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 945847186716246054) (lf 14564384969) (lf 14564384969)) (lf 140204310257855)) (node (node (lf 14832607389) (lf 8043708244528061857822) (lf 14832607389) (lf 14832607389)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1108019656671526962) (lf 17114587343) (lf 17114587343)) (lf 3522857)) (node (node (lf 7315267629) (lf 9298239987019668127816) (lf 7315267629) (lf 7315267629)) (node (lf 121509793849485) (lf 1062926485121548300) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174932143) (lf 9076897092324469669996) (lf 16174932143) (lf 16174932143)) (lf 3375457))) (node (node (node (lf 112710479093899) (lf 6862963493724590800912) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825639449) (lf 1157560354231730198) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 9224480000436622770190) (lf 134704470319301) (lf 134704470319301)) (lf 69827377979451)) (node (node (lf 116560313417880) (lf 8043618171436002656284) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819292335) (lf 5239505895649074839560) (lf 12819292335) (lf 12819292335)) (node (lf 8255135827) (lf 9224263840848648126502) (lf 8255135827) (lf 8255135827)) (lf 3285391)) (node (node (lf 855771900802154638) (lf 9297996777246626889772) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12101460473106039095364) (lf 9002920909869565952008) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2105567) (lf 9224317900536851087428) (lf 2105567) (lf 2105567)) (lf 3309875)) (node (node (lf 97318524477583) (lf 9298276023513268551766) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588720623686) (lf 7748542315054057996300) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 16174948529) (lf 3506545)))) (node (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 11879686313) (lf 17248092168) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 7453160223793056235534) (lf 5436465229) (lf 5436465229)) (lf 139104933028053)) (node (node (lf 113811198713999) (lf 7379517368183718068248) (lf 113811198713999) (lf 113811198713999)) (node (lf 483379) (lf 2105394) (lf 483379) (lf 483379)) (node (lf 135804250415303) (lf 9002893895968383074326) (lf 135804250415303) (lf 135804250415303)) (lf 68727732084845)) (node (node (lf 118209782210711) (lf 8043537107742221467678) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105535) (lf 9002650693891923230728) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 891820483057057842) (lf 6241820701) (lf 6241820701)) (lf 3408145)) (node (node (lf 1368103) (lf 9371909859828724056118) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 7231763265011608305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 135253218738246) (lf 16846266603) (lf 16846266603)) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 981891931620196380) (lf 110511187435657) (lf 110511187435657)) (node (lf 1548469) (lf 1157559254048997388) (lf 1548469) (lf 1548469)) (node (lf 16174948497) (lf 1125977980355887118) (lf 16174948497) (lf 16174948497)) (lf 8523800631)) (node (node (lf 82208726765350394861289480) (lf 7822131141761518780444) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8389107765) (lf 13288874054) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 9076743922658138800150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087)) (node (node (lf 6107160605) (lf 7600896314765679738910) (lf 6107160605) (lf 6107160605)) (node (lf 1613893) (lf 91268592222216) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 1126010965704917042) (lf 6376087583) (lf 6376087583)) (lf 3326235)) (node (node (lf 101716168335497) (lf 9298122885732774887482) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 7305658327697637818380) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091597) (lf 134154512400466) (lf 139104396091597) (lf 139104396091597)) (lf 3227987))) (node (node (node (lf 24740957921293) (lf 7895891089861657165840) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322663) (lf 747686058896179222) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206032956583854226) (lf 9224281842053018107918) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1144050111280234678)) (node (node (lf 14295441555) (lf 8043564128240474112028) (lf 14295441555) (lf 14295441555)) (node (lf 4228341807) (lf 1126015366369067090) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 1107976775717503014) (lf 16711885013) (lf 16711885013)) (lf 1056893)) (node (node (lf 4228112407) (lf 9150566932148176764958) (lf 4228112407) (lf 4228112407)) (node (lf 5302181895) (lf 9002893888271801679880) (lf 5302181895) (lf 5302181895)) (node (lf 778329) (lf 7748524331441874059332) (lf 778329) (lf 778329)) (lf 3260715)) (node (node (lf 11879686285) (lf 9371900864724097204300) (lf 11879686285) (lf 11879686285)) (node (lf 130306960629957) (lf 7453367388276404027404) (lf 130306960629957) (lf 130306960629957)) (lf 17114456239) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 9371765723749927010320) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639513) (lf 945847192018108454) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 91269531746326) (lf 16443449557) (lf 16443449557)) (lf 1702428837122097210)) (node (node (lf 47830836387863) (lf 9371783744745506291740) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 7305541231908302716936) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 9002920926362240368678) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 9372026947921477763116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 8707809033486695284744) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105565) (lf 9076861041537218084932) (lf 2105565) (lf 2105565)) (lf 3359031)) (node (node (lf 11745419407) (lf 9372081016405773746266) (lf 11745419407) (lf 11745419407)) (node (lf 14027448523) (lf 9076707888363561631756) (lf 14027448523) (lf 14027448523)) (lf 16443662547) (lf 3342709))))) (node (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3288719377) (lf 88520216551438) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 9224317869750525509644) (lf 122609439695047) (lf 122609439695047)) (lf 2007157)) (node (node (lf 918828892453732493) (lf 9150566924451595370512) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622761) (lf 1157554857747251238) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 909809593067388950) (lf 1761367) (lf 1761367)) (lf 140204578857179)) (node (node (lf 47832446984199) (lf 9371864809538799108124) (lf 47832446984199) (lf 47832446984199)) (node (lf 1056831) (lf 9002641686692668473352) (lf 1056831) (lf 1056831)) (node (lf 1126021967399051474) (lf 9076743931454231822374) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3547567)) (node (node (lf 270353) (lf 8043618184630142189620) (lf 270353) (lf 270353)) (node (lf 972891882211819716) (lf 134149546344456) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105553) (lf 7748542346939895201862) (lf 2105553) (lf 2105553)) (lf 3440961))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 1157507577001721868) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 7231871352502177021966) (lf 5436416017) (lf 5436416017)) (lf 1135043461982863540)) (node (node (lf 927837190414786698) (lf 8043618169236979400728) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 137449758998578) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164807) (lf 108861718052886) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419804)) (node (node (lf 963870386419851410) (lf 8043564129339985739806) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515697) (lf 7305586267904576503816) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1126007667169984562) (lf 14832853197) (lf 14832853197)) (lf 3211543)) (node (node (lf 100617059377319) (lf 7527172404258653405242) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478226456770) (lf 8707502790911056789516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 9224480031222948347974) (lf 1941613) (lf 1941613)) (lf 3244363))) (node (node (node (lf 109962438246537) (lf 981891932828155950) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424767508531) (lf 1157516373229092878) (lf 65424767508531) (lf 65424767508531)) (node (lf 185823505580115) (lf 8707745986390446866446) (lf 185823505580115) (lf 185823505580115)) (lf 140204444672215)) (node (node (lf 114908697059465) (lf 9297870667660967264284) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107373) (lf 1157540566511796298) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 137449020801046) (lf 5973401625) (lf 5973401625)) (lf 17114816759)) (node (node (lf 155037179789342) (lf 9150422816960100646942) (lf 155037179789342) (lf 155037179789342)) (node (lf 1459212463588810756) (lf 882780298319118344) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070935) (lf 15838576690) (lf 14967070935) (lf 14967070935)) (lf 3490077)) (node (node (lf 163831125229612) (lf 9372026955618059157562) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724082885) (lf 9002758782482003574796) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135039063399415980) (lf 9224471030620763357266) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3424597))) (node (node (node (lf 42334217674757) (lf 6346391609265000529936) (lf 42334217674757) (lf 42334217674757)) (node (lf 1107989974287310998) (lf 945844442500841494) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12544308438262711230546) (lf 129751902421006) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 13872528070710125068344)) (node (node (lf 14295474329) (lf 8043600157037493141532) (lf 14295474329) (lf 14295474329)) (node (lf 8523341879) (lf 17248993398) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 9076680881059448520742) (lf 1794139) (lf 1794139)) (lf 2105593)) (node (node (lf 34636696838159) (lf 8043618178033072422952) (lf 34636696838159) (lf 34636696838159)) (node (lf 113263121064130) (lf 108860778528776) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056857) (lf 7748542345840383574084) (lf 1056857) (lf 1056857)) (lf 3506477)) (node (node (lf 1062952877965025420) (lf 9372081008709192351820) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8117504253868195217548) (lf 9076680866765797359628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139653681889454) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 3288670225) (lf 725156514947497992) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 9076861010750892507148) (lf 122609439694991) (lf 122609439694991)) (lf 1675407239156768852)) (node (node (lf 43433863553039) (lf 6862891440528599253016) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 107762944606258) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 1098960780235522070) (lf 47834326425623) (lf 47834326425623)) (lf 138004481663163)) (node (node (lf 100615582834835) (lf 8043744272225569259548) (lf 100615582834835) (lf 100615582834835)) (node (lf 1056825) (lf 6124958618387998687240) (lf 1056825) (lf 1056825)) (node (lf 1810525) (lf 135251071254566) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 1319057) (lf 8043618185729653817398) (lf 1319057) (lf 1319057)) (node (lf 972891882211819656) (lf 9076861008551869251592) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925315) (lf 9076707920249398837318) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 3473791) (lf 40133852209157) (lf 40133852209157)) (node (lf 168229171806259) (lf 891801246301208588) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 9002758783581515202574) (lf 16174948559) (lf 16174948559)) (lf 2023543)) (node (node (lf 9346855575561) (lf 6346391615862070296604) (lf 9346855575561) (lf 9346855575561)) (node (lf 16778772667) (lf 1062957275004371012) (lf 16778772667) (lf 16778772667)) (node (lf 122609976533143) (lf 9224263832052555104278) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792886373586534460)) (node (node (lf 10330573028833030774792) (lf 7379517371482252951582) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105521) (lf 9002686722688942260232) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 1062958370958917682) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 12215238823) (lf 9371846811632964010042) (lf 12215238823) (lf 12215238823)) (node (lf 8634058124478159274122) (lf 675616913275142156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792233005) (lf 129755928952906) (lf 68726792233005) (lf 68726792233005)) (lf 3457357))) (node (node (node (lf 13624254603) (lf 1144026468625399884) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 945844441963970574) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361361107) (lf 7748524301755060109326) (lf 133605361361107) (lf 133605361361107)) (lf 140204310421687)) (node (node (lf 7674638256168252850312) (lf 8043537106642709839900) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058205) (lf 14093533217) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 882796790993535014) (lf 5973286937) (lf 5973286937)) (lf 140204578693311)) (node (node (lf 10478164998020239958028) (lf 8043681222930297585694) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112163609419970) (lf 1098953083654127624) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967038159) (lf 1099008059235991602) (lf 14967038159) (lf 14967038159)) (lf 3309863)) (node (node (lf 19998916654) (lf 9371864833728054919240) (lf 19998916654) (lf 19998916654)) (node (lf 130305886871749) (lf 891789696731332620) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175161519) (lf 135256305746036) (lf 16175161519) (lf 16175161519)) (lf 3424599))) (node (node (node (lf 95117487743115) (lf 7895918111459421437968) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655849) (lf 1098966829831716886) (lf 3825655849) (lf 3825655849)) (node (lf 14564368595) (lf 9003074035555431710734) (lf 14564368595) (lf 14564368595)) (lf 1153058410180837560)) (node (node (lf 116558702772370) (lf 7600896313666168111132) (lf 116558702772370) (lf 116558702772370)) (node (lf 12819325111) (lf 1157560360003092588) (lf 12819325111) (lf 12819325111)) (node (lf 8255168603) (lf 8707755006783841157158) (lf 8255168603) (lf 8255168603)) (lf 3195139)) (node (node (lf 105014031999119) (lf 7527109346167288709164) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166964805) (lf 7748542312855034740744) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 115461874925636) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 3154436111) (lf 9298276019115222040654) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139599) (lf 108861046964236) (lf 44535523139599) (lf 44535523139599)) (lf 13577380161132188794928) (lf 3441009)))) (node (node (node (node (lf 2617319431) (lf 3309947) (lf 2617319431) (lf 2617319431)) (node (lf 11879702697) (lf 891801246032773128) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 6124994650483552600078) (lf 13893165199) (lf 13893165199)) (lf 139104664576213)) (node (node (lf 9961593105863934074886) (lf 7379409281792660979736) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4228341811) (lf 409633) (lf 4228341811) (lf 4228341811)) (node (lf 119311441748167) (lf 7748515298953851863062) (lf 119311441748167) (lf 119311441748167)) (lf 9298289549712696230074)) (node (node (lf 118209782161559) (lf 9371927859933582409756) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564857) (lf 7453124191697502322696) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 9076897053841562697766) (lf 6241869853) (lf 6241869853)) (lf 3211535)) (node (node (lf 1409192) (lf 9371846809433940754486) (lf 1409192) (lf 1409192)) (node (lf 181424653697099) (lf 9224479997138087886856) (lf 181424653697099) (lf 181424653697099)) (node (lf 974887) (lf 9224317901636362715206) (lf 974887) (lf 974887)) (lf 3293509))) (node (node (node (lf 79791760605864921497911300) (lf 981891930814890000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387172460931514421) (lf 17248124940) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432081) (lf 945833992576712718) (lf 14027432081) (lf 14027432081)) (lf 8121147447)) (node (node (lf 44531361898505) (lf 6862900449926877265948) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124061) (lf 1126007669787672644) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 9224281846451064619030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345000124)) (node (node (lf 14564139161) (lf 9371765731446508404766) (lf 14564139161) (lf 14564139161)) (node (lf 1630403) (lf 7231871349203642138632) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 13556596786) (lf 6376087639) (lf 6376087639)) (lf 3244315)) (node (node (lf 12416524455) (lf 9371873833230728282170) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688581) (lf 82472767504396) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057873101) (lf 9224434997425697816650) (lf 132507057873101) (lf 132507057873101)) (lf 3539279))) (node (node (node (lf 15944059559941) (lf 1144052856904466556) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107859607) (lf 1157559254183215118) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206034056162730178) (lf 7748542316153569624078) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1144050661371822262)) (node (node (lf 14161207443) (lf 8043555121041219354652) (lf 14161207443) (lf 14161207443)) (node (lf 16980091037) (lf 1157559258746617938) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 11140481062) (lf 16711885015) (lf 16711885015)) (lf 9445881521099733975230)) (node (node (lf 990895282853224588) (lf 8043735266125826129950) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5839069255) (lf 7453367386077380771848) (lf 5839069255) (lf 5839069255)) (node (lf 14966972575) (lf 1126034055449444402) (lf 14966972575) (lf 14966972575)) (lf 3162411)) (node (node (lf 7315365933) (lf 9372026963314640552008) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871693) (lf 1098955282677383180) (lf 130305886871693) (lf 130305886871693)) (lf 17114685647) (lf 3408225))) (node (node (node (lf 112711552835723) (lf 9150359758868735950864) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639541) (lf 1125988427595989014) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 747680004871340054) (lf 14295916741) (lf 14295916741)) (lf 68727731871803)) (node (node (lf 1237015) (lf 8855274910680699322396) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 5534653800828964536328) (lf 12819292319) (lf 12819292319)) (node (lf 8255135819) (lf 7748542329347709157414) (lf 8255135819) (lf 8255135819)) (lf 3293443)) (node (node (lf 999887088878010510) (lf 9371783753541599313964) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12101460473106039078920) (lf 9076707886164538376200) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1826977) (lf 129755526299716) (lf 1826977) (lf 1826977)) (lf 3326259)) (node (node (lf 11879702695) (lf 9372081014206750490710) (lf 11879702695) (lf 11879702695)) (node (lf 100948774286038799349235726) (lf 111060070252556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1153054011597390000) (lf 3539313)))) (node (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 11879686289) (lf 1157559253780561928) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 7748308128972945932302) (lf 5436465225) (lf 5436465225)) (lf 139104933028021)) (node (node (lf 113810124955787) (lf 9371765728147973521432) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254873651) (lf 141303082745906) (lf 8254873651) (lf 8254873651)) (node (lf 119311441649815) (lf 9076680872263355498518) (lf 119311441649815) (lf 119311441649815)) (lf 68727732084797)) (node (node (lf 819742003801809042) (lf 6862963501421172195358) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548473) (lf 9076437670186895654920) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 909834881834975282) (lf 8389369933) (lf 8389369933)) (lf 3440913)) (node (node (lf 3691372583) (lf 9371927874227233570870) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455051) (lf 7305550241306580729868) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 137452242026566) (lf 15906726091) (lf 15906726091)) (lf 3457353))) (node (node (node (lf 110512261177481) (lf 878304192522305566) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443220149) (lf 1107962482066202636) (lf 16443220149) (lf 16443220149)) (node (lf 1728595) (lf 7305793436785970806798) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 82209907429036952849072140) (lf 7895918118056491204636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 13288611910) (lf 4094009373) (lf 4094009373)) (node (lf 9076798001593970114710) (lf 9224317875248083648534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093889002893577470014)) (node (node (lf 6107389981) (lf 7822257243650597011486) (lf 6107389981) (lf 6107389981)) (node (lf 46734412161093) (lf 8707610875103090622472) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 14093533234) (lf 8523604055) (lf 8523604055)) (lf 3375389)) (node (node (lf 11879653513) (lf 8855419042361449857082) (lf 11879653513) (lf 11879653513)) (node (lf 59928551710733) (lf 7453232280287582666764) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 135254024044626) (lf 139104396091565) (lf 139104396091565)) (lf 3277139))) (node (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322647) (lf 88520752775190) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206034056095482002) (lf 115458251046926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528440393817)) (node (node (lf 12147990675) (lf 6862999529118679597084) (lf 12147990675) (lf 12147990675)) (node (lf 4228341791) (lf 17248911468) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 1125991174495420454) (lf 14564368537) (lf 14564368537)) (lf 1056889)) (node (node (lf 6375596055) (lf 9298140884738121613342) (lf 6375596055) (lf 6375596055)) (node (lf 5839052807) (lf 9076680864566774104072) (lf 5839052807) (lf 5839052807)) (node (lf 778321) (lf 108864805060676) (lf 778321) (lf 778321)) (lf 3309867)) (node (node (lf 15906250925) (lf 9150666036628746534988) (lf 15906250925) (lf 15906250925)) (node (lf 121509793800333) (lf 7748515293456293724172) (lf 121509793800333) (lf 121509793800333)) (lf 139654084772046) (lf 3514795))) (node (node (node (lf 774704907479523466) (lf 7527109330774125920272) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639157) (lf 11140382753) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 8707610882799672016918) (lf 134705007206597) (lf 134705007206597)) (lf 1702429936633724986)) (node (node (lf 47832447000599) (lf 8043681221830785957916) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 7453115184498247565320) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 9076707902657212792870) (lf 138003676356811) (lf 138003676356811)) (lf 3416479)) (node (node (lf 1318945) (lf 9372080991117006307372) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 9002956938666584981512) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 9224434994127162933316) (lf 1810593) (lf 1810593)) (lf 3522871)) (node (node (lf 12819226767) (lf 9372063014101892137072) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300559) (lf 9224281840953506480140) (lf 114912858300559) (lf 114912858300559)) (lf 16846348531) (lf 3211639))))))
set_option maxRecDepth 524288 in
private def p28289 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a456f45658852030a226c67105550dd62cd85a70dc61b9c4d186e913421b944d286d90b0615f42ba85c70b8a11341ba85610aca131426484cd09a226744cd8997113e0d2c242860701ce03a44748627058617e435784b9103a04c437f87510fda21f410985ee86eb113437486e50b3617142d386e30dce268c4d286d90b0615f42ba8aa10c0e1824305899b130a121407480eb067a0f3c1a5889f11d2265c29182c306ea1bfc40e86ad0a0a267c27a84f7158d0dd637186e91342109437389a304fa061436c85830aea1cb43ce880302560dd433280f7092618bc25c899c9543169c37186e713461ba44d086e5134a1b642c38331065e2a8447481830a460b0c4c986af061a09ec13e881d104a259444f86ff0e0a1fb43a385ef029e10942148055132e21f402080d095431ba4372859b0b8a171c2d386e30dce268c4d086d91542199c401880510161bfc3808705103a1fbc3998ec1113e061409780270ea221f4761c213085217ba760c6e50dc6269436c80e701ca266c4c2851b1d7f0af43574aa184fa09dc44f80e51309264e16185230cce1abc401856b903e2072226c6e30dce268c4c9896504f610fc37486e50b3617142e389a50db22a844cd8ec1089a199c30589850ad628743a8887d006203a444f47518b0e0cc41978ebe8ad71b8c37489a104221b9c4d1827b0b4e1b6401381b30ea21d4c38087030fde1cc42f7856b084a10a4097899710fa00f444f444d8db21b9437189a50dce268c21f899312ca09ec550899b0b36212c262899d089a164a760c6e30dd2268410886e7134609ec372859b0b8a171c2d386d90b0e0cc4197880510121c0438187ef0ea617bc0d98429004e21f475fc07b01a12a8630484c90a36199c2338e6910051e5e3e9879693271ba4372859b0b8e1b8c37389a3134a212c192831d1d7a164c3018191130a182c55089929d7b17f42c947358e0e1cd2579c6e70dca09043134993854e264a550caf3053e2a8234ac5a10d29287e52b86e30b0e0cc41978a1f019e02bc43e4ebb864a0c7454982a89d730a7c6fa4eb78dd21b942cd85c49d6b1124759c0030f7e1fa43794e178dd21b8c70b463395e21b9c3718325063a0aac151898f138a18cc4e04709901e1c22758c15b12853abe25487c09d5b13c42234eab853e08b2754c6e30aaa162a753c52b02ad3a9675282b9056a2362752c8d3058223ea74ac4331d2939c6738814e9d470c742ba817a9d43069c1004e6b8ada39ac2344e93831614ac7494e9f8dfe1de411b4e9d842e069c0e14e9b9d02141274cc5fb0b253a5e10a81e69d2b0d2c1c44e938a92162a748c335085a15247468e7b0b160e7426d83529cb31ba472c4e8f869614b41f345f78dd217da746c5250a4e0d4a745c5ff1c393a261ce841a9d0f15c41c74e858f0a0c4a741c1e1033539ee2168e7b0b153a0622c845b1cff180c2844e7d866a0d42414c829062505de0c481769cf70dec20d4e79853e08ba73bc7070fc139d60d382629ce71c044024e718ada1d0440f87d684530b6c1144e6f81c2002a736c18b0a6a01f40ab4e6b8fae39a640f87c48fbb1c143ee856c9ccb13dc707476785821d9a3d8c57108351d9e28f85af03b60f143b387df0f6120a63c18727905620a2119c8110e4d08a6159826d04520c4c73282329ccf207c3bc4e658ef2207c3c24e6389c219b2730c2ef05e206ba72fc4471cbb051c3de873790021cda72dc5930bf6121272cc4390bed395e2ce85c89cab0634718858306651dee0a782370e86201c3bd4e538bfe164a0bac18902e9394626d84331c9f0d2c1c84e4d8b3a164a725c2f705f606ba724c1fb0d9a179a723c5330d75391636685e09c87051c71c81cc9c830bbc1524e3f866e002a71ec2391c7706dc0cc4e3581da38d40794e398e7238de3f4875c9c6b137c7184e33872e378e6f181cc8273063427181389c63063409c4e2f866a002a716c4471c570e64714c7a70f79389e0a3867d0e7638963e988169c470b0c70a4e2190021c6270fc0d5001538762d085929c371b1c32e4365866e0d9270cc6c71c2f16842ef46c58db61b1270ac6dd0a460c4c0a787851c27207c3a04e118dc217b418987f10fe61e22707c1470e721bd43d4839a90271ef43fdc80110250dae003836a8f9b20ac3e647eb8fd61ece41587b28f830cdc1b546f9888e1f0430a86f90ff538363ab87e3901e1f8a376c7570dda1f8c2da4e0b8482066a394c7e90e51379e6f3839a9c1337c40e746f18de2000a703c1ef039d1d866f287368dfb1bf43b04df18ebe1bde00186f90ded2aee1cd8de3039d2a4e2d0819d0dd21b9c37286e30afa15d470385ff0d221a4c6f885df0caa195c27382910a0a121c1218409152637d42cc8aba952716645494e078b2e2b9a38bc8110e2d1e9e40087a69bef1ba43728df69c0b0ce41e883529c071e443dc4e018c1618246ffc22d1be6111a6fec7d30f8137ee3f487be9bf3034c0054df7879e17126fac449045e37ce3e087d30ee937c637386e306560c7432a86570956098a53ac24d14e937be06a8dee8e1b203c3864def88ee03ca6f6c6e70dca11e43124deb8fd21dca6f4c3991bcf000c3d38de590021bc26eecddd0689378e3af8de18fa61eaa6efc3b9073137763d18791901e1e426edc6e70dc6129c32a4dd9809a03140534dd7809a002a3adc8010eb5) (q (ReplayFast.packedGroup 6 0x280c4c689fd123609cc15d85170ef51d462c3858307220cdc37386e50afa15d419883250482066c316862706d211e42fc84b90e4b034c00580ed00e6055a37ac6e70dca039c072862c8d4b1a942d489ff0c7227ca352c6e70dca1b8c501863913ed10962d6897e84231ba4371821086eb0dc456040358dd21b8c456896b13ae00d450e4297954a29d454542118b5216bc4be420d8dce1b9407080df0c5905a6241835282cf1c1c39240799d6e1b8c37289e70dd2278403c899f12f101e603c824102cd01e60b3875503a208c437386e313ca1ba44f0807912d2084413d80551d6e213c37289e715c218244ee8adf14121a743528aeb02d216842c985ff0c062a745738ad301d61d4448386f51c2a1d7414b81c882d316840f486e30dd217820b3c19900f31d5402a86e30dce279437289e70dd2278436c8079139e1334212816712f206444c4860b143d059e10685ab06e901e63aa80550dc61b944f386e913c201e4013803f110a061c109842901861c7437f876302ce26240c889790b5605a20b3c6e300f20104455803f110a1b9c4f286e513ce182c0b340798eaa1b8c37389e50dca279c03c860b0c1226244ee819101d61e862c38331065e021c042804d019d01e63aa80550dce1b8c4f286e513ce161c198832f0f422214067804d00f2241c0428523058606444c482770ef7060c3bd40798eaa3adc37186e513ce1ba44f0807912f216ac7058aec8f433adc37186e513ce1ba44f087a1032225e42d5824115d91e8637486e313c210a410981870eaa015437389e50dca279c36c8989057a09dc11b87790dfe1c743c280bf0626022437183311d4605844a941678dce1b8c4f284d104ee1b944f382bd0dd227842148213030e1d5402a86d90aea0cc418e82370ef21bfc38e872d0f0a02fc0958313011203dc0b3817d12a51e7e2c38331065e00fc068479d950e0994127807c8eab0c9475b832f0dc61ba44f086e513ce2b7c2d581e712f11d463b987bf045618e422245ef8dd21b9c37286270b1a17122b2c741103e1cb21bbc7030fe101f637486e70dca1b8c36c89a51342268c4ce8997084a1334425889f030a09f403e896d041a16ac2f787ef0e021cbc097837700aa1b8c425889f133a265c2c38331065e009c01980d110f90dde37186e9134226744cb84250dca269403e896d0b561b6410683758bde1fb437f876302d30b040ed407d8dc61ba44d083750dca26943ce86e30dce268c425889f04fa06144ce8997099a1ba44d084250ea20ddc03e807b11d221f410985650e3e1c8438087030e5e1e243ed816902590dde3a886e30dce268c37289a50f3e182c4c2884b113e09f437489a1133a265c266842506ea161c2be83eb067a06441bb89650f4208440d987070ea91e7e37186e71346212c44f827d13361ba44d0899d132e133421283750dca269436c85870afa2bb433385a910122664381879f0ea20ddc49b833d07d51d46371884b113e26744cb802700661d4443e484b90961b8c37389a3133a265c26686e5134a1b644c980e9130a287e15e82770cce3a7c401499390961b8c37389a30dca269430580e9130924de02a86e30dd2268437389a3133a265c26684250db209f433388050e0224dc0c2871f11d201e443e8213018524de02a86e30dd2268437389a3133a265c26686e5134a1b644c989370b5221f403d89989337181c37186e913421b9c4d1899d132e13341ba86e5134a161c2be8adf0b5616a44b6899913360fac02a807b00fa21f44748ac7126d266e241884b8dc6267442583511335267e2d58ade93371b8c4cd857d0b0e0dd437186e5134a1ba44d0899d132e267c4cc83eb00aa1b9c4d18adf0b5625b403d807d10fa23a45638a1e933f16a419f8ab0933b0dd437186e913421b944d2879d133a009c2c385831c9e1b8c37489a10dce268c4cf896504f6267401383750dca269442586d90b0e160c2be832b13361824264851b0cce200c37f87c5154216ac4b6875110fa00c444f8e3101a611a419e83e51d820faa4cfc99d004e0dd437386e50b0e160c4cf8ec515da0e441a58ec9848218b2763c00f06893b161ba86e30dce268c37289a51096161c2be86090c16266c4c2834b07ca0fac0718ec1809e002a4cfc99d004e161c2c1899f072139c6071800a926f1b9437189a50a461ba44d084290426061c37389a30db20cc449b4a1f8dca1b8c4d285230dd226842148213030e1b9c4d186d90662182426489378cce2014380871f0fb202fc2b6816301123a8c49b499f8dca1b8c4d2834b1336146c37389a30992182437489a1133a009c2d5896d0ea221f4214818706ea1b64198832f06560c940e18191035e261431682bd03fa079c52b8a1f00fa23a47518e7102c624da0b4c0f70dca1b8c4d286d90aea0cc418e8523058615b4189816902f224da4cec3750dc61ba44d086e5134a161c2be8aa10b5616a44b689991d82267c4ce83eb00aa01ec03e887d11d2061c10985230586159438e86ff0e82053a760c6e30dd2268437289a50b5625b437389a3158f09ec13b8965032226124cfca1d0dc61b9c4d1899b09921b944d286090db2199c40487030ea61ba44d08aa10b5625b44cf8ae1036618b40c889648acb015403d887d030e1592550c37515bd267e108821312ca00fc43e499d86ea1b8c37489a10dca26941a5879d9332) (ReplayFast.packedGroup 6 0x27c43048ae080df095437486e3035625ac37389ff01b222b413e84d100aa2154071800b0bb601bc03b89ed111201e420e8031041e0442073c6e50dc61ba45008a7101ce1a8c536416b8dc61ba437a89630dce27fc06c88ad04fa13440c286e51402215436c8325063a03dc069812b00161cbc38082a50f0e271c15c82df0626083c104888900de25f204ec6e30dd21bd44b182550dce27fc06c88ad04fa13440c286e514021b640c8897d0582027407b80d30256047c39781a70e02260c3c382e9040a0c4a04ec6e30dd209040c8897d04aa06e437a896301b222b43728a01013a05ac4f8851b01ce0714383416b8dca1b8c3748a0112fa0b0437a896301b222b40c2805510aa1b9c4ff80e301d6002c48c87a100e2148c0a7834b11121d044eb820b103e05aa3b1c32b063a099c03e80fb14d1027637186e912fa1b9450088550dce27fc2c385830afa0cac18e83910ec6275c304837513e20da41b38485013a129c13348058dce1b9423a85fd0c49071637186e904aa0c9418e81a71306071442947638dca1b8c3748a0112fa0b0437a896304aa1b9c4ff80d9115a09f4268818500aa215436c85870b060cac18e839113ae0dd41b38369013a069c4c182e9040a0c4c3c287870dfe1c043b1880503b6198c108862f00f2099c427811b0015027637286e30dd2280416086f512c6095437389ff01b222b413e84d1030a1b6403e81af01f60b9404e8889041600cc44fc313025a1e1c38fc8070e5d02762c38331065e027406746f58e3e1b8c37488550dea002a2b2c9190a461efc2b2812a8eff1e1c189471f8662013475146f58aea0cc418e80d302f1095637186e90e3e21546fc86e90dca1b8c198832f063a013437a82011d46260c4b1808b111201c403780790b9a084412a8a868e3f036453486e30dd222b437486e30aea0cc4195831d02f2098c4b1870781f601f237ac6e50dc61ba4500857d0aea0c9418e804d009e291c54982ab0a12296c4e3867713f5095637486e3065e0c7404481ef0402260a088c185025e030c087c72f100e1c7a073c6e30dce1ba44ff80d9115a09f4268818500aa1b945008a7102561824305872d13e2262c37f80eb0e821efc48c40d98dea0364073410d8dca1b8c3748a010dce27fc304860b13e203a44c540d981ee1ba437186e514021b9c4ff86d9021a0364088810f01ae258c48c89f300fa196c262863904e60b9456d8aa5027a04ec70089c70cc63aec40682550e0e1dfa073c6e90dc621541988325063a002c02680e71d46246443ec87d12c5221615589c68efb20ac3be487d8276214e15289c68deb0cbc1958325063a1bd472a40e78dca1b8c3748a010dce039c4ff46f580aa1ba437188550dea002c19886e50dc61ba450086e713fe1b642be8575063a035406e80db01b205e44f8898b0c5a24644b1851b0c120af450587bf0e8e04f438289fb104a141c33886aa8deb0cc437286e30dd2280437389ff0aea0c74026817d12c6214c48c80e781ce1bd403a807313e201e42e6897d0c12215e2d78aec90a7060402a86e50dc61ba450086e713fe1b64192852305861efc3a086ff0f0a214c4be885712d609ec104831305ca0b7c03e8e41138d215e37186e70dd227fc020803b13ae2224105816a90a71b9437186e91402148c0c080550f7e1d0437f871d009a009c197831d00de01dc44480790846030c103820f130625ac0dc820082d71ba437186e51402148c21386d9099a060c3eb856d0a8227cc3c2871d0586160c19580c3017e009c019816b115a0c4c7188273022e01f2427c6e50dc61ba42c3857d0aea0cc4425807700ea013402789191d460f944b1813d13f614242ce85c690971ba437185870afa0cc419283e7074601444fd81571d46246409e8962901309f4331812f10161cce3ef87328fff014400547f18dd21b8c0fe85e08fdf1ba4371859b0bbd1fb608b8e308f7f0b0c0a7479d81aa116a3a8c60b1d7d0dd61ba8aac8e4b1c943ea47498ada1c8639788070fb11c0e38187208e4b20ac3a446a58b36178230dc33506a517be0978565029d0e2640887fe852f1b9414b86e71d910a5e03c86e90dca1b8c2c1857508c211e414b83370b1e215442b85c50b522b0c56a8a9f0bde12d4577848d10a50a5e579816907120a5c30d81b9033117be37386e50dc617e432a86570c4e121c1218231084b11146f9822a852f17bc23c8169071201e437486e50afa0cc419286a500fa2bcc2c685f90c3617143a88211052e04c439242978b0615d425c8425052d1a9637386e306560c7413182650bf212cc32a46338262034c09145ef88f205a41c480790dce1b942c1857506560c742f782410332189c0dc85f904ca12d43a8807d15ce109637486e70dc61a920b4c33502d10e2603c8633155a0dd42f785830b0e0e2437386e5048218b431384790bf210921bac375143910962ba8583096a1b8c21289d115862b542468aee8bdf09042f744258dd21b9437189d90b52275a108c6e90dca1b8c108842514011d562788eb88ea32a7c577832b063a1e72319c0790b0e160c1c88eb70ea20cbc18e83250656395437a83370c0e1b9c372857d0aea09040cd862d0c4e0da423c85f90bf6045c03e81e700aa141c3aa851f0f7e16a456a8aef15e213d431947bf8dd21b9c37189ff1232262c13982c30ef51d5637386e50dc6))) (q (q (ReplayFast.packedGroup 6 0xa744e442978c02376a13dc3d1009e020212ac51d01cd06ce13d81b2846f1fd4108c7df0e4508361098429017d07162d0850881c3148c3df80e10d5d05ae2548120821b0cdc1be834e81c3209406cc7df0e8d02de2fc8592813b027448b88fd0282232204ec09d129604f44e240b386960faa058c2a3053a2aa204ec13f0276258204dc2a3039901be37486e30bbd00d637486e30afa0cc4192806f006a055c48c407d86fa011201ec19101e900d637186e9013627c401e803501ee01bc37486e30b0e15f42ba8331063a05e44b1813b027a271c4fd85090a0a1a3c346807d115a04346f68477147a2ad456683e7077601e204dc03d006a03dc37286e30dd2280416185230dce27fc36c857d0aea0cc418e8609099205e44b1813d13f614242828671087e1aac41087010f8e119a01ec03501ee1ba4371857506620c740bc8963038a1ba4371809b13e20c742ba803501ee0cc40bc89630276271c0af8325089a00f204dc6e30dd20c742ba803501ee0cc40bc89630276271c04d807d115a056c086809d00a20e8c14b8a56813b027437186e910aa002a03ec6e30dd20c742ba803501ee0cc40bc896310aa160c07e80fb13e601f422584b90ca2164a04ec6e30dd20c742ba803501ee0cc40bc89630276271c0af86e514020b0c29186e713fe1b642c18325055219c4280803d13e2038c06e898b115a182c13b84d101fa1aac4f9881d09721bfc31788030cc500f637286e30dd228041618523030601bc37389ff0db2161c198832f0c121324355881d1042209437f87010e0a1cb43eb87c70e8e15b423487bf078201e41ce89ed0842107c44489d701a21e7c01e802712d622b413d812e81370c9418e85a5055500d604d8eb70dd21b8c3728a010dce27fc161809d0dfe207429186d90136169c357860913e21d444c5803500de21541a5884b1ce1026e01a809d0dfe1f1437286e30dd22804291806f0dce27fc2c3857d01360fac19e834b13e218242648468813701e4037832f064a02c404d8a38816301bc37486e3065e0c9403481e712f9026e0f38210806b027437f881d0f8a1b9437186e914020b0c291806f10aa1b9c4ff86d90b0e15f44eb84cd006a27c430486af0b4e0d441f58079067e11a201ac035013a1bfc3bc87410dca1b8c3748a010586148c0c1806f10aa1b9c4ff858706620cbc192831d0f7e02cc4c580b111120334071800b013621f2058c6e90dc602b402e80b112f902ce3058277046d02c60c88046806b027437f87410dca1b8c3748a010a46060c03786e713fe161c198832f01a2222405889f10166182c4c587bf00ba25f40c880b701d200d205bc06f0dc61ba42c3832f0662034444486e51402148c0c1809d0dfe1d043df805f00f202c44f885831c9d02ce37486e3013a1bfc05889f1103a1d043728a010586148c36c86ab0d5e169c33886e30dd2161c197833100de034444486e51402148c0c1857d0aea1efc02f807907d6120c23b850715ae13d44fd40b18dc61ba42c3832f066201bc0688889103a1f143a086e514020b0c29181830dce27fc36c857d0c12132435785a70f7e11a402f833d07d601e204ec6e30dd2060c37389ff0e5a027445684d104fa04aa04ec6e30dd202744c580b1021a090453840b180de1b8c374858706620cbc058888902620342058c6e30dce1ba44ff80b113e613143eb874b0dca2804291818300de1b6406c830304e601f4089813112c615042b6816d016e02cc50840d990061b8c374809d13161b9c4ff80b113e6131406c87850dca280416181830db20c9418e8313021a198c31c807d0226258c16f885281631b8c374809d13161e143728a010586060c03786e713fe1b642c38331065e045408b896300fa09cc172831302620344058888881b31ba437180b1841e082c4b5819112f902763c2874b0e5a1b9437186e914020b0c0c1806f0dce27fc36c858706620cbc3058277013a22b4070855d098a132426689f313e2275c06e80d9022a045c4b1807d05ca0c4c0b68089019a2224058816a81b301bc37486e310aa29c414b848301b102c637486e30b060cac182820f016225ac0b6804112c60454718416b8dc61ba437389ff01c213344eb84c513e61574396809d115a09dc3c2874b0dca2804161818300de1b645138115022e258c03e82e5062605b410780b512d6010450840e18dc61ba437389ff04ee1b94500860b10061b6433340d99096002a04ec27703061344095406f8dca1b8c3748a010dce27fc02a80d9115a0614268827d01c2159407086e50dc61ba450086e713fe01bc4c5860b10aa027400580d3041a29c2070c6e50dc61ba450086e713fe01bc4c5860b0dea258c06c88ad04fa134402a86d906560c7407b80fb00fa099c317866310061bfc3a0816b01c224620b5c1850a461efa070c6e30dce1ba44ff80d9115a09f426886d90dca2804037898b0c1603dc37a896301f601f4195831d04ce18bc33188030dfe20743bc82bd10aa0c9411a809d001603844f8851b0d5619c41508884813b1b9437186e914021b9c4ff806f1316182c039807512fa173403c829710ad01be37186e9013a25ac37a896301b222b4120816b032e01bc3b142098fe61d4a0e2c13d13f5039e0c285ee80df095437486e3035a1bd44b186e713fe036445686e5140221540f280e701fa27cc328859300de) (ReplayFast.packedGroup 6 0x18de1d884610c3518460dc81928993004c37b448b8dee1dd411544898502099a1dec3770bd908ee11d8e3a83af16540eb8d2d0b2a2afc279829d11fa18fc2448491091608bc40087ab0eea1cec6f0814709920e62114c4e501e1075e4c985a110ea220c4cc81d503ae265c4b6898d07da0d9c72c85e30bbe07a40fe86bd0fd21ef43dc83bd0eb61f6431b81cf1a922a5c54d84f3073216bc1148610877b1eec3de83890eb619040e786df1a922a5c61c865f0cc20fbc1f984f305320e641de878c934308f40cd499f88523842340c6810b2526764b6898c93371b2c2ef49999106264c2d0896d131a0fb41b38e590bc607a40e5875f1bfa1fa24cbc88311f9264e0fb8953836a06aa441c62f090e18fc24886350f820fb444188011915221e30987d90ed9220e4a981d9090e1f0420b840107da0da42d08993100213cc1cd8abb0f5207a439c81af0356051c12b81b5037230e442a80cf0bee022c2f088870d16220a4c9c7c10826105c1f6836910ea0e4c14e84f307361ea46fd844708c2352454c8a9d08ca348c73d898b17a5254e24387c107da264c4a9829d1915264e0e6875f1bc22636279839a92a7121c3e083ed131a1ef42798952931b1f0420b841307da0da443a8393053a13cc1cd84470f5a118437e81cb03d206bc0d5825b04ae06d46a48a99153a0ccc2328d2301a608f473d815501e5262e1ef861a93130ee47634985801a02bc0354983846208b24bfc42f12fd092e125836692ff08942fb497d848606ba4bdc48712f30fb43e0497589e60d9c1b483ed090e0e6c4b6ce290fd125ae27989699c561fa24b2c1fd00a5258e1f689538f4e0e6a49bc0150ded246e388875e923307f40d54917882e0d9a483c2d50d7523f627987e9053a1ef46fa875b048623a60e781e9035d23261b688ad87da0d9a387c013015e0034378870f00d522ae19a8e9891130a74442c22d039a21f611881d1033521d62d083371d312046232844489930ef417484c8900f04c407747b78fba20c21dac1f30ed61baa125c3ed072d02460488cd6848f11147018348812316546858807150629fc14e84f30fd237d43de824b048e1cdc3ad87a7028e05140e681cf07360e6415f81d50a8602441da878f0f6e0fe2407c3bf072d20262f185e90b65201e2ca8ced090e18fc3e083ed19ae2006279829d07361fe611787f38eee1eb23f4c4f308911f962f583770fad1bfe29385068783109c37f4183830a0f02070c18301c11dee15d877a8fc31b7c40447df86763a023e9c1831c29095626582548f7f060c711470189961c021a9c33506a517be36e85ee8ea31b7c3a8478183061efa361c2811ce9199e36f86668ccb1b7c332414f8306053a360c6db0d811afe36d86c2830f1b6c35f40bd830e02f2331c6df0cc51aa636e86a88187061c06140bf830e02fa097c185025d04ae0c2812a825b061409646ab8dba1aaa357c6dd0d5d1a9e36e86a68d5b1b7435645eb8dc217aa3a6c7df0e991bee3c086fa8eef1e043bb473d8f021cf2389c7810e251cee3e9873a8e231f4c38847b58fe61ed23d7c7f30f5d1dae3f9876a8ecb1fcc3b247cf900e1f3a39cc7e90e711f6e40087e48e1f2004387470b90221c2a3ecc80f0ff115b63f0856c8faf1f6c2b647d58fb215b23c5c7d70ad91e263ea856c86271e2c18946eb8f120c4a001c6eb00051bee37d80028ddf1bbc0014857866a375a060c187018105b60c0816c8db3152436c468d8dca1a3242ac6e71cc51bd60c786f48d1f063c347433186720cc2106c1870419214e3708ec28f3b0cec3ce484f866a3a32425c4db1d2920ae0c58ea6903f10cc747481d8dca391a068c18f01a1033e0c780ce869f0cd41a740cd831e03320abc18b02ad0eae19c83aa82fb06240be4179831205e222dc33b08b5116619d845888af0cec22b434d866a0d321b4c33706d10d9e19b836688bb0cec22e445f8676117a1d3c339074d0ebe19c83ae87530ce41d443ad86720eb240ac59f1bed1aee37286ba8cdf1b9c337466d8dce19b2335c6e70cd519a6373866882f706240bd46d78dc61b5a35cc6e50d711ade37286b68d6b1b9435a46b38dca1aca3e3c2d31cd91f16117877303991e36189856d1cee1e323c1c78306251e3e189878f0f191eae11781cf0ee738dc3b947a1882e1f023cfc04d018a020a3b4c82b0ed11e1e121822e8e5f38943d546f38de6000a195c6e50dc60caa392c7250e821b94371872e8f0b166456047798fd220523b1c57d0aea14223b0c6e90dca00d44fc8675137d1d4e565874b89ee0e6a3a3c67f102611223a0c6790cee0b02397c72513d619d44f447258dca1b8c4d989b70ce626d2391c96f11a6017c43a47218ce625d238cc9710cea25ea383c08d011e249a382c15b003602640018de50e311c060c18279025d1bfe019820b00ba044230bc6170b251bd610f80cc871b154425a438b871616041c646d988563a22351c4330a4e162a2f6c6e10bd91a3e21d80cc8d1b188c29786b68c731b94145861f0cd517be16186ac87d315bc2b983e88acb13542a7842d0b1513362cd85e68993060420e80910ada1c940b643538b860d4a262c18700be14840a7444d83060afc02e814e8287000c3b08142883f17f419d80d508f211721e0c27d09a215b4390812a8663013c1d4432b8bfe1a4a160c6e50dc60c9418e8a9d054a)) (q (ReplayFast.packedGroup 6 0xa5c57387f1100a1e14570869d058218c44f747f18d4a2b7c56586e90dce1b942c3857d07ca2ab41dc80790c62278c4ef86750b5607323c2c725052e2b9c3528adf0dce1b944028ae10d3a0b04318863b13ea183c1b184611cf91c963c287248ec70a8c0e747258b0e15d4392841b0d4a2a1456f81fd0ec6076456d8a37139a3a7c42b47638b0e15d420d87f10b422bac56581fd0d4a2b7c1f682a31c660ec41dc8aad0b0e160c1a78adb071d1c965428a531c2e2bac3b18e010e49294e5608acb0dd21b8c1f885e503fa294a4e6c5870b060e3c3528adf159615f41f28aad06ea273274fc1d11c4a161c2c1838f0336038c73e4e958bfe38724e9c67313a53a3e4e1813b12293a36254845e9d1313dc1518aba9d0313cc2234e7b9ce61f5273bc465068d378e6f18398865737b419545af8b5e0d0a3a0c4f51d711c8633886a50dca0cbc192831d075a013c15581e70e321d043904e75806a16a41604e6d80a202aa731c941125a03fc44a4e558ce6252a723c5a912dd391602783d1075527560fe8ada8b5b1ba437285ac939b0ee44e545ad8b5a16bc4ea49cb8dd21b944e585ab139939063018e1d866e387271dc62f0d8138de2ff84b89c5306e40244815890e1122352c8150d4a2b2a712c1b9032d388e1a287910ead1fbe19d86010b251a962cd86e90dca171c2e281d107621a940f481cb0ebe37841cb83ed0fdd38562be85750896140a4e2c9c5072d3806192831d055537de2cd8592935f1d0437286e3135e19cc4d6482f905e17aa54ec6e90dc60cbc18e82010822177a40ac59f1bee2054195c325063a2b04575859515ce0a9419548158b3e1ba437285c51bee20542cf86a503d21ba437183d7158228dc2ef84110022294c00f8a9d053e382240ac815155937de2cf8ded8dd21b8c20485de9bcb1de43ae4ddb8b3e0ce42c94af388ca110a578ca390885046608c817895df15ac3c54aed89e21122417c377105d2b6e0dc81aa95af167474c4ad58b3e013c1eb83aa8d4b1ba437186a4959f167c1d54acd850a19b2563c157059e03c2561c5250a112afe16981e6956b0bec0bd4ab189b6134c1b24aa981560294552c21901a12a860f4897c953f0e442b984b8953709fc1334a9785ea099a549c19703320744118877295170ae43558a878ad63a12541c491088929fe1dc834907321184273845c94eb37c40e64a71835a29b60f482430f55260e4c1819a94d300444644a5b8aae05ea519c21d03cd289e3018592942317dc19086ba8123024442ac5a11053180c19d859284970a3c42a41ed82f202aa08ac2cd042a0cca048c24b03da02442d3862f0b2a28446c98d6f03720ee45bd800f022a317c00988c8822b07f408a41ed812207b42d38a11035a090c5058d3e8497092c0e881d9032e20a40cd4a1d946628c41994829850e169c330809103da28445688ad31326279c1998d3f143a1dc43ad87eb853a073a125c09103da169c0e5875f0eae1d743888de10fc637ac2ca8a111b262b445698993049627f42fb8d3f16f620a40db89e7066628741df800d14ae0e641cb85b3084202bc05c853907f21fac2f64a1d980207840cd8a0384620a7411649e78b4207ec72248299326065c0cc81ab035a0b340fd827f06651ee623286148f4b093c11540918b2e0242330c389044a0d3c21ac4350bed075e52d87930f4e0e5c1f687b90f8102462d381d70121197e26c84b48c8310bc1b3460990521afa2d8c7a7073104562d0841706ce1f042f185e709aa396421c86cb0722089411384b90086045405443899cb20894110819683db169c2ca81ed0712075c6c9438983da0dce2cb89e68563197c0f8c75f0eea22220f6c1e90b4e07b450e81ab036a075c62f85a1082e0dca0f6c1e90b4e07b40f88a27143a06ac0d781b5036e06e412181d71ade2b445698acf16f6168443a83b91b7a0ac41cb83ed06e70d9c72c85e28563003c1dc85a10b4e1e943d183890f221f8c4c48a0306da0dcc1b383690802121c2fb85e10d7a1b3432083330c1219841588e110b61296e1a1836d06d21ee624387b894af07640354a47888a28e61b6848706d1289e04483370b4e28740d581b5036e06e40eb8ad115a62dec2d089fd0bee033c2f185e11a7e0fb420986cd0666289c51c83970f5a1bf43d48a3d9bd6222251ccad315a20e4c1d883bf069e300473d81e10a62021a513c3ed15a62b4404483930c360d441d88e7b072e262c3d18c010e1a287e0ec8984943b169c508c5970122340a4e2c9c50f591e1e3c381ae94170a743d54a09801e00543784a0387720d22464c6f113b21e9c4644a01845e27fe6f586f293fb10044d149fb853a08ba4fcc2d10d7527de128822e849704341be83b1049527461b389d106d11dce0e68773045909ae1be836884d309ac18b826893e70ec41cc49f192da0d224f6c0d508e611724f5c75f0f2e37841a288c991920e5a4f4c43909b60e1a4f3c59519d927962cb8ce493c3338c0f78c4293bb11d430d47b9888a1ef43dc87a70f220e5c464834293b325b41a249d7873638a422341a984ce06a24e8c4130971273e759844493930db41a149c787da0db46ee8396938b1bf40e549b786fa39f24d2c27d0f19268e1bc8366933308cc08549978e9a0c4a4c6c3ed02b202aa4b6c7910005220e0f781ca903b0b4440e465f9bfa37842798399088e) (ReplayFast.packedGroup 6 0x25224d3c6c70cae269c70d4ef787a239141d68351055a0d3a77ac3670f820db42438e5895c33bb45704ef3851618843374ef1843e0342777c26113bd3bb61b4842d0f813bae2ff859d0d31397676184f51cb93ba61d6842b075d3b9e2ce85fb0d621a5a772c1d9077e378a374c1e51d8a0f842e486e90b953af619d8ebc9dc711dc30d497f801e25fa770c46101e52ab62938e7d08662ab276fc3d107510b1e177819b058e066276ec37b1cf93b6e25387c09db3168c1d74813888e204c33e4ed78b0615241d64ed58b1215fc1f28ed3831e062c0404a818b322a02579c4651c062bca768c59714b93b3e2488df49d9b063c0c480a49d9710440544ec9831e062420580a482d706240c680d702d53b1e38f877e85570c8c18d82aa850f0b0c355427f850e09fc0d642d18b1a0b3416885ca9d8b07940cd4ec389ea112237ac043009210ec37a485d90de03ec42e4ebf84fe066225fc213085217b2087c27d09a204b408780c0897712fc2b884ba9d770cec19b83390a9e106c2c084b49d6f135425a4ea787660edc3ea4e9d85023a72751c27d0cc505f62ac817c9d3f13d42234e9389b6134c1b44e918a1614242a48e7589421f02738c1e303be02c20eec1dd03c202c272cc4451c07380c1a34e478806105415781c906f60da2346c2d10d190d46028840b07550abe19b8363055e0d3c29683509c671f042f185e50b42161a320ce590c8217da714c3670f8213541c84e1d8b4a394a1a9c3530c59385e2d184110755385612d81ae9c03123c2224ded8372389456d8993033207ec01a8aeb8d1e2b9e14181ac8d1f010c3478e2895c30e441b44adf85fe15640bd4ad38a521ae2567c4e109ba0d42566c6950d3217ec35d4acb8aaa2b0617c86d68437177c2f3821b0bed2ab62a381c909aa134c1a842af855e153c1a884d303912a7630d83ad069e136c2a48525085a0722542c3670f820b062a382c094af154c55a4a5395de1aaa3f3c19b050e065a389c7130fcd28de0e0819893eb1cf43d649ef815e00da4f1c1b91395277e0fe81ae93a734b41b88d22939b14b40e4439f847a0e7a4e5c197059a06624d7c4b3024526ae32b865d134f135c33747158e121c524bfc371068925de146811e858313541604645959a19142c94973879a0dec0e442c785020b1a4b7c5570ab2179a163c21d058e02c2491c4f70cfd246e21c838e91ab0d8c20d472194261c660c7818d0372010a374c2d10b7a1a3430d45c78b8e172416885330d6d1b962a981768dc7153c0e446d98d8e1952352c5e10bce25fc0d546a38a020eb2142c2850cdd186626b866c8b9f035c255860108b516b6147866e8b53148c2b582a30d59161e2a885868b1702a408ec553023a0bdc0bc458785f2194c36b4583879e2b3a2bec2d50b861ae22bac22701a1159626a84e3024511ce2e78592873f0544076437589661f02199c1d914ae246c0e5432f8c320b442c985a10d710cae1f0834e864b0214040821f019d0c762bc815308e6045607980ef051238c204cc01b0e2e08cc04c897b021500d601a8114858300d435142af806a1592156c0351d210a5e01a8e92839300d42c540b1806a0cca03cc2ad062a0aba01ac297006a1694338832a80df25b41a3403581621a9456f88d50b1a1ba437185e103d22bac14b803503921d5c3ae87e30ef201bc16085b50cfa0ec4491406f865e0c9435280350dca079c14b804f11aa163437486e30bc22a746f68aeb0672161c2c1831d054e01bc03c86730aea0e1c1cf8375037238a400580db03310e7e4d585a9134d01be14b88d50b1a1ba437185e1153a01bc2088ded15d6161c2c186d907a20e1c38c8375135e26a201ac29711aa163437486e30bc22a7403784111bda2bac2c3858303a20e7c712838706ea16b44e586d90afa16ac4e980348dcb23542c686e90dc617840f4829700de10446f68aeb064a0c740e487570eba1f8c3bc86e507621b642da82a712ee19cc4b846e591aa163414b8aeb0dd20c9418e80790e42139c33e82a71c8e25ca1cfc29711aa163437486e30bc22a740378ded0672161c2c18e2503360e3c1a78e7d073e39c22bec5830b0e0a5c46a858d0dd21b8c2f08a9d1bda0e1c35286e50afa0fac38c83751c0226b238cce25037201ec0234575852e23542c68aeb0afa15d438c861b0e42113c2834719852e23542c6806f082237b457586a50dca0cbc192831d0db20f440f382a70e31248e273872092433a3c4af491f827a23ea46ac297116b0ce4448c5a30b251b9e0dc81ac852f1b9c14b8aea911b07640e5481585da1afa402c465048d1fc645f80fb11211e1e45a80fd11191e1639386be8ec3240c4a8813b13611d4e4b788d502762482392c8af124604fc48f46e78e4a1b94371857d0aea0c9418e8e1d0c060a9428286948a0707a43c340799cea01e2221c39b07da20543e042978ce21c9414b83ed0f82121c28187530ec20ec430d84611c2a11dc56982a308861ef43ad87fb0dcd1d862818acb07321eb437e87a90ef2140c338857d0aea14243b047538a061a9456f8acb0ce2161c2be8575064a0c741f28aad07720aac28482a31361140e27b8aca852f1d4c56586710afa15d43d487ad0ef21bf414b850315a613c43b0c2a30dcf1a9456f8671064a0c7433e81cd0b560a9c3b042978f5a1bf43d187d90d4a2b7c39286e70dca)))) (q (q (q (ReplayFast.packedGroup 6 0x16b40c688a7031623d40c4894302fe181c310861f13723a3c28e84cb14a508260c38589065a1b8478141b3830e1a8432381b3031a229c0c588f5031e22040c4894305361614194817f06263a14399856b0c46259c0188701137208243374623830e1a8432381b3031e220414d8eff0c4610a44df46a18312250c0c582ed05ca0274324898e8c8f062c0c388f50312250c191857f05760b0c4c388f31d1d188e0c688a7031623d40c489430b0a05fc1898e850e6615ac2d6820913721474265878d02be04aa2d5c733099e1f3a104c6070c3a3a3c29186aa8367063c44082131dfe26fa0c3c29b031e06240bf818b1136061c09d82b710e206cc2ae85670ac2132c26384d112ae25644ae820905b6027418185410d421e3a2a0c585031209e413a891d125618842d643038b0a0ca40c48833104e1b04317866b0c0e187431142db8b0a0ca4323866c841306240c582db05c224d4324809c836706240c3813b031e21c415b889b02fe062c181891d0062083c13c85ab013a1f344ad86e10a820b6c49a864912ba09e41078031025e1cc410481b28a8309e42a047cd831e0624438817f0ba2174c4aa80a9124e108438382dd140e3bf22d5c89b04f2063c0c4813b10e20adc0bf86db05c21502181c189030e04ec0c7887111360a6c0bf818b064615fc3e685ab060609c413e8275126a25744958eff12b610a4324809d0f6e18bc32589590a7e1b0441887dd1e0223ce30f86ba8f6f1614194866c8c93161419486490cd916ae0c3813b03120a6c0c585ab05ba0b6c1708927126a02740d387b70f970ca418d82648f6f1b1c57445ab830e04ec0c7818910e216ac350c2130f6d16ae0c3813b0f9a062415b829b0b0a05fc3c788270d4224ac2d5895d0b5a181c30f8f010c471aac4af45ab830e04ec0c486a11256226c0c7887102fe1f3415b877f0e3e0c4c3e78eff12b603643c787cb104e0c8c2bf85ab0d76181c31189570a3a1f42350c17f030e04ec3e682b70efe1c7c44d86a1025d1f4609784c508d200a401589d88b57061c15b813b053606240c58f0112be17bc355860b0b5624ac0c887248f9f00cc09747cd83121b843dbceff12b51a860c481870276162419686a10dc217dc4ad46a1830e062409d889b031e21c4019894f004e08c415b858502fe062c2c4831301b213143b086a11c9e255a350c18b031a118407a45418062083c763812e830f15fc191818b030e245435c86bb0bf620f42a086830b25198e013838e8a83062c0c389150afe0c8c35c86bb0bf6168434c44958c621b020c3c1890316230416f889b0572061c489827d0316063c432817f0b120cb42fb89110426267a0c3c2b90dba06240c588c105be063c432889b05361614194817f0b120cb424a809d0bee19b433789110c5e181c1098187105a20cc2b5878f0d5609d428d88e109df188448544958d3616142bb83290636125436b866b0b4217ec34b44958312062c460889b05360634324864711ce049407d86c714ed0a6e2bb831b0ce21edc36b829b0c92191c24a82a3031206342bf83230ce21ae40c7817f0316162419689431102270c47a88a71376263c36e85230586131c2a0827105ca17dc4df821308521e3224ac6710aee0c6c36b862f0afe0c8c35c818902fe063427584f509de0c1c447891f0dba198c09e88951cc6250426387d50f9e1252331c6dd03120634092818f02fe062c45b886311c623cc07d827105ca131c24a8a6b0fa21f3435087350f061e2405d812c860f06240c5866285371edc2bf83230ce21ae40c4818b05360c1c331c141027e19dc46343078ce215dc18d86d70c5e063c0c588f9060e198c44a813d10c610a421088f70ba223ba331c88f09a209f42bf83230ce21ae448f86dd09de13ac0c7817f0316162419687dd101617dc331869f0f1a3c1c09e8863042623da783c18f031221a41098944860f15fc19186710d72247c447857706361b5c3178f07060d23e60c4818b128e04f447c491f8312062c48f4f07831e062c44a813d05d2218c46d84290ba623da44ac18f031221a42148421128a174449e488f8312062c0c6888f027a2252183c30506060c1c27784eb031205fc0c58589065a13443ee880b0fea17dc331869d0bd6251409e88f6853719c42bb831b0f6e1b5c317857f06461ae40c7818902fe1624196818d0bee3c2c14d89431102270c45389c1137e1b74161827d09a2084c2148f070e6a1e3c0ae812a8537063c0c4817f052a0a6c44d813b12ba257c4388f0912b53c2e0c7817f0316063447a8915122621944498911052a0a6c784c6dd04fa134410984290f1e3c1e40687f70cc61a742f54f05922604ec4ae4f018276148c4af489b8312062c0c6889b0276224a73dc6df04fa134473d86648f6f15fc19186710d72063c0c4818b0b120cb404e8efb1df222043db82131e051ede0c588f50afe0c8c33886b91386148c16181891286151417686db02fe162419687b70f1e20cc362862f1e023c0e2fb89be9e0305fc0c688a7031e22042c2832908521e34268866d13811ede0c489430a8a0bb40c688a7031e220436d8585065205fc138827d04ea263c4e089871dfe26fc214866d1de618bc32589b90d8a26ec26087b69dff162419685f69dfb030438186ea932f03ec138899702d93bee0c4818b0cf219d44904ef98312062c339891f923e) (ReplayFast.packedGroup 6 0x25c43b084290b8226fa088c18d114e09f43e882710f9a161414240d9831a229c2c2860701b209c413e87cd050a1f4206cc18f110213144b8820b02960634453817f0222159c2b084d1089a1f4406c86a1062504460c78881098a25c402e820b031a229c2c28189031616241e089a90256158c290851d02221d844dc860b804e393a095c18f1102063445384c512e201741058607029606244a1858502fe1134073874301b200c438f8967025616b40ae87d10dbe0c4a262c607031e22042c2832911e61f4c13c820f12ce19bc3e8860b0322261a13cc8f30fa6063c4408189128602cc13c89bf0b8226c4211805f098a1c0c05f808b011a188a262c18f110202cc47987d304f226fc2e089b102961d1426242798dba063c440818d114e06244a18585065205fc13c866f0fa123ce0a5818f110202cc2df85c3137e26c402f852111e61d140a748f3831e220421482130166169c323c3770bd5052e059830906160afc0a582bb058625c44c389c30b7e26fc323818f110210a40c688a70b0a044426584d113723bcc3e8464792e2261c0c78881031a191c45348e38d5e108c57748bd8316063c43288f50166082c10988d70b7e20ca459c5bd1df11a9e45980b31dce181c2d381890316063441d8815013a22c40c4818b116e0bb429e891f1df2145445e86a6916702cc77386070b4e06240c5813f028220e440a809d0cf214ec17088b3118e0ae435488bd8f0a206a459c18d031622c630e861f01e908d60c4818b01663b9c41e8815013a230416f889b0c0e05fc14a8efb0542187c47082751d0a399c11a48338312062c488813b12b520c63f287b6902b15dc18d86d70fcb166c05b47d18fa227023e9c189031624823e8c18903163c123e6c1890316263c496813d11c51f2e02783ac8e031b1c34c46ab8b3a1a02341c601094e117a33bc4111db1185e10985ea8bdb084c21487e4865f13444d242e78b3e013c1eb83ac85bb16242bf8339066a0f9214dc05108223b32143c18f0316013c03f4187830e19dc33a8960830f39544a1412583d2028a059c5850652063c0c4817f03160c8c2bf818d0536061c0598141027e222c42f8eff11861b842148125050e02743e682e10d721afc463882d0e4e145415c856b0f121aac26886070cde2312143c1250316061c0598141031e062409f885f1dfe230c21486e1107205fc191857f050e12fc3fa87dd0a2a144446388bd0d721aec3418616850f062c0c4818d1116131c26888bf05b62312092c18b030e02cc09f8141031220e4191857f024a0ae415988c711660cbc35d41258166061c0a0813f0312062c29d809d0a7222ec2ee88b105ba06344458537117e0b6c462827d031e217c77f88c30852084c0bf8e108167063c0c48589065a049443487011dfe061c44780b311f213440bf81890316049445b851705ce0a1c04e853b0bd90a1e2c4832d0bee062409282e7030e223c05988f909a2062c45b851702fe0a1c2f6c7dd0fea251478385ec8d2f1cd40974287830e0624092883f0aee0c6c29b84ed0a72250449e85d7060a0a1c36b84cf8c9a164a143c6c7050d0c162048ac8850f16142bb83230afe12d425e860301ae1a5c3e5845c81670b9c0c48125030e062c3e880b3050e14dc29d894105b60272173c189024a162419686e1060902ce0c48125031622dc0c3888f0b0a0ca426584c7099e24fc4a0893905b6027477f8f07016619b43378ef30c961874494892d123e0af413a82e70fa502ce0c4818f10d2062c45b85890afe015402f80b312751f460c4818f10d21624196870188520c12143c1870312062c09288b70a2e05fc3ee878b0ada20947098e690e6a0a1a182c5f712890a1e0c381890316049445b8517111e0a6c2c28329050e181c33742878312063c434818b116e0c8c2bf828712921aec30e861f127e24a413a82bb0f9e1f42092c18f0316061c09e88631dfe23dc2148189024a027436d83050a7a223c14d8585065205fc191857f0d7e20c43e686b9123e14543ee84d111f21c0433747cd864615fc2d08acc8e03181c416856b106205fc0c585150d561f7415e84cb11be188447841258316061c09e8589065a04942fb88f6824b062c0c3813d111e0a6c2c283290312063438088f90c920b6c471812501f629dc363866c8e03063c0c5813d10c610a410986e10a7a223c0bf84d10e02062c191857f0a2a23ec35c8683031620ec191857f0a2a144447d88f10f97185c35d47018fba1fd42f64305831e062c0c3813d10c6223c14d8189060a0bb40b0815d05d20b9404e88db11c6174c32488f711f210a40878029006200ac37b88cd0e9e069c0d28a8d0d8e1f2a0d9c2ed05d202742e98980830f061c2c4832d03663c0a311c9b30baa2602104c545102906ce0c68187114e06cc4e084d104fa08240c588f5031e22040c4894302fe084c214862302ca0aec15f814b130e25c40888647806206444b34623831a229c0c788810312250c0b0815d05d20b940878981131e083601380311d3a259a0b2c1650852084c3c68313029a0844399820d02b604aa0b2c21302c909e610984d104fa0b0c13c816582ca057c1898733025509e616185230852084c268827d0f1a05740c141b38412061c0c688a70316063c440818912860a6c2c28647036609e4138827512ce263c4c38eff0c9226fc04e84290a8a)) (q (ReplayFast.packedGroup 6 0x5fc01888cf025e1f4436f827d0f061dfc3938e730296167435f8681013905360c580d90312230405f88f505be0634449883d016605fc191857f0299043e05f818b01b223d40c488c105be0634449883d016605fc191857f021e053633882950d6e181c40a809d0db608d43e884d104fa1dfc7398666821f062c06c88f5052606340c580d9112602fc0c78865021e00c4467812f0fa209f436f88f50312230416f883d016605fc189877f0e9a39cc0a5859d0d0202cc0c580d911ea062446082df031a224c194817f06360274775854502da265c07b814c829706340c580d91126233c09787d104fa1344191857f0d6e181c333412f831a062c2c288b10b59043e05f812f0316036447a818911820b7c0c7886501661614194817f018208440a5810f0fa219ac09d86391dce238450682b30625043e0c5818f01b2219409781891182063444983290636043c07b80fb029b099c473414b8316063c06c8865025e030438d8727042223d40c488c105be0634449862f02961f4408780fb01fa057c473890f0d82194c04e414b817e062c06c88f50312230416f883d016605fc09d814b06260ad415988d711c216e408886430b25052e0c580d9107a02cc0c486db141a1aac04e413b831a062c06c889304e209d447388e10c92044205fc12f0316036447a818911820b7c0c788650fa604ec2ad851f0a361d84485814b017e027434a814d030e030438d81610e4e38ea0c3c18d0316224c0c78865006600ac01488ff13b205961a58ab682c3052c0c580d911ea1f4c15c86dd0312230416f818d112602cc2d38585065205fc38e82110ad60c4c354827d0c0e19ac3e8414d81b2062c0c488c1031e219404689090116237405f809d029604bc47a80b30b4e1754104882f106502fe0c5818901b223040c78865017e24240a6808b0bba23720a6c0d9031602fc48487d30276146c48581890a3e1d842ad88f505721b7409788c105be0634449818f10ca05fc4cb88e70c921f4413e86eb06261c0c3a680c102da009c01980fd11fe243c1b1884a817f062c06c87d30276146c48581890a3e1d842ad88f505721b7409788c105be0634449818f10ca05fc046899711ce19243e8827d0dd61c0c3da80c1017e009c019805511fe207c425839306aa0fda0a5c18b01b20a8c47a413b8316036447a87d305721b74097818911820b7c0c68893031e21940bf813b0cea02740958909011a150c4cb832f11ce19243e8412b8ce215dc18d818903161f4c06c88f50cea027436b862f107a1614194812b0bae02dc3378f0a8277062c06c88f505721b74097818911820b7c0c688930166169c2c2832902fe1ab440d8825104e1c9c3c7827104fa09d447387d111c2192404e85450d821f7431784cb09de19aa097c18b01b223d40c488c105be0634449818f10ca20f405985a70b0a05fc2b48563084610a42108761106624242e085b70b7a1f4c752812b0d5a209c3c7827104fa239c32287d0825706240c5867501c3174404e40d981b204ac097829901c104be0c7818901b204ec43880b303161b8436e883312be16f42df8951010e017c502412b831e062406c813b10e2081c10989271066174c0c7818901b204ec4388213106602cc0c5820b0e4a16fc3e98695030e0a7455340e18312036409d82b7113605fc0c583230afe03842ae8561098e132c268895912ae1f4416d8541013a1e3c18186711df6187435b40e18312036409d889b0166169c0c580e104e209f413a89350fa224ac324809d02221f4c7808efb0bde206c393812b0a7e256432587b682571b0431787b6822302cc2c283230afe18e430f8eeb0d6d03860c7818901b204ec43882b7113616140bf818b0b121bac3c78e8506261d941bb88270e6616ac4a780e1022204ac3c685210a3a1d84097860b12ad04ae06c813b0312063c43882b70166169c2ad85eb106604ac3e986ad030e17442e9870712a904ae0c7818901b204ec43882b70166169c0c585bf0e4a01740ed411182fe036415b8e8501c21bac1bb8703031e062409d88710166169c0c580bf00ba017c39287610b82185c41940e1831e062406c813b10e20adc05985a70316108c2148761106616f42d487d281b302cc194818f031205fc0c5831b031a21344a188a71102052c07081110fa21b7c268812b1dce205404e82ed0a8a05944df859b01b226cc2ea8981016e081c04586eb132e1dac3e681f3033a099206cc17f0312250c0c78881031a229c08887d10dbe1344070814b031602cc095884d1dce205404e82ed02ca26fc2a280d90b4e1084046814d041625c42df87d30a461f7441286ae829b1bac3c68703029a02fa095c18d114e04443e884d10dbe03840a5818f110206244a1817f025626fc109842902ca05840ae82e905ca043c4c0820d0f9904ae0c48943031606cc08887d10dbe038406c814b031e220405985a702fe062c095878f04f2209c4b8805d1476021c2de87d30a461aba095c18d114e04443e884d10dbe03640a5818f110206244a180b30b4e05fc0c5820b040e25c44c088f30b82174c3e989b1013a148c35784230a8a2bba088c585065219bc059884d1061038606c814b031e22040c688a70312250c05985a702fe062c187827104fa09d43e687d1130e192404e85450222187c31087d31372148c26586af01c2209402e805f0fba) (ReplayFast.packedGroup 6 0x2d429d867901b204fc0c4818d03160504445827d031e217c36f80b302fe00cc28988b90b7a170c461872504260ad43044033816602d4014813f028200c4170853b0cf203640c4818d0316222c26886df02fe1e2439384948063062c0c7818910be108c21488b90b7a230a014c0d90dbe02d4059818f031205fc0c5888f09a209f40308ee7006204f428b8869107e205404e853b027602d40c4818b016601847738031027a20fc40a809d0a76063c43485170c0e036444784d10dbe05fc01484230fba202c05c4029816a00c409e8189031602cc0308ee7107e205404e853b031e21a428b860701b2223c13e84d10dbe24ec01480330b821c9415f805d01cd00ce0c4818f10d205fc4a28429025500a60c4893b1272063c43484d10b0a1624013802b0052276405d839110060d2c7348469127d00c605980611dce02d4447818f0316218c0478033005600a447580310a26144427588ed13b205944784031816a06240c588b7031e218c44780b300c23b9c41d8815013a0bb429e860701b209f426886df02fe00c405d880b101a1f743c78423085223b447b85c10b7a3a9205dc4d1017318c475140318316063c43180b5111e023c01888cd031222dc05980611dce20ec40a809d05da14f406c84d10dbe169c0bf82130416081c05d88f711a6236c3c487dd0b7e1df4412891f0ea2030a047c189031602cc0308ee71076205404e80b5116e14f40c788630c0e0364447827d09a21b7c2d3817f011e038447b80b90616082c46985c10b7e23b4471891e8173062c0bf888f031e218c0c488b70a7a038447b82ed0172108c0a688b311d9038610984290171023e05980611dce02d427584e9083e2b72030c18b016a023c09e888f01c2144c28888f1025e02cc05a808f027a062c0c7886300c223dc214821301b2223c13e84d10b4e052c0ad812d0c8e1cc2097c18b025e23b20a5c18f0316218c2148213018208443fa8852825f063c0c588630b0a162401380331c9e23aa070c18f031602d4047813d10c6018447b853d01b2223c26886df025e02ca061c18b016a04f40c7886301b2223c13e8329065a009c015802903863a7437b819d0f9a1dd407d822d04a501860c7818b016a023c09e88630a7a0364447827d09a21b7c05985a7031205fc0b180e1119a052c2b687d70fba059c3d788250186234c105806111da16f40b0891f1d4a19cc3c6809d05d2174c46d40c382c6062c2d385bf123e1d440c888de80c3063c0c588630b0a1624105806101860f140138033067a0e44475416182c6169c0c585c10b7a3a94356891e829702d4047813d0316063c43180d9111e09f436f80b30312108c21088ed11de170446985d104160274176814b0299038605980b5027a058c0c7818b10c614f406c888f04fa134436f818902fe0584211842111da23bc2de891f02da19cc070416d827a062c0c7886302fe223c29e816302c2108c47685bd123e17047528031041e169c0a686ad02ba208438f812c82c7062c28a8513123e16f447641618062083c05cc0b90ada059c060414d831e062c43185a702fe158c21188ed0b8216f4752891f0f1e209c356408f8312063c43480b30316023c783820b040e1c9449285c11276108c2e9814c811f02d40c4818b116e145c0c7886901b2223c13e86df0166169c0bf808f013a052c0a684230852108449d8945127a17042de85d50e4a247c49282bf0d5a0bac543414d816a06240c5809d029614ec45b851701b2223c26886df0166169c2c28577065205fc191857f063606343ee88250bde247c35b859d1dd61a64301818301ee099c25c8e6282970c8c2bf86710d6e3be209dc033084e04ae34b856c811f02d40c4818b116e145c06c888f04fa134436f80b3025606240c788690b0a05fc2c4812f128a174444a85d3127a1e242b689250f661cd434b808f07f21f3c0138355071e24e2097c5a702fe17b2095c189016a223c06c80b30b4e157c2768539127a17444a28189031e21a413e84d10b0a162418286170fea1fdc2d586970cc624e206cc0b50b0a0ca40c480d9027a04fc4a3866f01b202d409f813d0312251c0598189107e20c206cc0b50b0a0ca406c86a70cdd04462598368821f00444f840d98312062c47c8141118902d605985850652062c06c883d016a1f4433780bf8fca19b205ac0b301b202fc0c5818f10ca02d410788cf040e2374186818911820634449831b09a2043c09680f701f61b0c473410f81b202fc45e87d30316063c432820b11ae02cc47a821310661704481851f08460c2c18881891182169c0bf872d0e3e15ac3ea86ad0a8604ac48440b982b6058c3a4812c816b062c0c78865041e233c10388dd0416235c194832d004e02e405a81c303ca07f451140bf8312062c06c88c1031a224c0c7886511ea02fc087815b0116023446e89090bba04bc18482b50566235c47081110fa2134409d812d00620644467413b8316036408781891182063c432808b11ba023448485dd11ea02740a6816305be1e14395412f8312062c06c80bf021e23040c788650116237404689090bba027436d814d02c6056c47a82df031a224c2c2832902fe04bc0a587d102761e0c3bf87270e3e1b04096862f099619ac30e890a8297134413e889e825f05340c580d9031223040c78865021e058c05f88f505be0634449883d0166))) (q (q (ReplayFast.packedGroup 6 0x2a8455d426d89e60a74400814504da08b23eac4871d851f4e6f88e068c3b0a7430e47d1803a1bea245c24d091502660f7815b1c0e02643ac47cf853a1f361268a008f6f1dd44fd47b59c1a16ca1f1c4f712850f6e1ed83e28f5f0ec43b04795894e1e823c7c15b03de02623c6c1e90fd51e2620487c08f0b12b420a87c08f070db44ba4781873227d40a346458c8a08ba2adc55b0691110e27984428eff13cc3bec6fb08871f0c3d684428ef712b43b5c4130f811c9e23287268ecb08c40a4844101ea04a408446178dee185a1a1caf10685157e00282108a231e8420b84ad0abd13be27784ff09f614423b0c01b13b11d163b587448ea319c414f809d00f208bc08289428e9b1e8420b81fd13be24642c5803f06cd1d260a38105045d1d0e39c81468e6b19ac5b847338c722dc2277c3af09de0eb2398c01516351cb617a8200842304ac108472b8b121c6471447278df6145e3e187990a2d047600287a103fa277c20b811d01551c9600d86fa86ef12741b44351893a0dda108c3510816084238fc96f02f11c762798dde8e0f352469b870387721a8a375c0d3190d1b8e06a8d3e8d1f035434746e181a6035463d46d981aa1a02361c1e913191b0624787e88bd317a470c46bf82160504117426d84da1dea357c76903e51aae14f81ce8d53034c65946a7853a29d2351c4f31c561a862328e808cc71194331469783b20732347c0d319111a060698cb88cf3155c0bc4675878627c2335c29d0c71199e0078b028cc70d7c1ac8e588c97056c085464983fa1a92323c2210bed19160a3873b0ee9190e14e844c8c732b6c0dc8a708c4700640118b2e8b5700642d546218b2a36fa30ec503039d185e3af88828c17007c37b4609853a349a2f7c59919c917b636b86a48bd737cc22445dd93321dba2eac2a11cb901fe062807e8383070411c81928ba7034c66145d1853a07322e1c1ad14da06aa2dfc0d3198116e60698c8a8b6f034c63b45b181a632322d5c023164916a60698b2e8afb034c6474575820237d22b6c77710310d1e011848f05b50bb61b8846505da0d1a105c4f3041515a62798de68acf123c4ce4563854629d22b0c01900462ca210cc2190161157e00280c51bb202942aec2fb02f1156e2d887928a8b15bc2bc84b687c70f8c0e445418a922b0a29fc0cf010d14f64b187c08a771e5c6fe8517948e0d1a28ac59718d5144e254836884e309c462f4511809e0a4c0e483fb075514361dc88c88a170ebc1d585470dfd13be203829289db0a2c33744eb8512136471844e98316063c03f44cb829205121e2c2cf059a0f1419082cf059a033c03f44c780461bda262c69d0cf90a5614a8c50893737cc222449581be0212244c3db0196020a0a9c3e302a60212234c29d0eee1bec083822e889b27fc116442386e227621fccc5508ca313a1fbc25d07ab07ec0d743cb85fa195a1e2c085086e01fa149c3cb05250f062038e74870306bc24481aa86ef0e041b44363875e3ba4371432f84ae25dc0d643138d8e1a42188c4010be238ca187c18d031603b2186c5290d650c2e628859518d50c1e0a98484860b13cc14e8dfe860713cc1cc42ed8f2a37ec70042e98f861e642228357068d0b86292852d07590b6e37d87c30fd10ae6635859718550ade02783fd07960eaa15ac12900710ace24d845a853313cc6f442958b3230aa149c3d503910a06283802884f30a8427a8dfe84eb13641b2427188ca31a2129c409046b0eac108ca85075d083e011848f139d08360a481d10109082e7598446841306e43474185830a39ea0edc04f1ded06ce0dc8aea830f0cd455641838e3237b20bec37912e505b654e83aa82cf06143f0416585023afa0b1c3cf1dad05862418e7c829b035c746414b809e3b7a09fc5a50d4504ee2ff8e1a825f17fc36c412d8a461e02095c0511d91039e17f817c81c313842d640d9866a2b3a061c43d0ae902ee299857c81730b5429786b8816b0cdc2c940b386320c9c131409d8a1a15bc285408f83ee06ba030c261035d017610a8200806707940cb4031842e0bd475040298312062c05985a7016a00a409f81410066027403080310ab6157c29c88bb00ba231c15c86ad10460ddc0c5818f0312217c2e88617118501760c4818b0066027405a8029028204fc05988390d560c8c2bf805c80c306240c5813f028220e4191857f0ce20c1c02ec8150d6d00c601482990312062c06c80b5005204fc0c68141111613440c7885f0dbe02cc2d3805d0fee018439282b5041600c42b185150a26231c45c85bd0bd6230a018c8270b4e06240bf818b0ada1ab401888c680c3062c0c7818910be05fc030856d084610a445c85c1118501860c4818b011d017606c80b5005204fc0c4818d03160504445827d031e217c36f80b302fe0184392805d011f145428988c70b8622e202ec18b031202d4014814102fe036436f813f031e217c0c6888b04fa018439284d10166169c02e88c70b7e17b44614061856a082c3c7405d81b202d4014813f031206340c58141111609f4268818f10be1b7c05985a702fe0ae4356878f104a084c10587dd11861c9421185c1117100ce06c80b5005204fc0c4818d03160504445827d09a2063c42f86df0166169c0bf86790a760b8401988c70a2a0ae43568825104e1f743c784230852082c45c88c30b821c92019c02905c2) (ReplayFast.packedGroup 6 0x13cc3508e5f13721f0c06e8777114e03ec11741678c5e2dd458384f312ea00cc76280e101b6270445384d102cd047600486810b2617e413e80f700120014285811d0abe0a743e6874908ca205428b4749909633f22afc29d0f9a03dc4ba877f0fae0db400d855f185e14443d08bc7090e0eec4b5411d8e920a743e68871023a2ce23a4c29d0f9a25d415487d706da157c5a044898012164c2ff848904fa03dc1258009000a0a7403c87490022142c3bd809d1096231c6db8bf909ea144445e474984fa03dc00480050a160a743e6824b109614f467d44898012164c2fc85ff04fa03dc002850b04961d240078b8d16e61a842448dfd049a1eda3a4c29d049623143e68b3f055233ea340c6810b36003c00888cd04fa03dc00480050a16168404e85a100f2092c4258749118f0a7427988c70ef603dc5e28511113630b2466c27d01ee092c00480050a1616845b98b9109120a84463c24d045e1ddc22146818b461a02462c8c30e7637f437b801511262e42340c59b0d011f3601087cc8f9f00843e748c38eea1d7c30e48c1854213d42e9468184fa1a043a448bd81ee316c44dc1771d611d261258dae8d0313cc3be84f308861cf43bb829d1061174e00a8a090de63ad42dfc7371bd61d22154c4f3055114f640a844289131f5c59f4083800a0794019803f0105054e0a984e903910c1644d8ef483af0eec0eb42e789e21df2154c0151d6a2824243853c852f0a7c500427d852e1a0212ac9c1057e09f412a429781a60aa4008800f001216fc2c985f9052e22f40088bb70ba63b142328278852f00242c985f90bfe092c6658bb919922ccc2328ec506a208c414b8305196d0a5e0028ad503ca122417383d7052e021245ec24b198122ee278829f15750aa606982a9197122ce00487d18bfe3932154c2a90012001440985bf0b2617e42858cc709ea174c2328e9f1dea1ef43e183ed0f4e1f4420b839b18391e0e3c1855e8b7f163412580091bee16fa458c3bb1bc516de00e829f0fa50aa606982a918f9157e2328e030d410aa640986d90496034c6608cc700121aa42cf855f016e16da140c31b0afe0c8c15482808b6f174c2db884b08ca2cac74f80131d651aa63eb86a8913f13cc680489b89e20fb44eb48958546381a449c4f505463b0c447c103028d222e20587c08ea3006c0ad87510de5222627a82a10e87006c0ad87430de5220e2d18cf89067034c648482f80221bda413c0d319891d46394810a864b14c419246e391123092125c6e3087e092c136c26d0ea120960698c7c8ea3002400280d310651cae0698b2a8b6f034c61045a980261f821a1c57b0ae610cc28383a884db0cf4395424b8dc609b441284f30e3a1e8c3c883b90f5237ec1a184610fc61c0c2db884b0ea225d41b68989049616a22dbc6e304da20943a8871d0f521eb46f586fd111216da412c7510d51205637e881484f308c413c47518ea2209c42583b909e61c0c38e88250f461ea43c887e31bf60d0c230897504961f5c5a74827877213cc381871d0f461ea43d687910fc637ac6fd86fd068611844ba824b1112336a3a8c7511a6e212c08ec11d1096209c5b847e18de61bdc41747518012334c14e87511a0221d47458cfd19fe119424dc491093627da3a8c29d087e1f8427a8cfd1c1607442e8875f0eba1cec6fe8deb028e3b0c0ac8750904f003c4134881855200a2425c7190429047600d8015023a2c5a41dc5a11d3109b6371826d087e20ea3f0c4650fc120ee004800501a60674419c4090b46094c3e0859306360cb42bb85850256080425c864d0bcd142e20485a304a61f042c9850b0aee161471b45af87da0dd2136c5af0dc61aa41dc87030e3a25d40eb87a30f520db423187910e7237ac6fd83450fd2004424387c107da09b42dc481b9d3e1f663de881b0f851db62fc862a8e0f105c62e45af8dc61db42d783b90e3a25d40eb87a30f521eb423087e31bd61bf4444870704970904705819903a216d434d862b0c5a17e412545af8fb211942d787e11a791f6669b87b9849a0a743e281d11c1636c23b6c6e300121db41dc883b0e061c740eb80110f52118c2cb87391bd637ec3f484870f820fb413688751d1635523b6c009106616bc74585971a7516be232824d053a1edc11787c50f2e37f43b681d1088a1f640cd848704620da43dc836d0b5d20ce33888328dc71b6442580d50dc620f641e8871801e213600a88269097212c06a884c9097035442586d890cb13dc1cc484b804203dc371884b049a00440078c0116f60a742cb80991b7e144462f486386ea105c62b48538b2e36fa426c00515a2094a425c50d1b5120fe1e1870e817302e4313483d95a2340c10a8b7a90770084286421593c62b6c0dc8e25035a066410a82f504fe02c241cccd7023a30e2229c4530b2520ce6d888751b6920c60a38101045d00d613f8034905f37ac3af8888904f2824379875b1479209600780150a191cae002825308121caa411c41703fa38cc4ef4821847e066a312c62b0c4a0a2e145861889df1694277481f80261bea3c6c78d035d094e2d1825290371d6c40ac7771111204e0048e8a90171a6c405480d8b4a289a405c2310c55200e0e88e0a8fef047458c47f581a6035465247eb803a19d23f0c4f50d3a0a8c40947dd89661e8230bc01d0c2d1f5e14e84f311fa121c3e083ed1002)) (q (ReplayFast.packedGroup 6 0x6c3798deb0e5211840ad8764904b0144129410189ea1d040808eb4902b006c3bf480b9a322224617456787e2159a108c21118e51fde14e877282170934011848f0de63ad408587cc8f7331d44608b1e8ecb1d0c0a1876504591d260f4824314151bae02782528ca330442cb8bc68ba71f64350448b9c6215e40ab44698042122a123c349048e11a43cc45b18812111c22284e7090e15f61b58ed884ab20c431f4211854213d42e98b1c82bf0ce43ff414180a20842041c651010609540a0815f0dd61c0c3a4857c8107020c12a814102be165400485b10fa220ca328c7b90105038e00280e28107020c0a082550ca11ee6004815f0b4a394c12a81410b2a20ca328c0d31909118e2ca8c0a84ab09542ca814102be0024745882684ab05040af808308c6209441680830282118c412815f04aa205404887d90f721a8432887f684ab020c0a0815f0012001441c880b1d32212c12a87f70f861e64232844709ce0eb41d88349001e034c5934839810605042318597104920b62d2859d102a02443dc482581a632b240ac0d31945202e0698c788fef034c65547b981a632a2231c0091d16057a0a0c15f0b421fdc3dc846508c6057c004880a82171ca40a0810a901716542c985fb1b9d17762ee89f68f73202c00787b90cf6118c7008dfd11861ee623187b90fee16542cc8cdc9017083c23147b988c638043e1877702be002414e89f7045e09347298d0e88c71ee4231449b853a126a3dcc15f01061ee440584650e92366a405c29d093636723fbc15f0f73002472947b78eb637ac442472b8b2a320236dc199033606dc0ee46d984ba07e40d7467b90962d322dcc6db0dba19ea15fc4f10772378a124c84b1715057e124815f0f6d09260af8249001e0afc2dc884b16a516e614e82bf0492003c0af863917150afe15f815f0b323442124c15f1a9a0afc011815f02ce09243e78d10857f057c0418d9e8493166466f415f857e09242dc82a309ea123c0118ec30f7a1cdc3fd81450cfa148c2ca815e84930afc36c82490f72003c39547bf8b4602da395c84b0e55092612482be8f731ee446146d9857e092436c88248f7337f437b835f1d851b662cc82be84930a8427a848f0046112475c8eb50f7a091412480110e6e1d6c3fd8145039e026c33e82050f7d18fe00886fa857f0afc231c0831a590afe04182a30f72067446182bf01a6329a15fc4f51bfa111c2318ec30e76051c0a2889302b60574082882f0f561f1410282bf03e61d140a7463b8c7e18ec36c822e8f7320540698083054613d43dc8c791c16074404d87c50ebe1d741278dfd195a1fdc22347b989ea020c00487b9100633cc70587e50bf2074467785931016026a401c24d10061f1240ac0831b36119440d480b8b461d7c6748de10e391fde23085f91bd61de4116880b0cf91ee61288ece8bb317640d746c58f7a1f0c39b888f0df5057e27a82a31d8639743a387bd0f8605740af87370eb61bec3628145039a004441682bf1c26053a3a6c59b0b95125627a8d9087b7165466e4083887e020a1a8c1e51c150c16232830481c70f5c0f284951d89033e11180ce8107026440a87f7013225d407187b90e9a004441c8a99169a2f4c0418d4b06a21dec1ed4839892225ac1d880828e9b110c37d8725004220e2188c4170f42277c0fe874d06ce13541888390907b07a43b1483b88760e4240ac0051532094c69b4083969a020c5e947f7813216e23dcc0990496351a36cc56d0cfd157e3138a370abd047626488c2813302642cb86d9023a20f204cc11d013236fa36cc11d0db11ede0698cc68eff124412886f31d6a1ca46f5810b028227da3a4c0091075040608085d48d532de43a68c5c8d030a7c00d89ff13ed19460048ad68c3b37f4461426d8d6218aa08ec26d0239157e26e866c84ab1ddc37e861c823b047404c82550913165c6d94255823a095412682a8823b04742448cf889a30eec5e1448984aa047404c8489049613444ba84f3053a21c45a1855f1a2e1e0c35180110762020c5e4455f8482382c76281d111622f22268cd1509130944154c4f3053a20044bd8df484fb005c007877c84ab026408e88270b2e209208ec6a910961f5c4388b7081c7003c15440df80261dfa06dc29f0f99026613e80f70012001428580988167003c49b4099813236a413e8099023a0044244800f1166134414e855f00f2027405983511b8213dc60081e51d8a25c406f80db01c613b447a88a704aa26e22afc2411c163b140e88bc1049a1f12059c8b300f20a7407b8b3b17062c0412684f703ca00cc4c787e70166070a288c15b028d1346002884b17062c045b784f703ca3b1446180df1bc227cc04244898132092c6dd42798eee20c20b3c6f71185047608e88b3013a01e414e809904fa03dc00487cd109a059c59d8d0919ee13dc6fb877b04f2226c614427981ee14443d08bc10ca20eec4c788c902021e020b3c27d109a0264461884b0dee006c3fb411d8132092c13e829d0f9a21345be884b1a0903762798e2c8133002413e80f7000a142c08e800f0022002434085930bfe01e414e84890bf209f404e816709a2119406e884b0abe09e4126809918b109e66808bbf04f23b122afc0f70a222fda268c4d10f721d22268c77b06a200a44ba8c0907b6020a0b3c0090b2617fc03c829d0bf2059c5b880dd88ca) (ReplayFast.packedGroup 6 0x1cd2155c5770afe1424155439d803a006c52e43138bfe0c4a01ec33d064616242bf831b00ee0f9c01e839d0e5100f601e8323065a01dc0f385bb0afe162419e83e703a20ec4194818f03120c6c1d0800501060ebc05284550a022864527870f143911562bb857f01aa141a1d0c57f0b120cf403b83e706720c8c18d800b07461ca201ec077076200f2025c18f031a011201ec03d067a16140c78589031a09041878045010603543998386807b0cf42c2818f031615fc0c683a10096035402184850079012e0c7818b031a0c3c077819108c2272402543a18e321e641d0808301a6035453e8a3114ce008431f43a1831e0634187819100850aae155802885bb16140c5857f031a0c3c0778241090901de03b81e507420b74005808315a10e8603b833d03ca3b541d082dd001611542c9476f94360dc455e43a186460c6c1d085a511011d960fe80a288470064211473d8aee15fc39a8e7f0aee15fc282473586460c6c394473381322a5222ac32306361154394c2a500511c7e38e898b1dba072238ec47b0902072209bc13701e11c1e14786f5843a070a276c0d901c213b40cc422989ba08a2362c08f035e0bec058421f837e087c02546198cda186426e845a8d83136426f845a8d7f088c06846a9832218aa348c319062e10e4336866f0fca17da33cc04f0a11048e17b812302ed12560398e6e887b10f424a8d86887b13cc27b8d9684330bd410c4227887a089a334c21d157d087e10f81968b8b013c6fc428385061712325c1f512a518e60fd8e148bab1ed40e545c982621bd2298c0ed01e214c40ab45c589b21fb22dfc5bf09e613d46b645bf9aea13dc6b345758aea342427b8cf68aeb13d444f436385c20d8a297c4bb097213541b34517814619e40534227844e0332285c5fd08b9126e2708668888b104c4cd42d58b92171416a852f0d6d0d8e26983628627168418943f98a4a134c2a381c886870d0c73e43a9845218a21a3c3bb07310d0e30d82c108b90c7673e834f09a6273215bc3d1069d06961208198832b07bc30b81a503a206c40ca42b5885a0d0a154c339101906ce19381b2830f061c30d427581aa0c720b1c59f02c5083e2d182b68217138c13a41018216041c080848f041e003c47e8734841f042c08381010046020c1a3829d041e1bbc23084650e1636c412081990e6603c40d883710569042e0858011020e04042cc8cf917861b043de87c30f4e1ddc38e8d0b14063b12085c10702020d1c0858cf8820f041c19c808305520044007800b009e0a741d442a98202041c011848f0dde131c75a82330ebe1dd435f82430f19041e19c86c50202166414e804f00a22f0c61580110e52083a080c10705521f5c1fc8101001e1cd21fcc107066e040404182a90016003c00880f7087e0cf40af804f0cd62bd40ad84090f120d9c714848709aa15cc21c85d50972386458543a98c722c0a188c27100a50c0e19b8dd685530c0c08383370202020c1548dd71c7e30ac027815b062233e2154c303020e0cdc041824d0016013c026829d045e1dbc154878f18b10c0e083833702020044000808300162f0c126829d045e1dbc11982a917ee1e2402884870c962e9216dc0c5009a1e8420b80a51bb2154c2ae41078202003c08382db060619ac5b14311853a13cc188430389e607c43ec8de1088e0d0418143118f020d0472f42db820e3624676829d10061f643508d9a84230ce470e414183de1eaa083c1010022020c19c8ec117dd04060a08211020e1f5c0804271904624641888103844a1902080c101020636cc40a8c588207041c08182479046264c3204101866e3a2c08042158bfe0cdc7264103867a0c42080c44500f210fc04e80f702063174080877b02ed040e0838079087e027407b87850db205e4080833d0d521c1c01383671c5210e4411410189ea0a840808943020604145004107820e1f3c67c4211820e05046c441438d621a42083c29d09e6041c16d86f10b7e1bca083c4f30286051c39b87710f7a08bc08387e88287040c2ba41418a1608440a18445067a10fc04180f702820ce4123827109221dfc0808015042a16941d4421594b2085459043a99d3231b2138c3390b463a6442587b8848f0cf421f808301ee0504123843f04e2126a123c083067a10fc07b814118e211942d1824682830ce40a080510816222c2d2859f06ce13541a184b90ade151c6eb83eb0751050e10883f90112006c444877f1b4e169414e872902850fe6041815f18a1084628583f90422111639284450a2d08462d182110e0b0ce405b42118106057c19c824708ca295472982150421091e14e8517048e1cf43bb86fb076220c42738409074d1b16041800a8b6310241b34445853a1ca21fcc5a30b621b1419c843f053a050c39483f882871bcc6f5829d045e090c378875b0df61f0c28589f1088e11141d884e7020a1f2c1d3814307da06bc0f48705038e01a45cf46c58a16006c00a8a4d042a2c522d8c5a30a161b6407b805103fa104438f80aa87f302dc1fc450b8a161f3c36286e30b6212441288751057116c63718c310e4a0a743e187290b611b8e09588248d8b1f3c676450b8f9e1b1419c8e1d01ee10fc28585a3016e202c23285b10f7a1f0c3ad87770e4a1b8a285c33900a2142a362c7cf053a0ce470e85a3016e33d467884f5020211943628e9e8e53))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac0168a1b005220cc0c68029031e01f40b585850aee12dc01e816b0aee0634014818f00fa161425b871900b20ca418d826301fe0d5c55e402d8052063c0c68a0f106601f4025402b83120634017802b005a225a025c31b06520c8c1968a1d00b205ac2c28577096e28bc247804a80b7025402d802900b20ca4191832d063620cc50e84910f96290202dc0290b0a1624006805b069603e407d838f10661c6454083730f962b1207dc487005201642c28329031e062c0c6807d106603d450c824109220a043378823144103e6014816b06520c6c133806590661f2a02dc18f0312062c032885f00b622e2032c18f0312019402b886c812b28d401e800d005205ac2c28577012a20cc25b40958052063c0c6807d1435012e02c816b0652063c0c4831b031a21bc44c802b141e1c64515826314520934499403d831e06240c5886f00ae22fa014c0f9005203ec1eb803d02562aac51a8a510022025409f836d009504fe02c8aab0f5e00a204acaab00b203e401e812b14a2006c01480fb07ae28d400886f11c42056c2c285890722286c05788ad012903ee55580f90afe162401483eb009e20b201ec0f900522aac01e85890afe03ec14383ea81f72af407c802907ae2aac07d8011146903ee02c802300522aac1d889d915561dbc2c48585070e012a07cc57f0b1200a41f38aab0e7a00f41ce83e51c9a0aaa03bc0d502bd00a601487350eca0c8c18d87b500b200a407c8a4b02b605ac194818906362a3c07d800d142a1c6453c8263049a01dc49840fb805203e414e881481f305fc39a406986760eba014c73500d21094014801106520c8c196831b038e03e416e402980b20c8c18d873501f6006c3788737027e0a9401484e70a220b7414e8802827f0aa403440fb80d21cd402c80fb00a210945278107149103ee0348735027e03ec0bf8a4e81f71cd403485a50756102439a805901f6123c0bf8a4c81f71cd403485a5075a139c02c82451d6a005407d8719142d09160118eb483a713dc3a1417f80a2385a07dc0590042008c53d40f98106287203bc18f0316019402d886080d313a4406828106760c8c18d82a7055601a40e38a43053e00a42dd81cf03d21c840f8406985560164274880d0afe0c8c03b86b706360a9c01484e700d22acc55b829d07421314557859f061e172c11881d10fed01a6155805906460c6c153802909ce0044034829d0e86057c52a406985560a04191831b054e004402c802909ce0a743a1806902be2962034c01100b200a43e684e7031a09e407d83a10e861b7434f81d30cfe05fc39d882f028a051c07c8069114105fe02c817f0ebe1dd40e78e7905d609141da44e986460c6c153802909ce01640c78189151e2a9c15584e9054600443a18a4900a204ac5488023105e1d7c09281ce901b0354140407780ee0a02401c80d151d1e3e5508e788ecb071c516472189ce01640c781890e7614447658a228b77016401484e70ebe1cec28887ff144503ee02c802909ce063404d87c50ebe1d7439d8deb028e20c407d81050dee228445283410896228a274c2ab151e209451543a1902e206439d86fd0eee05140e6883100c7018c37b42798cfa205c40c873b04f220ba03bc2ab0bfa0cec44840598e6a0e840b580770762016453789dd02d60164537878f074305ac02c8a6f074217f42fd8280874305ac1d08a2500ee29841e18ddb14d50e8603b83b1038f013c769407782d6071c53285a302d601dc51283a1148a16ec38781c714ca0ce402c8a6f0e4202dc27445bb82d6071c532833900ee28940ec8a6b02d601645378ad71d7a0a02274c16b1da229ca1d0c16b038e29940c7818900a21d940b581c714ca04ac2dd439d800e13a20e3c3930e6901660b58059144a01de03b804f0e6901de0b5818f031601dc40f8a6080b305ac1ce8a6500aa071c118818f03160c8c2c4857f0636063452f82a507420a743fb80d5100608b40778a6107ce1dd423083bb10fe1e5c02c8348873b05ac1ce829b14890e7641481c7046205ac52f864302d6004c1ce482982d6063c0c68828906703544014829802200344148a60904b013c03b41c7838e181c412482d807a13a2413c36d1cf9207e13d8734838f05ac0c583230636063407a830f08c211dc0028a6714be066c0e88827038e1ed422341c782d6063c0c487bd0f861d6c37d881f148a028c0f4829d038d207e0b5881f073b1c841ce482782d606340c580f508ee209c512818f001a20a6509872100fa16ee2dd8a5c904f063c0c5827b074120962c2818b0afe063407a848501aa0c3a411c5ff0cb120560b58a4b0e862982017c18f03120634435802f10b1115622a8a888e671ccc01b480d81062a52405c0171d69020600686f680ef063c0c584e900ee02020b5c16b15311096191831b0a021ca20b5c80b084a05ac55e480b884a035c0c4818d024212ac2ca8ae49007062c0c6847701dd1fb61e7834e8f970a0410883a08f1f1e3c140442595a2062c0c680d301de0c3c23082310312063408f81210486121c21247b980263ad23dac4e70e511e3e45585a507410a062bb828081ff06240c680ff113a225c08288a881ff03fc4ca80fd125d03fe07f80fb12991e36247849315b11cd615585a110520e821cac3951d691cce38586ee8b7716645314455849a2a8a1d7c6031c990e862bb857f0a0a) (ReplayFast.packedGroup 6 0x145a386c3370132002a017c02f0d7e10ec1a74081803202022d6c0fd0c3515760988044814f02942ae80a68a470cec3008df682931c343c8806d0692052477040bf851e02fc2d6451f8a0e0e9a28dc51f0a46146c28e89048a47147c480852313b5147e28c851f0a422432430c40d04351e363c68b5a90bf15cc2c084b690bb0f1c04a426d8bf609b20a1c5fb0b3a050a42dc3a703ba1f021fdc3fb13451c1e1208e0b034a1c1c31448598942213623880948f6b1a743da48398b1a18a2419c42d087602921ffc3ff075520c623b8e7c905f180c157482d8262047a414c04f06850b7620982dc904f14b404a48238466042240ac24d1415177600780110bba2c0a3c3c4b30f1117762ee89930e931d240d7876f83f61ec23a4c25d0f611776007876f0bba1e1c007801116f62c0c5b3804f0c0f2dc43eb8b4c8bbb208c3038787001e0cf40008667009a1d2458d8b4d053a209c5c4876f16ce205424384a9165609440ad85dc904f06d40db86010f622096369825d13551d260078b4d035a1d240d54823801e2e1c3338241039208ec3c380051c1601cc31c8e34903f0014705824108f201cc0794815809e001457085790ae211bc3ef480382b63992047c08f00f51e1e4018787001e04045a647878f0e003c59547879006020c71f87870c0e199c007800b0b2220545c4859516cd205671e806104c226ac04782fd0f6120360fc8e148f6338f43d84803801e200c06a8b7a9007200c19d800a8f6b056c4a4472f87321cbc26247878f0e1ed4401c00f16f51ed63da82410cce382c0f281c90106002c3f8c58f0f9707ec35282f9035d1ed60078b868f6307243d7c23d00f51e360418b7a8f0f0cec70f477f853e1dca333c0110ccd1dbe2ca8b888ecb264c03d475186723b0239eccbd1962024465d47358b021ec20a5c7c11346052a394c54d15691c861b0844107351c7e253845f08b7116c3e08eed0a9214947498094838b013c0e2471d8a9210ac04a47198a9e094a380c315064208022dac3c303b216d2375c24b06051b6e14d85748b8b0ce42e246c58c02117422d84f909320252159c46f05651ade0ad848f1cb91a7e1e1897e8cff085c100831703850e8620b83a1018638ca315c25904ba05b22fac2411c1617e405d862a86671b1c2d08e19043617d421a421f86ce1f041bd84af012903fe14681c2819b0f3c64b40c7815e0efc199407d86ce0da421580fe80e30d2c098807d043e10dc03880cd048a12bc063466d8f8e14d419a800b033601d433641718a6a03ba063c131054e01140b880c7048919de168819a8cdb0b3c0ab45bb86d20a9c09081330721162e1308061156a049a024c1310092010c21d83868b13178c25f85de8ab7139c2ad45858b0a32d42548d8e8b0b129c2558ca28aff2b1c07745778f823bb405845598a0211722a0c00d0de5109617f842489df1b1c2d085e085bf1b7416f8a8a89d30df41b344bf85fa1b5a251c3190dad0f06238861a846f10244d1847108d60f0404a40c1897e08dc060448d851e01ea22ac5fd08f21e72214c0d31bad10962ac8178880314b41fcc433012900be21b802e818310a406043e788c2209a1f2c0e10eda19b21ebc6010946117a1dac66f0386087470542c5858a0bc403d43af9bd637ec3bc822d088e183433e43a1882e162c3d0439d9c6606ba1cbc1ab035a06640cb836385ea00d21abc09509421daa0a5ce0503ba052a1a1c5a3065b0f4407d43298cfe073c35e81e909990c8e34c8574863b15442ef431b93a62d32187c54f0aa2179a176cc791902123463d42eb848a39f216ec401012905ee2cc8cac8247048c0bd42218442178a163c29d0546354a160c2a3053a2f62060c21301810abe06a847700510ab63e08eed0a920252155c005026203b403982d30a610aa6028804f174d0a9e0698131024106f60dd81bd00f50a6e2ff85a10e010a4e2a7834f0856094a143c45b0a82117a140c4d3096900a6014845a84f700140534279885a10e470c402980520d0a01ac02900690866014821884a700a418e424580521c7211ac0290e3d0896014836283bb00a41fc41db80521b120e4c0290db5071e0148234838b00a4277418f80520a4a0c6c0290dd5062e0148252831300a454241878052076a0bec0291c8d05b601481dc82d700a4738413f80520b02095c029030d041601482c681ff00a415740fd805205f207dc02902d903e601482ac816300a475440958052072203dc02901610196232855a80b7003c1764059879e186a02bc4f112d1012e0288676805f01ec778402d83be08940cb402b8df61e6c1b040298e6a0a6c016802914a200bc2ca8059003600ac4198ab90efe2a42017c05914a2056c014818b031e1cd413d802f0b0a05ac2bb802d097a00ac0c48ac5148220cc3c6875110de02bc510871908a900f61f88396805b0c8c18d872900520cd42bb857f005a00f42848a270a0900f601e857702d61614017850109721e2201ec02d063600bc01483350aee162419682810dae10242ef87c10bee11446fb402d8b4615dc2bf81c4805700ac0c7818b103e00a2015c02b146a00a402c816b0b0a15dc194818f0312062c18d818d106600bc13384b9005900be0328028805b00b401780fd0f0e015c42d402f831e062c472805710f500b602c818f0312062c0c681050fe2015c42e402b80b6)) (q (ReplayFast.packedGroup 6 0xe9c02784fd09f20d9c3c484d5094e017c0c0c4390b11018e0318788827f071410d406388120d9c2508497031e129c07b86e30b46102437283b1006a1efc219813f019e0fac28585350a66018c085c2a30c11018e0318be9030235fa031c0790216311c6be8be31a4a006c0ad825113ee22dc3e280630ee9042e08581811739042e03c810b03030764084410b8f6a2f92084c1cd0eae1f8c10d84bf1011033601a87bf08121b8c066810b03023b6402783670f1210cc24380fd188635d41f58bdf02b6006c15185350a5a07640e687590466042409480ee81fb03f42a88860838b12fc36b85e3063210d20c4c29f1111060620481890217033401a84090b461b8c1d583a7009e139c0858c431aea2f7c0ad82a303b2390a085c4090b460e9c01a87890a8e147c292861a819b00d420485a30dc637146b88c611c8a300c06683a709d2139c5be800d0579033620485a31ae20fec10d83670f12154407e40b5819a32ea02fc09507d6151c1d3405d9c46223201ac7bf0812042c37185a307560d9c1d384fb09fe1e2426a80950872177c36685e3016a0de428082790972295c34583390d0a00d42e6805d04020c9c101804f0e0220ac1bf867f0516121c447836d09ce08c43388265023e03a428d8e9900be0c240c081c519c6341459d8c290022004c38e41c5838a309c31e8b36830306040e2826f001a2d7c1398b4684df09bc139880b168d09ce2f587a484df202c5af41c580222bca0c0cd6f0b2e370c6328b8103b220fa02fc65100be07646898d4f1baa093c637405f838a1c8c0c0805f0ea5060643b886710e621e41398180838b234c46888af11b2232c137818080bb07dc19787ae806b00d402e410b8ea2042a0b8cd730b2e338a085c1c5021602d42048789069613ac0b8857e838b042c20483670f8212bc24f843301fa0e42085c0b50812168c0c683670f12062426a843306fa0d2c26b810b012a0f4c29a833302af03bc09884b8821715bc21d830f0aa215fc1f585f30b7a1a5414482c4816b10240ab831506420c7c0e280f101e6042c16482d702aa02d41b381890866220434a428386ce1f0425783f8816b102408585a30dc60e9c27f83670f12025421c837f04f2178c2ef8e310506080434380b50359071620485a306722ac40e283670f120d2c28083a710b614941bc8e5a86970d9c1a5857c82af055c20485a306ce197c1fd834b10b5197e0ab8409156207143c485a3067215f428083a70a4a396a31ec00d0f7115f61b38ab108660624067852d094215441f581430909055e20485a301e203cc08581c502ae20ac29a83a6863b10242d1831d0a9615f2110ce970442079a1e2c00500f60f140e440c18ebe1d5c38887e300d603042d9463b836a06dc03d4615836a06dc0e4823f00f5184e278829f0c760a7c27887550c7a1d1a174c6630df60ba205ac1fd0d12152c06981a70b2602d419d8729023e197c093460f8eb6072a246c21d091915ae0cb819903a208c43bf42e185c2136c04a44b78aee1952127c24f02830a740a044998af215fa1d2c58715961f02184cbc30b2e302a024c2b300910af6151874284ef0e941d98ea70f1639cc2b582bd0cca0c2413b86ad0c290af6309860f057a1ab21d2c6dd0dbe183a198c6f10df61e9c192c79914fd00ee01d811e8447135425b41bd8632088a0c3c1bd0355052e00283d11c0a0adc0a58331021a3a4c1bc840b080e0c9404a414b830e0e940a5440f800a381415b8e4505c2136c207809488db11b424c8456913f0764387489b86f6125c1b44517881a0252111c2230a2d226644d80211131226e44d8c17002e2c3244dc01d0036226a44ec37b06ed05de37281770aae1f02398c73118410a361468ae69137004c59148998036005458743df87be0d3244bc0170df518ae31581ac906725f473c47bf800a062a07ac7c701e91d360748239027239f23a2c4f901291c761e189d88e3312cc1ba82a70262155c091411985ee046235bc09f14b51a462a788d485bf0984093426b84d60df44fe871906cd06060c082de875311f41d44675802219d2211c00f08450ed614783b4886f10dc0cd468d86721efa09bc239026d15662708690830727540c140e38672038a26bc6030ab10ace06a82b2888b0bbc54d443b8b421112200c5270e39033e26d8400807f10ec01f80ce886f186c346874c825b1f0c00c812d0df5057600280ab014a057421b8aa487b7217c0ee43438cba195c2a2885f0aa6081626b809482bb00144198aa8825b00340ae87d90b321ef4004812d19be3a2c1ed412d891e1fec3ad8737025905763de800d0f4e18744c98083000a348c5e983430f6234dc0fd84f3073606bc1f683f105ee02ac61c412d8ec60a8c04d84f50d6e397410281450cfa05740f987450259224e14e8e08912310bc2f3488f89aa10ec04a4889849a050218ec54f0639127624e809489271b1c2974437886e0d3a176c2ed092633cc2478d06892712442498cea82f705ec64048818d960252152c2f10e020a92136c24104d90d96253836490ff151c25e85790a111c8637d879b0f5a1c84174487b84ba096403d45018b4a14041d34583879e1fb426d861a82c70f3c2c1816310d921c638c836890df180422f486d8c360d3c216824481c7013c071800a80cb0eec032486b848203ca430c5730b4621823c8c04d018a) (ReplayFast.packedGroup 6 0xb5e2d183a705ab0ff428b42cd88721fb2058c42d01610b262cf82d4858b0d3c30d884b09b60e3a161c58d0bc50b0630084b6857b11ac1bd834c85130a2423b80d50a4e152474d42a9853a0a8c699428b859a079a144c4770507035422c427988ea17f422b427388660e1a137c4d31099093e0a58750846f17f4312853313b9088604a838f044108ce1ec834e844311c41ef420388e2262a0f6c379069a10ac4d141c5895a12720c6c4cb01e5062e1c180948303029c0688aa5063207b20abc3cd10b903f615187631c721442066c5470a9e0e9a05fc05107fd02d62e784ab08c2156c437405f8f5a0c9202ec601055d016607a819a806b168c204803500ba0d9c3c387c1095e033421c80590c82128c10d405980ba1e1c3df84090f82127c2578367019a10e404a85a307a60e9c295885b00b2201c1c8405d831a017401a84090b46017c05a8789090e03f405f8d7a81fb10243c483670b460e9c1e780fc816b139c02f805d006a10242d186e30f12121c0c0812902ae13a405a8449189a32843dd815b0036208a0abc1570f11060602e843f006a1efc2a385070a561494077415780ba10fc01a85470a0e15ec2bc840906ce0e4401a805d087e151c28385250255040e3278ac0819f165c62540638022003c57a405f881200d42d1805d0f12121c02f8063017f13d405a406380222ee40808bd880bf017420480350b460cf43c4836706da121c37180bf09ce13d41d383b1100a018c08184090b46017421f878906ce139c1d3843309aa0ce405b80cd097215bc02f85c11c1502fe20480350b4601743c484870dc602d405f806380c6308a05fc33d0812168c05f83a706ce1e2421984d5019d040e3b08cca819f017401a839110963ad400d801d190502fe02e843f006a02fc28385470f1102fe02e843f006a10242d183390ade0d9c3c4836d0a5e2bcc05b8ccb0202355a05ac2a31d861d1c3de86bd0eb620f42f34063820230f202ec40900ba3b640278063016a02fc0088c00817f10242d1805d074e3b641b384330f12013c031833d006a0ce405f83eb043615bc267813e817f10242d1805d074e0d9c031878909aa02fc081836d076202d437180cf095a32e43b082b88207102402e83670f1213542d183a70866018c19e8232817f102402e83670f1213542d183a7086600d43c384af019e04fa02ec063016a0cf401a87bf08120d9c3c4854709aa141c2bd852b0a4a0e440ab805d017e066411885a3006a062c03180b50f12151c28385290746172c0e8857b067a10241b384d50722212c02784e70dc61e1c0c08011027a0a8c3fb8c370e86322205fc05d0b4600d40c58063016a1e242a385070a520e8c2e581d10af60cf4204836709aa0e4442583391bee149402786e3017e064431686050f0e19342f381e903020044081413d9a8a32fc3e78d088207040c63d8c2919aa006c44941038c2e307c3e78c3680bb062c204804f0b46017408181971396088202ec0350316018c05a87890a8e141c2bd840906ce13541b6804f067a168c37185e30bbe03340f485870f0e0e44373813d00ba06066038ba317a22ed40c48bc080bb00441e1805c827b32ec6e28c611a0a06246a0410990a6340a066c0350812168c2f185df063a12fa05ac0b5031610241b58367092e06040b840b58dc600d42d18409016a03343df850b1d5e11643728ed9009e0e9c1d884970942033c1b3836d0302025429981090a6a143c3418355027a00441a2876113b21e4c3cc80210eb61ddc63682a1045e27dc12188e9186104f676c804f0b460e9c1d8810900f20b0409e8c151756093c3b08bcb001e092209ec13d0b463b640278393038a0aa434e8ba8838b056c45b8949127a250c161814f0ce614e439f894b0f6612fc1fa85e30842089c434410980f204241608bd517362f5c3da8bd8821300441a28761187a1e4c3cc875b0e4a026c0ec8c3a816b03342048eaf0b4600d43df818b009e0dac1b384a1092e0db40c08171012a0e9c28583d30a6a0ec408483450f261e5c3ed81f10169063e0ec85d0821300440078bb9175e2bdc07780410ad502d66498c8d175e323c34e85b480c7018c05a80cd021201640c74109881204241b381818ae600d420485a3086610e41d585e30bbe0dac25384be821304242048eaf0b4600d465087bf0dc611641d3850b0942125c37280790216033c64e809519361a7429a8533027b252447d813d138505c627e87448213102427e84f9012a125c3e040b580c600d43df84090b4602d41d383670f1213542a3851f0af614ac292810900b20e444038c96821310242d180b5074e00d41d587890a8e147c292852b009e1efc30d8d7117be076407982310fee348205ac789016a018c2048109192e03f41b34109816a0ec401a84090b460d9c3c384af031a10cc07e8d711aea2f7c0ec82a3021102d603184090b4e0f4c05a87c1093e0a0a031c4090f82018c0c081c5079e10241e48203019e12b41b381710467212c1c8420389aa16c20e2c063030200d420485a30dc60e9c27387890a8e147c2928059188635d40ad82a3028e1ce439d875d102e0ca20c0c0350812168c1b3878909aa129c25080cf074e13e40c08094819f0f4c1e48094819b10242d183670f12128422580cf074d018e0668063031f08dc20483670f1203f430d4063806a10242d180630756))) (q (q (ReplayFast.packedGroup 6 0x345cc40cf81fa033c42582b8819f03f40ca8177019e042a274cc33001e2c42067c0cf001e13a2031c063173a00345894177832a1774622410b961e003c61340fd81fa042c42584cf18f9042e07e84cf01fa042c15e8c7c8217065463e85dd193103f60bb810b1096335c07e85971ab103f627b81ef01f9042e0bb8d4d02ee12dc085450b801e004457d410b82ee142c08582bd19ad042e0ca83930a1e1774085450f966a003c667450b832a0fae5a6800d17a50f8e5a3800d179905de0bb836703a709340e943678b2e374a1abc35716c200445854357801a003c5f443298b2e06ce0d98b5f00222c220d9c00d001e2f9a0bbc17704d605dc0d982d1840601f444d837906ad06ce0d982bd81aa0b420d9c1951786003459e417782ee06cc4258d10836706546bd800f0bba2d120bbc19502ee0af40d9836702b60a8427b80d51c7e389c2888e0f103e1ce439d83ed1a2e1d7440b869d065234520d9c1b319ce00445e441b3837206cc56d8a97035905de0ca82bd02ee2d7c2ee8b4282ef06541c9800d001e2f9c085c27502ee3a4403c810b02b60f8a15ec25103a7056c15084f70c8906562858601029a074c0ca8c2083a721541f581d30a16008419b86011bee143c0f682bc87d7074c1268021032a0faa287c1951866146c61d450b83a6065428a42c783321bd40cd419590aa06541638601029a322c26e81d288af11a407942c7832a074c00e86fb0f5a165c2678eaf07da1d2c6e94195858e065422b81ed1a45115e22b81d3003a0af416381950a16349a234c1990cd2066a163c33708ae18040e98df7058e007428d850b1aa50b1e19b84570c0237dc0e9801d0a360b1c3e6445788ae06560e9824d08d208c40e9801d0dee1d3c00e819488e30ee41dd8c0e88af12dc0e943eb852e31b20c3c07b03ee061a168c26b11360b421a5c1fb0c750b4671e84771dc638c433680ee83a739040e940e1894e3bb41b4884b01c207b41f5839081c3180419b8593094e0da476d85d70bb6195407081aa83a70b440e98c390696212c58d434b8726009c22b84a901ae144c144834a88af009c636873107fd0b460e982d1002619ec16880130036074c12484571d5e0fb428b445790962caa1b3cadb03720a7c53843658952035c289834b95c215c4271812085a3074c37d80030f5a1c2416887e11a9a348c1cb826b113601f40d88b4d06da0de401b80af17a6080c04a874b094225e2168c1d30fc20cdc46483b107760ee45e98d471bee3b1401982d10c7618e428741d383a60b0606a836683a7074c15c42bd8c02129c15e84e708ae3a4c238857705090af637d87ad094e379c1cc83ed07620d9430d82bd09da0b020e9c85519ae074c00d8013066e31f459e80d7001612a41a5458b8eea1d7c2c541d38df61eb4688874b05420fb475781d288571f0444e842a8b630fb43a5458b853e22122c3c3bb10c914ce7768532825f17fc0974217879e0b220dec217037915f600887ea869b034c1a640f581ea382a1bfc04106fd156e1e3861a8aab11ac42c446d8b3211b2020c0410349114e19d845287830f341e0455181a620b21edc44b07b514e62168690829300440a443e5851e0f92299c0d30b7514be18b88248a4f0a843fc874a8a37092c19845178e963a243d481e91bd620ca0e9cc7d1856074c688450f99163534285c2a303a5124e2d087a10bce0c3c24943e787ce3802201c4031345029e41d80a68a0f375c6054501849a13cc14e8a0b10021b0c32244ff9bae2f4a1a6c34d1c7d13ee64d8091193d13e62cc8d8889d716646964277876e09da274c597163d13962d086c7112213ba26ec01d0939134e19d8e8a899f165c66244cb84be04ea25fc6c70bfe168414d86930a521aea25bc5971a95128e2cb8d78893f082c230861b07620a6224ec29d0fa5100637d8400888316646c940f981f20ada0c6c46108820632199c17f08220cca207c017003a2c4a05fc3d1017e103a23ac017162911b62cb8d9c88b701440b14459890609b2139c273010d10ee1f0879e88570a142eb859288430cdc6fb44098b421b1c32444018f5a0d1a18ec33704c20c721ffc29f052e2a847044265895609921fec1cd07f3379426243f587c2186a1f5c6010af215c4284846c87bf152c14243d39d663ab21e4c24b06cd0ba623282e885133b8c19a84a905123aba1d5c3351bed07b60f68236874f121c319414d8952053406b845a821f0eec08743898b361ba218ec1af01a60dd4259831d001602842ab858a80fb01f41a743858482382c0b0813901e90d4e1208e0b09060d4a1c1c16f014501061208e0b02c2010407a437f8bf2120c383410d86fa0da44fe84ad04a501c608689b7066a01c46fc40f5890603d430d436b896626bc57084e50cb10996300833b01ae173c130886f0cba164c2a586891585070631982a705ee099411c82ab038109e62a682a6846f09e44ee889b08021f020f6c4a70942125c23a823703da02521b3c6010e3d0d3625983750e32027c153434b8c660a9c17b86b70f810cbe11c8a368377004438e418b870a062a097c6c7025e137414240c98856209a021c0c90376010a102c54704090c9669d81891b71048e21785e08243048c09042258c021174112886e8207155408142858caa0a1432e42c188e20b02190c389069d0c7625981268613180436284fd08b9) (ReplayFast.packedGroup 6 0x366c6cf8d931a5a13c414f83f8818f06741bf80c707f634fc6de829f09ee0fe21fdc0c7033a0dfc0f784ad09e222ec14f818907da0fe41ba8cc2818f04340f783fb1716031c60643fb833a0dfc2d383fa895b04340ce837f003a169c6a682e707d60fee0ca82350ae2104c25686d1050a163410d40c7801a031a0c0c3fb0301088605382208983029c4e842e1801a0b820e9c0a703a5126e053870c81f3008c24d40bf817e03e207ac24101e9035e1c980ce8133029c04c40b581ae02d21f2c4e107c90fce2a382a687df13c445d83991d5a2bb41f983ef0a3213041a08e6a87f30fe4703414d8dca05322d6c3dd0902186a2c9c88d1c1a16d22c3c1ef0d55161636888608aef029c6cf456d8b2a33322b3c5670749085e30d834f0b06246c10b406181ae0182203c583080d15a62478ec28aab16546bc451b87e2203a203c3cf0c36118420345178c16230a1cace8b17110dc600c83710e42108c1ad83948a2b05243d14225854613d41fe417182e20892289c96d1ced142e027813e8a0f1634157450380322c3227fc89d0129136e271838e899f121c3a042e180260b82254ce9f031a3b0a253c3ed0bd21752203c4470902139c16b421f85ba087a1d6c5ff134d0b86057873281f3001472283d101f20eb20e3c0050b4a0fec0e3840710e20b842d644a1806a033a24dc01b002a2c5224bc59b0756178408185e2892711e4314446f874e362208cc11902bd115e745842a88a7006459644439a5a10ae2ca8d4a882f16546a8441186b615a2106c3b90845026e27b886507620014151809b041a051208cc1fd13be10442d18e6d12de0462200c3c308450f8e14f834c87ab378446143c98b2a2cc21d3c5951b650e962ca8cc48303102c028826b049e06021b2c0d706c90e4600b877c86fb15b473c42df8676035c3ff4061895601841b2872905bd0d96255886e869b1a5c0068df0864b17f41574309800a058a0b8c17108de0c2216dc46503ad0b46168811082eb1bdc0ba42d1938e0dd2160cde30f5207446f58982857b090422b42898022100202bc4f10776070451c805681bb21ec1ea40cf84d603740678d3684ab090c1d341ed910e08b206ec0dd019e09540f681010b2e36cc1a68cb284ab033c4258cf88497068c0d087aa83db033c6b441d3882e124a06ec0a71b52033e13580dd03a6245c1b680cf1a46020c2798337038213fa067c0cf03a703740e987a1090e1f643f441d381ba074c11b80a71096026418181f11bc2029c19b81090fa230042c38dc083a703744ea81d3014e02641818dbb0772300400881d913d617420e9c0a7066e338c6b8829d0b2e35cc3ee82db17be3b9474585be81bb0cdc0e9825501ba0a24041800b049608c40f683370fca166c2798d4908ca019435186f917a60ec434d81e50b95037612a81d3051207b44258c3901ba351c3818d4881bb029c43a809d08861bf406e88951a99037603c84f319b2337c1dc82a301ba26c423085f483db212c0f6428983a6348a12ac0cf03a714f405382370cd609541448c5f066e029c04c800b049608c43e882bd014e37040e98eab19721dd41ba8de10b610af60538d090aea0a8475587750e763784288874b0b5e31ea144c0a718be0a2405381ef102a0d3465c4289814e0cdc68283b9069a31ec0ad829d0f023a2c2ba4255814e19ac084424b9d8a014a11bc0a71add033e0538d3e80cb004403240a7814e12a43d080ce814f033c3ca80a6846713dc1518ee4838300440e0413f81aa38ba053c0a71a9608dc053813e83db352c09fc59719ad029e05384cf10aa04fc0538035091207b40538855019e1e8419b824b0b36114c1b382a109ee35e4119850683db165c053413f819e1e842508497122e105c4fe837d0aaa02541018181000a00a430d858d07ba04fa053c85503da08dc134807918fa0a7401a80cf122e126c3d084a1092e095468d8cff09ee029c4fe858b0aaa3784123861a814f00d467f8917082e339c1198bc9009a0b6c0534255853a00d412889f719f226443b887fb053a18c44918d1083db08dc42a83370bfa37dc12a81ed019e133c125c0350b2e0cdc1b38489054213dc6bc8dcb0466092c2834255866e17f46fb81ed18fa343c14e803513ee1dd46f089e51a2233e468583b910c9091e1d88864837f06fc0cb4237819e105c4ef824710aa07f41d284cc84670d1c3d487ad0e7237ac12a41c1877637741a3417591261dd4281414d95be05d417b865c81fb03ac23440e1851a38c2067c035038203f40708289019e32ca07ec0cf01c2215407e814d05120c9415e8cfe829b033c11980e105120af2070c0cf05820384300814d1965038611b80e08583215407080cf1a6e06246da42b9801e004457f40e1819e0cdc15c80e119c233fc3008df705a1038642a80e1019e0ae46dc8d6b06aa0d942c282c119690d9669d884b16ee177400d829f016638243ba878e85a30f2467d42b9819e215467c82b9019e32cc25482c181ae0da4776876b10960e442bc84db0fbd0ae6067884b1a6e033c6b485dd0d0236d211bc0cf091108ce2cb8cf88383033c62c419586f208ca0bbc50b07c5033e42a80ce8217165c5c440cf8582033a07ec601094e0cdc11b842a819f033c1c9828901fa212c19b80d7001612a40e040fd86ca033e067826b01fa145406782d1019e03f40ca82bd161e)) (q (ReplayFast.packedGroup 6 0x762cc809f004200745ee8bdf17d2031c5ce401d813e00840ce81ef1aea27846218d5d0d5600740c48597019e1d6464b8d7316b21c5c1ba80af07da025a0f7c02103860a7c0f784f1075e1ea43ae83ef1c0e073461f8067019e103c37941ef9882356c2db80cf001a2d5a0e1c021013e35ea0dec48b1c6905760a48756828308740f3831f0385027e42a809e80bf1bf402f413b81aa11e4435410f806a34b204fc09f021e0cdc1fd410f813e13aa082c0351ad1027e04f8105033a3a54084410b8022003c580409f820a027c06b819d0276043c74a81bd0282103408580170b2e1c9c6e741419d2a06f404c830301ae05040ae859707e614320a0ce95037a005c2cb81410a1a21d46ea41bd801e035c085415d8b2e2e3a0a0c6fb0f861a82087c1050276027c06b8671004206740a0815d0b4e1034194810f002e165c2e98b92821f23242cb83bb021e30420aec09f020a035c010815d037a068e0d081a3141506f6464859708e10576008800f03660244582410f8df61ff43cc87c308ca39dc408810f0692111c29b84c3147e09da0a0ce95020904ee082809f01ae0cdc010819d02760504214804d1d2a05747628033047206f40e1415d8a0213ea0a0c15d0042027c082813b01ae1f7464c8be116b600343e7413b827605020aec021094505060108c99188a09340a0413b8042041404f80d7066e034c005813b0945027e0828035013e00846b481011965027e08283370042034c005809f009e033c0f7813b81a617fc1ba84b306d614cc12f86b6822305b40cb409f820a0a9401a833701a6002c010811103de0dd4259809f0a65044606781ef02ba0854088836d02750a960108d69006a04120ddcd9b1b3236245f7846502be15f4628414380220524001413b9b5e06ec5fb410588da16646c985ff054a16740ce84751c16069412086b104da078c313847d091a0ed436481430d260414179855107b604ea244cca7020e362223ac59908e6366c10885d31b1100c601883ac88e71664205445b81a604c40cd84419d8a078c298440d8bf6069412086b104da189c23e855f07690a962cc82a508da382c20581d11b321a346c483b9081a10d625389c4881b07a4199c4ef09ca191a152c46d0b320a942058d93066613e46cd87031b31102e0108d5e854b08440ce85a1050a1c0415284be850b1b1c2ff84e50bce1cd420d854f05090e0e0ff838288071f6474043e5801e185a010c021105e0f94010833507f73a2c25b43e587ca067408482b103dd086e365821a87e7007400b8b1e805b0f840f280330fce395c01681c287cb0cd47458020865b1694196408587ea0f840f28ec501d602121e6c5c9032d0b5e075803f010d0806771819b0f8e37ba010c02100ba0802166c8650fe63aaa164c4d5071d09a623b80d5014e20c477187df07b23a1a127c19d0b320d9c14a8d2d0312329a100c0a708d9077e187865a838b00d4220415d803a005c58b40cd913a1dec4fe809480e300740ae4021866a067401085a70b5a02ec038824f038a167c1e7858308b61fb430d8437059201e40ef82cd071e025420682d7065e03342a5854d02d60804302826908e60c020e2c0210b4e01c40e242018bce1cb410085590cb50d4e3ad8894827b100c3c284fe8043008409e42e785623622127c1c5017616b41e785830fda186c16482cd05ae0e3c04a854d07e507162cc8d89049e364a0b4c00d0fc102ee2418e0b02c206940b4824106a602ec1f2413d80e216646cc40ff8b2e16646d04071806a01c41e68389027a067406780ff05ce16b40e242e785ce34fc65c818918bd0b9e067819d11320fec173829f03121f345d2800d16350b9e0678d3707d60b9a1fdcc8b16562edc610800d0b6d087e00682e6827b0e2409e41c58f4210844fe81c50c0904f6067819d1a9a087c6038b83001a04f21e6cd47079a36ea1f7c4f1073101c603885ad0301087e1588db4830327f410f817f9d263b72038c19d00e203fc6e6817f1b7606041e6c2b11b5d05fe6dd8d471b5e372463380c7853e13c41d7875d0b0d012e1d780170a8100860ce80c706fe00841e680510b4e11b4025817f0b0a1bfa1e6c19d06fe008401a8294878f0a7c34b437f808203fa010c021088200842cc8d89049f0ac469641cf9bc237f41cc86371d59057601284748043067401080cf1b8234fc62f810908062dec3c2829f002e08d41a68c00804305740e7824f00420df62c58dfd0faa1e82010c403019e12dc6458d370f0a0084173823507d5093e62c8c3918d23084278829f049a0df426241cf839e0ac46a6415d833a057462f87dd021105760ae818105621f740f741818fba12da0aecc59056230e2028c40b02be09ac127805102ba154c4454051866a01446fc818085d7067c73c40ff9c16069407a821d01fd062e175834f0c3612040c542eb879a0f1c0c582ea81b303643374321886a0c821b3c5991b3d073e01a8db4818f031c0e781ef891200d423641cf818e06741bf83ef039e13ac14f85991b360d9c6c941cf821a0fe40e780351b51073e0f7829f039e1d746f585a7033a08b4118856b03360b1c10e831f06ce079c4148db087f300d469b43ef8b3236d401a8d9e86cf13d41fc40c783de067406384b70b2e0d9c35585b7053e162c3ae8de11bfa1de408485b915c613c41fc83ee818f16640ce837f018e) (ReplayFast.packedGroup 6 0xb203fc04d00fd050e0538d2c82832d9c0068bee8277066c0cc82c7063e28ca083ceb7050239f207fc85f0446094a06dc33b1bed012e02583d6805b00b41c440c785e202e603d816d037d02d66e685231ba502ce226887d14e9027e1e7821680e30f7423f861a803b1a5c0ec83c302b9005e00e80a7004216646af8599003a029c696809f003a0354053833b00e2375c0598017049d02ce00e80d50ea101c62cc801d01aa029c04f80b302be0aa400b8ca717de00443e64017802e027c00e80a700e211b2059c09f003a029c1278017003a029c04f846d00e2025e2d187ee80ef08c43fb407186ca173c25582791585017e10780d502e1005e00e80a7004216646af8599003a029c69685990b2e041c00e80a70676027c00b85a700be10a4762809704620934115877501662d9a02fc5970b32017c05380b903dd017e05380c6802f007419d810701aa027c03b80711bae166405380b9002e2c9c06d8b6c802f16640538017016a017c65480db1b45017e2cc8597014e017c14f8da70c020cc202fc5990b2e029c3e68bb1195a1a5c300805e816b36445f583e31b1501c62cc80a7067610a405c82a900e202d457e8b6d04662d8a05ac5990b2e029c00b813b03de0ee405a8da680e3166405380ff17e201c46c5413b869a2faa03bc10700ee0072087c3650b9e012c5614107803a029c04f8021033a16641b3829516ce34b40cf8d5e81d311e470581a5083e115409d85fd0d520b4c2a3882b0a562b4c0718508818f148c6d34097814e32b42918ca880e30eec05a4063837a14c2025c5710a8e0f7a00ec04b038a0072025c01d009600d4239404b8b3200741c98063006a012c7058241012e1224696404b8b3234b42cc839300961714244404b8b32020c0af8107013e012c5d8801100e1012e0418393013e00840dd859f0095018e2cc801d021e020c00e809f00421d4403140718b3200d460d85b7195d018e041859902be018c01a807080c700d4041815f0552018c118819b03a229d405cc011001e2bf2031c22d0eea1dc43ad8e0700c61bda04bc339055637e2032c6f30de20a7c3db404b81c6034c0af813108b60f340c885c7044e157421c8035070e27a424c401d809634fc010809f003a012c6b78e0b012e07946d481a31b81012e00e8e0b012e07940e8809f0042019469b8d4d1a46351c1dc804a80cb166404f8e0b03ca074403280b9018e0a7c0f782bf001e36640678b84818f0d9c6e680cf0dd62e2c1f28c6c8173166404f81a51c160904010819d094602e420540658482027c01084f900ca35a205cc0cf0bf20b1c383828f0171025e00e81a51c16025c2cc819d0212364c2fc80cf0842050204bc097003a382c0e882410042166406384f10286020c0748bd317de033c33381ee828716642518d2317c2357c2fc829f1dca10846bb40c7813e30340638d4c81d30d1c1dd8514818f166406380830776050c0a481a10eae072a04bcda9003a090404f802109f235a469b80659b6a026414f81f10fb21cec254401d80ca00740b480971a8616646ca80cf01320c0c5bf8c63001e137204bc1691a7e0074032809702d206240d18ec50b2e027c04e807904620a7c0f884f7059a1cec6f081ef07660edc1a081470e9626e40f6854301d2061445341c387721cba0d1c1f109ee37841cc83b91b7506260b48065003a34d42cc8d87019e02645b78303002e003c24e8c5682d3025c00e806502d206246a481ef080607c41a08de107dd06262cc84650312020c0108d2d019e0c0c23281890d420c143de835309d105a60b48db0833f003c2db41699a6e0194232881b012f027c6e08065012e027c6e8809f0ba6353204bc09f1b69019e11e8e8280cb070c0108065003a01546b78d23012e21f427885990b2e0a7c3e281cd033e09343ae88bb00ce0fb46c08d6306ea327204bc4f1053e08b43b987750ee237843ad87fb07de0e6c355867d083a07ac3b34067853e0eba032c0211ad1012e15184f71bc5007604f801d00ce16640258d571a62350c69c8bd709e2033c0088347169e225c3d6404b8b32019c00e806517a234ac0678b4b002e012c69a4065813e00842328d3700ca2f645e780cf02ee2bec00b83d280cf007404f859902d2019c6e38c05002207ba033c09f012e019c6098bf309e2033c13e8b0680cf0eec033829f09e20b041f74067813e36940678b95002e019a04bcd8d17f6033c008809716e905a600e8599013e05a40d18bed180e033c08581ee834700742cc81690346027c00881d703df0a7c125829f052e067c70441d7877600446cb80cf1192005c5c141a3813e36b46c38bf5053e00443e68cb10b2e16dc4318daa82d3174c0b44189853e13c475683af0f861d743bb82eb0d550196232809f00ca13c40eb836682d3027c0b48beb17fe033c14f82b90b2e1f342db8bfd17661f745d041698346019e00887e080970eec534401d813e00842cc801d1a3a349c68f8d21019e13c45a38177072100762cc8021003a012c6b18be5019e019c5ae404b813e00840258bdb17be0df45f4404b8042012c6ae80cf16b2019e00b81688097031c14f804b09e20ebc3d4875d07de1aac0e6806703421bca025c09f0042356c0678b570b7e012a063c021013e35940678b6106ae025e00b87e0803b166404f8021003a360c6b18be51892033c2db800d16b9)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac2cd814703f61b344f38e49023e06bc20d82c505de152406240bf80e2005c63e81cf194d027e2cc8cf880e3028c07d809f001237dc1cb81b71326029c038814e8147001405f838901f6212c48c89df03fa06dc24b80c3014602e40c440fb802e009467c8c77190605c437040bf817e005c0048e8b0e5600247458005109624640fe81b7070202e44f380850186028a05fc017004a002463e8df7017e328c64280fb0c060ac465240fb804a328c6428caf02e21fd205fc1fd13be212c08d83890741009605f8025000a058c66040bf817e03ec2cb8c7c81f700d40a6817a817f00942d180bf006a05340028119030603ec1d883a5164e2ec444f8c1a829b0094184814c82df00141e882b7056a0b12091c12303ad05360a680250012001474585a30d1a02fc07d83b102de31dc6468baf0232212c0ec8c190e1e2d320b7c025000a168c07d83b1017e05bc08c884b176e07140b98cc2838b3324611889f166505ce0ae8cc082df320c6868c7f175a057634e81d90dda0f1a0a6c03502b90096012814d006a32520a6c0050106053424d87f4829b32240538c84804b05340128c7d1932020c347814d003219ac595414d993205342cc87e118fa056e42585dc829b1a3c0418c988293212c5ad4135806a33e2091c089003e03e40098b268243007c0098b54805b00b40f2411f8be2279a073c56105d2188a065c1b5032d031e0d6834b035d03162de8694817b004c00689ee81730c5417b81da814b1654687408d9d163442045c1d907f901fe279805e80ab1f642b44045802630aa01dc03b02b215441538243099d00ee72e82550c8900ce6eb8007865e0cdc2c78339000e032c02a803b01ce0bec0228557006500ee19d884b002e001c63e805518560cdc01d84bb05da056c4204055819607fc06280cb038a022419b80070676212c00b803b05da12ec02a8027017a211201dc0070076075401d81ff019500ee065833b1096005c0038c7d0b1e164419b8339185600ec06382fd05f6052417a865d10be1514102832302b6210a01dc0cb0da6005c4258c2b000e31f42c78591066e0ce42f385e1085e106c187865d02b60532019c1230835001e0658007006600ec0b982fb05fe04842c78ebb0bcd00ee003833b00120cdc0f1807f0076154418a858f0432179a03fc00700663aec153403b802e0cec4258007006630ac0048591066e163c19c803b024e0bd417c82ef008a1784217841b0a920c8c4238843011620da022c58f0bcd00ee003803b026a1354022403b9d76005c19d884b1856164419b858f06720e3425a854700760c8c063830e80772144421808d106d00ce00480c502de071409380a509b2047a003c007006603141c1816d017201fc0cd4033806600ec065c16d134202e201dc5910b1e097c369865d03ba179a019c1ed002e0cec4258c2b0b1e00242c883390e0202e418c82fd05f6097c32e81ef03ba15d42ef88511086023441b80cb007600cc2fb41ef86760ce404e41ed8b22163c36381ef018e07b434c41ef8d8e0cdc2c7833903de13942f3829b0626106c165830f099602e2063c84b0e02031a0f6c1ed03df0cdc2c783390d8e13942f38549083507b6273833b1096163c00b859103d21c0436380b90d26052412f865d090e26ac30f8d0303360744224860f0f79078e17c81e3024e04d41c641e385fe0be408f4121801204c409041dd866e0ce42588539083610c42ae414d8b22053419d83370b1e0ce413182f905de1784217841b0a921b6c42140bd86760cdc25d82ed106a212410380bd05c61abc38d40a58676002419b8007014a049c2a784b483ab0cec2c88337000e03143c880a3038a10941a1407f859e01fa0e2c00705ea0bdc05141bb851a038409c8376830306e4315861082d72b8454f84c082570ab40ee812a8063051c01883f70615051e71e816b0312065a04fc84b0176027c1d58e3d072e06240fd81af092e097417c85f10c0a133423b8735071e39f2018c0a718be00d40188c6d18b2051c63586131871051e01a8c59006231b419b884b0b3602dc6348147188a17741824147806a31644258b1b006231b40f28147174a1cc410f414f8c0a03341ee843703c605ac43d81db1cc21b4c0fd8300828f0cdc0c083dd037500c60188c3910aa317c0a78c45028e07c20a7c1cf006300c418541479096051c2ee853a8063166c10883f71326071413f816b00f6065c11f80310509051e230846504da31a20a2c14518b2168c05387ef0615051661c81ed09ee0a8400b80e918d2131440b88190e76378437e8777028e0514432822f1d560b9429082bb077e053c39f87690ec617440ea81f283db215463640e990aa03a20f2cec500660cac1f081e505ae0fd20f5c00d002a01920ebc0f90a06306a0e9c2fd0c75073e03e837b06f20e5c0db85ad0312025436781fb05ba13320e2c1990336078c31d41bf8c72068c0dec189139506ee0d18df703c619da0d1c9930c7201ec12b86390c7606b2018c1b70061068611d86150221067e5bd87ef1711067601a809e831318ec0b589a0823709c43d089df03fa074c1d0811b10ad01c6038823b0b3601f44fe837b132602543b5830f03f605ac410807a830b241c4fc819a82e3162c27881ce80bf07041ac8288809f013c2d1805e82d31acc18689ec82bb1664653414985ea0f2a016c1e50876) (ReplayFast.packedGroup 6 0x52609783c9027d04be0a4813f025e21542918b33041a3322097c671028a18040a4813f067637dc097414b828a056c0a4cc99027e01741d2414598fa166409fc0a7194d04e6120849280c3099416f8060826f18e40d0412f909617740978137077203cc2118023165504de42581370046114a09bc84b0bba0ffc6e6412f8b5603cc6a3412d9a4e34941198bcc825721546884129814e30d2093c25704b601ea092c1b704fe064a08ac5730bed043e279810f133a0d7475a410f86be1042086c3350015041625585cf025e043a07dc0a70049001600282bc80c70014031401d800a0072025c005009503de002811481eb00140c640f3800a0cc2078c00510dd03be002857e81db001426b40e3800a0a1a06ac005026d034e00282288053001401440d1800a0e7a066c0050d8103160028e34818300141d440bf800a186205dc0051bad02e60028302816300140af40ad800a1592051c00501e10226002845c80ff001422f4069800a049a01ec00501dd00e600280ec80670014079400b800a002a013c14518cd00961b98d0e803f00140cd8199036200e40948440800f0014003802700d2007c0198bc300220092013c005000e00cc681807f17850096002803317861b1c2d08089004e17fc68581d9018210d40e681e905220ccc2f084e50d261a6470585291421007e002803309a1001e00f83bb0772342c5e180070fa1007e2698d031856007c01e87ad0c7e00940038bc2804b17fc7268d0b0b421c0c012409b800a1d42046c6d103bd021605c8e3081071664052408188b202ea02cc01719f1015600783708093029c0244051800a215a01bc0051c7d009605b8d0c80133b1441c862d1d321ae2002c00910960144002809b16e10016028800500aa020401b8083004a01646bc8db3038e052c6e981eb1815016602880550102020c0828009019a0152028c055010200dc3eb8009800a005c0408037010600246728d0f00a233e40b8808c80a3005c02a8081010633940028d0f021a2cf401b80250422052c68881eb1785001602c8017000a344400b80810106339402880ad19f101460e38054800b0164040805501060e5c0d880a3016200146bd8db500fa052c1b68c0d05c201446364005804a016405180b1002a01541cb81b7109600dc12880810c5e020c07b8005013635a403e80bf027203d43ec81f1053a1bdc54187ab001a11840f48bf70c3603140d78381010a207422282f90d2902c602a884b0102020c0a48b8b038e2dc2056c2b1006d028e02a80370fae020204dc03500a9016601b8081004a0944248874080ab015402c8d9f010210fc00b8ced0106357c01b802510962d9c0b881eb1b12034c5f74059810210fc00b805519da020c6af8037004a01646ce829d056227dc6c4877101a60c243ad8bef0d2e366202cc0550102020c6af803704220b9a02ac0550b32026a02ac84b01020164051830900aa0d5401b82b108dd016602a80a301020d540128595072e2e24330812d1c02118473e861b0866136c02c823d0ad218ec4f38dd280ab18bc00480ad072a015412440ad9026028c0408025025a38042308e7d06da123c224843f072e06c41aa80ad016236d40698119181a0b8463640b189e60202056c081004a04b401285690101028e040843f004a123c01b80830012155442583970f1a264c74581b7025a35ec57681eb1ad22f842d1811901c61f2c1e2409b8102020c2f78081004a00dc00480a51d1634442b482a109ea1ef43e187fb0eee19f4116869b0462026c686860d1035026e241876c80ab020401b8055004900de00b80371a5a0fe466b80d1006e34b403e8081004a03dc1cb81b7008213b404d884b169a00541bd81b50fd2127c740848709220fac23087c11a961ec44c580b10145026e0128cd7006e34b44258b4d002a034403e8379072e06d40db80bf01ee00143de87c30e6e1d6c3d380410df60fac0a58235010a1ec40338d370ade398435d809b1a9a1b3c34a40378102335c0128037025a19ea01bc0250102123c1aa8cd701a210fc004803701a634dc57684571a9900de66b884b17a6009404080d1169a0fac1f38cd701020094011839703621bbc38586fb0f36123c1708361006e30e41f680ad03fa09ea068c0810106348a04ccb93064a2d7a048c0230fc1020606a80fb012234fc6c9829d152607c40da81b916f6020460087b107ee1882020c0410709024669f80911026049404c8d75024a0264012884b01a2024414f81eb17be170c0da8748824b0244066c397036a212c01280f70376033424080c5047a037606e863a812302446b780991a7d03465a5809916b102e609c84d906d1024669f8025012209446df409184d60e5c5bd80911b761984012801500fa0de414e834d0f5630040f4823508260e72048c397036a06dc0d8807d06f20db41358005010a051c50580d1012202e4092411b832206b41b181aa81f7005c68140d3800a0cb40b7409198be30041708b7a80e30c9c18f81e70fcd009606980251932020c06a8cb8804b001409f8071004a046c07d873d004a32cc15880fb023601c40128c87191a0244648411b902603ee07d8025196503ee6458cb902e2331a07ac84b01ea058427180e0818b016430d40c38aae154c3e040bf80fa0de41bd884f0255028e12e865a80e302fc1aa80a300e2005c0048e8b004a)) (q (ReplayFast.packedGroup 6 0x7f44ef8029158603c4329809880db008c01e80610232006c02c80a71a5e2f3c694805d046634ca02ec03d00b21022011c855007a018400d805d1a4601b401e80610036008c5e9405d80ba00f2036c03d00ba016401e80610036029c6978d3301d234c434e8bcf00da347456d81e90b2501b602c80a71a662f3c5a48d311a5e04a468e83c30d3a287c38985b4807b215442580bf0346012401e823d0401012603381a2807b029c22180e9007a01b4024809f02cd01260538140807b264c01e805903fa012403f858d01b604540764049867602ec0fe89df017e068c01e8059094a045c076858d011203f411e8038807b02d44c980cd007a27540988208807b033405a803d009203cc0d781ab034608f419d800b00b2014c23480390066044c2278ac301c615cc03540f3816a0cec005804912c9033606680b50676002c02489650701033605a8059014e1f2c31c8507019902d64c9804900b203a41868079016a212c13a85090ae615242a585f70ede179205ac1a303c208f40a882d8807b012402c80e9061a029c19d8547007a002c33c807910fe14ac0d181e1047a0b6201ec0a7016a0cec00580490896151c28480530a56277c08b803c8093012422888b4809313f42d1804903d203b2024c4fd0b460124076c0590f9617b2024c84b01da3a7402440ed83ee07ec02c819713961ec474b404989fa046455a88b5089e212c053833b0016026c03480490036048c0bb8e0900da0aa2072c79d158601fa04fc059014e0c2c6cf8013013e2bf206dc1af00b2163416181030d49033600d806d1a5902fe00d80a7088502d600d844281330164330826f0bca10b4149406d88c6008c2aa406b815202ac02686be8093029c73e861b0ab60e8c0a6838e80471654024806d0046018402c8dca809301ac301806d00460cf404c81b900910266200806d0046018402c80990ebe1e5c07c4099831e2d42035c06b00da008c0308dd28047008c00d806b1a99008e00d80591916008c6a38603002219d4079846101da34da036c017025601ae03584f700bd01ae008843f054602640ec83c30d2e1d7c3ab87110f2e1f8c035806d068a0d242da85b3084e14741b7869d0426119c1de87c88133026402c80b5002e33640308416816b02d404c806100220e9c05381190a2e0c2a05ac059002e342a04cc01b1916004402c80230ac607646a34091819a38c202cc0a700b2148c012405980b202440a14097824200340594091812e01640484097802e148c052409181b618042154065901a014a02cc01b0087068c31c831f0379009e0538105004b11b4012401b812201943008097014e02d4157801b0bba06e40c08adb035a09fc08d823d04ba010c03d401b81320cec00d8097017601940138601055e016414e804f1ad20fc44018e8b1af5011e31d8110808708640218047019a039413940b58036016426388c301210266291806580361654048801b1096026402c802300ca21546e940998676024400d80970176177404c81e50aa9026600d85950122177404c836d106235e204cc091013217f411d80bf0271026642a80910bba025c05a80991dc502d604b80a7071635f46c08d85053e09d434e80790d6626b204cc50b07b2080c053847704d20b2473e4097803604bc2318097016a024400d812f0292051430185dd027e003477183b10b2a02645cb815d171d01c603881970332272c1458e97063206a20a4c1b915b606b40b28a96828b006c04b812f055e04fe2ca81b2825f0244425805d012e02442ee80b500360164011885506ae35dc5ad83e317c102d6291801b0b2a025c048801b0306166c21f8463001a067a04bc0b5012e006c02c84c70ebe21540c7858b1b9902d600d85950122006c02c8023016a21541ff8dd2816b024400d85a700b2008c19d87d107fe02d207ccdcb0d3e2e2204bc85500360164263858b1819006e04880f90232029c04b813f01222e7c4258097014e04fc07c8091003617740a28bda8037016400d812e827f026c07cc09701f2029c5f740f990aa029c6cf8091029203e419d80bb027e0c9414f858b152637840db814f08d6056c300852f0096072431d816d04420b3c1ec8087007e0d3a0adc0f9029204fc2c58de1029e11ac14f8a9310aa080c053815b0b1a091c1a7838f0ae612f403f86790219056e0a7846b067602ec0f28661014e056c123834e82b70e3c2b9842d0b11053e0538e7d0c360ec41ec8399071e139c0a6c4d5050503e605380f9067602ec61f814900b2029c14e81f10e76215428884f71ac905260538d8881f303e409fc84b012103e604b809100b2029c19d813f15fa052405d80f882931774053885507fe2db209fc0910bba016400a812f82ce024204bc855012d03ee0fa81f900f5027e5aa8b6b16d20f0c0ae40978aee024402c80a7109607ac5b34091802e02442d187ef01f5024604880a7002e33b2048c59901d2343467c80910676025c2f78083167a18040038df71a22342c14f84f70385025e02e808281230164048809f012e005c42a8d110b16378400b8d1110ca0ec47714097801e17ba02cc12f1966029c09f80970246052402c814b8bba059a0a4cc99027e05161e084770402142c3a680ee812f046402cc017025e029c02c8097004904fe00b884b18f904be0a2884b025e052c0a2813f029200641ff88550ad9) (ReplayFast.packedGroup 6 0x354714808507da034403d81fb035e090c00d8d6f100235a200bc01b0006001409b81a31326034411e815103c204cc01984850af614b429f40118036000c2ee809b0172004469b8d3f1872037c5a640118036000c2ee80b90022317c08e8b7a8023000c2ee809b0172181c3eb88c309923162003c9930376004418a80d1000d00464c9887b018d001e0a3800700a201ea007c037000a00d41884007863e079c0924003802e001c09a8005000e008c008800f003e000c06b8025166a2eec14c80b9008900960038023002214f4007401f81ae14f42874003800e008c008800f000630ac05c853d1775000e011800700220ee400780d70f0634341208e0b03a2000c57c8351167d000e1dc80130006082c3538709067e007c66c400f8036035c66a8b3b1782003c05c85a91855004600d8023000e00440128cf90776009c464801518fa0b4408482db00ae343443a8d10804f006c0038025019e33e459a853d1675009601a80068047001400b8ccf000a005c003803519f214f411b4007802e009c011800519da17bc00882e91a1a02943468cf900aa017c59e84f1000e3442011cced000a17bc66b802719da008c012810f05d233e444187051a19008e676800f004a2f0c59e829d020231f404d8cf909e6001c01d8d10803b0a740ec80770039008600a8512800b008c002884b00420cd41358027004a33447458d110b1605c46fe8cf90316101c2c24023800a212c0118021066a00a41bf8d0d0106009c5e18d0b1d1607641128d10805300144258021066a020c0138e8b19ae34440b8858b19f237f42034005805a38f4011803d008200bc00281a3037e043411e89cb033611a433081d10066120423d802900a622d416a82c28053006c0d189cb0cc20c2c0f481a703961d7c3888de10052168c16a85df071a2b7c03440298036068c4e581b108de00a4083806902b200ac01f836d069e0ec45b3898517dd00fe5b3805917dd00ae23185950a36372a014c57307d20b12002c01b007a0104017830b005a38f4011800501b2011c0388661007e08f431d89e70c0a22d400d846f097600a40154047805e00f40208023005a00140a3801b07561814086811f00a60f3c162402f803600f4020802d1c7a008c00280d90c9602c44ef81fd1232090c01784bb04ce0c5417c80630e9a011c2d684cd01de101420c8244808f006c18a846f0f9619842d085e500560fb421588010c4100be48c81fd13be38f409381bf047a066c2348039005e00cc26f811301521064064886c8083008c01680051c7a010432586d9028e01ec11e84691dde0312002c48301020012020c01b008200f401183350092013c02580ad071e15ec219842d1d16011c2d1851e80b3004c05780bd0e2a024a025c01b009e008c0168e3d01b2010401e80ff0cb6016418a804a80b338f40a38051011d013e0168e3d004609741308147009e014611e803e809f00b412e887b0c76032c08d819880970e5c0e981ae809301041a78e7d08f6055c011804780a60432020c02d007a15c42b9838f02c20d3c02087ed0b09010671e80d900460fa40a3825d0daa195c2c681fb011900f60168023006e00d401e805300fa0de40bf83970db21e1409e831d0c7609140aa80f6807b00b41cb81b500fa0de40bf8037008200f420a817d0142091443681af0a6a03dc019823d024d010600d8035005a01f41bc817f072e00dc01187c1008212e404a82450c3614d4019823d00ca18ea020c02d0f8201f41bc83971c7a008c06184af007a01ac07d81f9047a051c01fc469018900f601a80370046014a016c02d006a0dfc0168023004200941088cd71a22067414f813b046208b43b8875b17860f1c685402d804233e401682b119ad00b601080278036340a011c335004e3a2c010802306fe343401680671a221ad4414801b00f233e404e8575007a006c14f817113861a74682403d803615d404e803c804f006c010802306fe343401680250212065401a823519f215bc2098185004e344404e857502e200f603c82a313861a7466c40278b42086a011c01b00ce014471e81e5004e012402080d9008e0c6401184bb061620a4237802900560c844f3402b8036366c03c86b5013a10f41548d9f1382270c4dd869d0c6a3682014c01b0ace1882011ce3d0092212c033810d0046046c0cb80cb01b9009e0338397032a18ec11a8e4b004e12bc12d8068804f01441cb807d007e05fc01b8e3d1096008c08d802701ee3944043402781d601d430d4023833601cc062401b814e006c01180248037008c00b80591a161804011801701d2343402c80a70052006c2e784ab06ca0acc29284e7004e33e402784d305aa344403c829d02d21a744de89b501160d6c5de40278726006c07480268053005c01440278046029c0128601004d00a666b8023807a00a412c825d004600ac0c0823d030d00ae01e802300c21804014825904ba02440688764805300f40748601035a06dc4d5803d0bb21fba011c02300ba00f408c80e90c02012c014848701c900a601181fd00da2b6c48c803d00c20464074860100961b640bc801b0052029c18d817700ba16ac03785090af601ac1f6802a80df008c0fe806d15b600f4030801b00b2046402e802900fe029c18d81770b561804044846100dd01fe0968d1e8053008c48c805d007a046407486010096))) (q (q (ReplayFast.packedGroup 4 0x1468e4011800e34b2005c01b001e00042158c8b169a34fc5e9805b084635241dd868d1a6d000600080670013068c00140018036003c0038003000a00442bc85710012005c00580010246026c32580bb009a14142c785911c7a1ec407d8e4b0db2398401181af015611bc012824305f20fb401086990a4e367a00bc31f047a0544062400b8006002c0e4800304721d92005c0030022002418b8319001608c4013400b862e003c0628017033601cc005401786320c5c00180110012163c01382311d8a1f2a004c5790342090423e831501a603042c880088023003c001801101a2007c0db863b002e09047058351018a028c00187f10929005e001801101a2007c31d81b7036a003c0038005002e08c40c880270246392c05d804d01f6163c05584050832054c3e54027800a000c003800f0046177401386430043006c642831b169234ac0108d30804f006c00780030bba001c00280250c860c6c69f85131a91009600d80e68047006c0018005004615546b78c991a4621ec1d6848f0fb23b0c6bd4023800e00146af401f800606ac00180050022069400b823901a2007c17a8764803f000c0fd808e802f006c05183070071004600780e10005003e4258002800f1284001800f0036000c05c8011002e026c0028993000e348c0b585811d26) (ReplayFast.packedGroup 3 0x2c4000800f000e001414e800d16aa2f6c04b8c3e801b00040078007000604040068afd164e00740218b68801b003400780030bba0472006c003001202c40008007173e00c400e8c528013006c0038d93004600040078007000a13cc0048017179e2d244e981c08013008c00380010006001414e800d17b604045d880091186187447e823d0e7603d4740400d853a008c27980070006003c0028ee5004a2d546b0800d028e02cc18a801500123252012c4f300060f541a34023803600040038003000a356c6c38beb1a52040400e8ca30086362a010c01b17122dec5b882e90b460ce405b8b86803f00340ba4017800e)) (q (ReplayFast.packedGroup 2 0x351a002c009000a348a004c0070002003c001800500122f845ad8019053a007a004c0070b2a003c00185dd001200341c98020801b006c004800f16f6002400780030bba001c0878b708013001c00c800f0296000a003c01b0002003c0038005001202c40068d5d02162d9462780130fc234aa006c0110012) (ReplayFast.packedGroup 0 0x1e00245a680050012001c000800300162f4c31c8401028e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28289 : (runProg 6 (evenMask 217) (s28289,get4 s28289 0) p28289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h52 h57 h66 h67 h74 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s28289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1195 u85 85),Z5871,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2009 119),(R (R Z7016 u52 52) u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z295 u66 66),Z4854,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1444 96),(R (R Z6426 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2180 74),Z7330,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3132⟩,⟨⟨Z529,Z5158,Z529,Z529⟩,⟨Z1624,Z6724,Z1624,Z1624⟩,⟨Z2338,Z7611,Z2338,Z2338⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5537,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,Z6867,Z1853,Z1853⟩,⟨(R u112 Z2481 112),Z7766,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1242 96),Z6022,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),(R (R Z7062 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2988⟩,⟨⟨Z342,Z5003,Z342,Z342⟩,⟨(R u13 Z1485 13),(R Z6524 u89 89),(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2226,Z7361,Z2226,Z2226⟩,Z3167⟩,⟨⟨(R Z560 u67 67),Z5213,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1649 96),Z6747,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R Z7690 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3395⟩,⟨⟨(R u51 Z955 51),Z5704,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1905,Z6893,Z1905,Z1905⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7789,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3660⟩⟩,⟨⟨⟨Z187,Z4232,Z187,Z187⟩,⟨(R u82 (R u74 Z1353 74) 82),Z6094,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2084,Z7129,Z2084,Z2084⟩,(R Z3022 u57 57)⟩,⟨⟨Z378,Z5068,Z378,Z378⟩,⟨(R u32 Z1534 32),(R (R Z6580 u52 52) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),(R (R Z7383 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3234⟩,⟨⟨(R u13 Z634 13),Z5262,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1730,Z6815,Z1730,Z1730⟩,⟨(R u48 Z2408 48),(R Z7713 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3452⟩,⟨⟨(R u82 Z1029 82),Z5744,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1937,Z6964,Z1937,Z1937⟩,⟨Z2776,(R (R Z7822 u52 52) u116 116),Z2776,Z2776⟩,Z3704⟩⟩,⟨⟨⟨Z263,Z4756,Z263,Z263⟩,⟨Z1406,Z6254,Z1406,Z1406⟩,⟨Z2136,Z7153,Z2136,Z2136⟩,Z3056⟩,⟨⟨(R u74 Z492 74),Z5122,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1576 32),(R (R Z6664 u52 52) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z7589,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u13 Z738 13),Z5306,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1787 u33 33),Z6847,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2461 48),Z7736,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3525⟩,⟨⟨(R u82 Z1138 82),Z5813,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1969,(R (R Z6995 u52 52) u116 116),Z1969,Z1969⟩,(R u119 (R Z2835 u115 115) 119),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1212 32),(R (R Z5930 u52 52) u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2015 119),(R (R Z7024 u52 52) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2958⟩,⟨⟨Z300,Z4900,Z300,Z300⟩,⟨(R u96 Z1451 96),Z6442,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,(R Z7346 u89 89),Z2192,Z2192⟩,Z3145⟩,⟨⟨(R Z534 u9 9),Z5167,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1632 32),Z6729,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2345 u77 77),Z7617,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5624,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1866,(R (R Z6872 u52 52) u116 116),Z1866,Z1866⟩,⟨(R u112 Z2485 112),(R (R Z7770 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩⟩,⟨⟨⟨Z146,Z3880,Z146,Z146⟩,⟨Z1255,Z6050,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z7100,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2996 u114 114)⟩,⟨⟨(R Z351 u67 67),Z5015,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6532 u89 89),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2230,Z7365,Z2230,Z2230⟩,Z3180⟩,⟨⟨Z565,Z5236,Z565,Z565⟩,⟨(R u96 Z1653 96),Z6772,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),(R Z7697 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3427⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5712,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1919,Z6898,Z1919,Z1919⟩,⟨Z2748,(R (R Z7797 u52 52) u116 116),Z2748,Z2748⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4492,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1372,(R Z6126 u89 89),Z1372,Z1372⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7134,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3032⟩,⟨⟨Z391,Z5072,Z391,Z391⟩,⟨(R u96 Z1548 96),(R (R Z6606 u52 52) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z7391,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3250⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6830 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R (R (R Z7720 u52 52) u89 89) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3460⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5752,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1953,Z6969,Z1953,Z1953⟩,⟨(R Z2783 u114 114),(R (R Z7834 u52 52) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3712⟩⟩,⟨⟨⟨Z267,Z4773,Z267,Z267⟩,⟨(R Z1410 u89 89),(R (R Z6272 u52 52) u116 116),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2162 u10 10),(R (R Z7160 u52 52) u116 116),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3099 u116 116)⟩,⟨⟨(R u74 Z501 74),Z5137,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1580 32),(R (R Z6670 u52 52) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u13 Z2302 13),Z7597,(R u13 Z2302 13),(R u13 Z2302 13)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z743,Z5389,Z743,Z743⟩,⟨(R (R Z1815 u67 67) u115 115),Z6851,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),(R (R Z7742 u52 52) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3536⟩,⟨⟨Z1148,Z5830,Z1148,Z1148⟩,⟨Z1974,Z7000,Z1974,Z1974⟩,Z2840,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1219 32),Z5956,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2019 119),Z7034,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z320,Z4915,Z320,Z320⟩,⟨Z1466,(R Z6498 u89 89),Z1466,Z1466⟩,⟨Z2205,(R Z7351 u89 89),Z2205,Z2205⟩,Z3152⟩,⟨⟨Z542,Z5183,Z542,Z542⟩,⟨(R u32 Z1640 32),(R Z6737 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),(R (R Z7622 u52 52) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3378⟩,⟨⟨(R u82 Z920 82),Z5660,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1870 u116 116),Z6877,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2518 113),Z7775,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1307,Z6074,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z7105,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u51 Z3004 51)⟩,⟨⟨Z356,Z5059,Z356,Z356⟩,⟨Z1519,Z6552,Z1519,Z1519⟩,⟨Z2234,Z7370,Z2234,Z2234⟩,Z3189⟩,⟨⟨(R u74 Z593 74),Z5249,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1657 96),Z6777,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),(R Z7702 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3436⟩,⟨⟨Z989,Z5720,Z989,Z989⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7805 u52 52) u116 116),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,(R (R Z6146 u52 52) u116 116),Z1376,Z1376⟩,⟨Z2121,(R (R Z7139 u52 52) u116 116),Z2121,Z2121⟩,Z3041⟩,⟨⟨Z405,Z5090,Z405,Z405⟩,⟨(R u96 Z1558 96),(R (R Z6630 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),(R Z7579 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u74 Z714 74),Z5280,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6837 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2433 112),(R Z7725 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3510⟩,⟨⟨Z1095,Z5778,Z1095,Z1095⟩,⟨Z1957,(R Z6985 u89 89),Z1957,Z1957⟩,⟨(R u119 Z2821 119),(R (R Z7841 u52 52) u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3724⟩⟩,⟨⟨⟨Z277,Z4779,Z277,Z277⟩,⟨(R u32 Z1419 32),Z6284,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,Z7170,Z2167,Z2167⟩,Z3105⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5141,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1600 96),Z6688,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z7602,Z2312,Z2312⟩,Z3321⟩,⟨⟨Z768,Z5459,Z768,Z768⟩,⟨Z1822,(R (R Z6857 u52 52) u116 116),Z1822,Z1822⟩,⟨(R u112 Z2473 112),Z7749,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3557⟩,⟨⟨(R u21 Z1162 21),Z5849,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1990,Z7004,Z1990,Z1990⟩,(R u119 Z2869 119),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3872,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1235 96),Z6002,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2023 119),(R Z7057 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2979⟩,⟨⟨(R Z326 u5 5),Z4931,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 (R u13 Z1480 13) 21),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2218,(R (R Z7356 u52 52) u116 116),Z2218,Z2218⟩,Z3157⟩,⟨⟨Z550,Z5189,Z550,Z550⟩,⟨(R u96 Z1645 96),Z6741,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),Z7631,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3385⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5679,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6888,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7782 u52 52) u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3641⟩⟩,⟨⟨⟨Z165,Z4124,Z165,Z165⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6084,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u112 Z2073 112),(R (R (R Z7122 u52 52) u89 89) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3009⟩,⟨⟨Z365,Z5064,Z365,Z365⟩,⟨(R u32 Z1523 32),Z6574,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2238,(R (R Z7377 u52 52) u116 116),Z2238,Z2238⟩,Z3208⟩,⟨⟨Z616,Z5258,Z616,Z616⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6810,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),(R Z7709 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3446⟩,⟨⟨(R u82 Z1018 82),Z5733,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1930,Z6931,Z1930,Z1930⟩,⟨Z2769,Z7817,Z2769,Z2769⟩,Z3697⟩⟩,⟨⟨⟨Z259,Z4734,Z259,Z259⟩,⟨Z1395,Z6166,Z1395,Z1395⟩,⟨Z2131,(R (R Z7146 u52 52) u116 116),Z2131,Z2131⟩,(R Z3049 u115 115)⟩,⟨⟨(R u74 Z486 74),Z5100,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1570,Z6646,Z1570,Z1570⟩,⟨(R u112 Z2275 112),(R Z7583 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3264⟩,⟨⟨Z724,Z5298,Z724,Z724⟩,⟨(R u51 Z1775 51),Z6841,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2437 112),(R Z7732 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3519⟩,⟨⟨(R u21 Z1105 21),Z5788,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1963,(R Z6991 u89 89),Z1963,Z1963⟩,(R u119 Z2828 119),Z3760⟩⟩,⟨⟨⟨Z287,Z4811,Z287,Z287⟩,⟨(R u32 Z1430 32),Z6410,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2172 74),Z7323,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3121⟩,⟨⟨Z517,Z5145,Z517,Z517⟩,⟨(R u96 Z1605 96),Z6718,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,(R (R Z7606 u52 52) u116 116),Z2326,Z2326⟩,Z3326⟩,⟨⟨(R Z773 u77 77),Z5480,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1845,Z6862,Z1845,Z1845⟩,⟨(R u112 Z2477 112),(R (R Z7757 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3564⟩,⟨⟨Z1191,Z5864,Z1191,Z1191⟩,⟨(R Z2002 u55 55),Z7011,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u113 Z2921 113),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3859,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1201,Z5872,Z1201,Z1201⟩,⟨Z2010,Z7017,Z2010,Z2010⟩,(R u113 Z2936 113)⟩,⟨⟨(R Z296 u66 66),Z4856,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z6427 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2182 74),Z7331,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3133⟩,⟨⟨Z530,Z5160,Z530,Z530⟩,⟨(R u32 Z1628 32),(R (R Z6725 u52 52) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,(R (R Z7612 u52 52) u116 116),Z2342,Z2342⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5583,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1857,Z6868,Z1857,Z1857⟩,⟨(R u112 Z2482 112),Z7767,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1244 96),Z6030,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z7067,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2991⟩,⟨⟨(R Z347 u67 67),Z5005,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 (R u13 Z1486 13) 21),(R Z6526 u89 89),(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2227,Z7362,Z2227,Z2227⟩,Z3175⟩,⟨⟨(R Z562 u67 67),Z5217,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1650 96),Z6766,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7691 u52 52) u89 89) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3397⟩,⟨⟨(R u51 Z956 51),Z5706,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1906,Z6894,Z1906,Z1906⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7790,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4236,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1360,Z6098,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z7130,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3026⟩,⟨⟨Z379,Z5069,Z379,Z379⟩,⟨(R u32 Z1535 32),Z6584,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),(R (R Z7385 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5263,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6816,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z7715 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3454⟩,⟨⟨(R Z1040 u116 116),Z5745,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1943,(R (R Z6965 u52 52) u116 116),Z1943,Z1943⟩,⟨Z2780,Z7825,Z2780,Z2780⟩,Z3706⟩⟩,⟨⟨⟨Z264,Z4757,Z264,Z264⟩,⟨(R Z1407 u89 89),Z6258,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2141,Z7155,Z2141,Z2141⟩,Z3075⟩,⟨⟨(R u74 Z495 74),Z5127,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1577 32),(R (R Z6665 u52 52) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z7590,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u13 Z739 13),Z5309,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1796,Z6848,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z7738,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3528⟩,⟨⟨(R u82 Z1139 82),Z5814,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1970,Z6996,Z1970,Z1970⟩,(R u119 (R Z2836 u115 115) 119),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3863,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u32 Z1215 32),Z5942,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,(R (R Z7025 u52 52) u116 116),Z2016,Z2016⟩,Z2959⟩,⟨⟨Z308,Z4904,Z308,Z308⟩,⟨(R u96 Z1452 96),Z6444,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2201,(R (R (R Z7347 u52 52) u89 89) u116 116),Z2201,Z2201⟩,Z3147⟩,⟨⟨(R Z538 u9 9),Z5173,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1633 32),Z6730,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2346 u77 77),(R (R Z7618 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5649,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1867 u116 116),(R (R Z6873 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2487 112),Z7771,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3618⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6058 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R (R Z7101 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2997 u114 114)⟩,⟨⟨(R Z352 u67 67),Z5028,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6546 u52 52) u116 116),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2231,Z7367,Z2231,Z2231⟩,Z3181⟩,⟨⟨(R Z588 u10 10),Z5242,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1654 96),(R (R Z6773 u52 52) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),(R Z7698 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3432⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5713,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1920,Z6900,Z1920,Z1920⟩,⟨Z2749,Z7801,Z2749,Z2749⟩,Z3668⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4512,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1373,Z6130,Z1373,Z1373⟩,⟨Z2110,Z7135,Z2110,Z2110⟩,Z3035⟩,⟨⟨Z392,Z5073,Z392,Z392⟩,⟨(R u96 Z1549 96),(R (R Z6608 u52 52) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z7396,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u13 Z679 13),Z5267,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1749,(R Z6832 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2430 112),(R (R (R Z7721 u52 52) u89 89) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3462⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5757,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1954,Z6970,Z1954,Z1954⟩,⟨(R Z2785 u114 114),(R (R Z7835 u52 52) u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3715⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4774,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1412 u89 89),Z6274,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2164,(R (R Z7161 u52 52) u116 116),Z2164,Z2164⟩,Z3101⟩,⟨⟨(R u74 Z504 74),Z5138,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1581 32),(R (R Z6672 u52 52) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u13 Z2305 13),Z7598,(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3317⟩,⟨⟨Z744,Z5414,Z744,Z744⟩,⟨(R (R Z1817 u67 67) u115 115),Z6853,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2469 48),Z7746,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3540⟩,⟨⟨(R u21 Z1149 21),Z5831,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1976,Z7001,Z1976,Z1976⟩,(R Z2864 u55 55),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3869,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1221 32),Z5966,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2020 119),Z7035,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R Z321 u5 5),Z4916,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u21 (R u13 Z1474 13) 21),(R Z6500 u89 89),(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2209,(R Z7352 u89 89),Z2209,Z2209⟩,Z3153⟩,⟨⟨Z544,Z5184,Z544,Z544⟩,⟨(R u32 Z1642 32),Z6738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z7624,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3380⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5662,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1871,Z6881,Z1871,Z1871⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z7776 u52 52) u116 116),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3635⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨(R (R Z1328 u10 10) u18 18),Z6076,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u112 Z2067 112),(R Z7118 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3006⟩,⟨⟨Z357,Z5060,Z357,Z357⟩,⟨(R u32 Z1520 32),Z6558,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2235,(R (R Z7371 u52 52) u116 116),Z2235,Z2235⟩,Z3205⟩,⟨⟨(R u74 Z595 74),Z5252,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1658 96),Z6778,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),(R Z7704 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3437⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5727,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1925,Z6924,Z1925,Z1925⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7806 u52 52) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4692,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1381,(R (R Z6148 u52 52) u116 116),Z1381,Z1381⟩,⟨Z2125,Z7140,Z2125,Z2125⟩,Z3044⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5091,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1559 96),(R (R Z6632 u52 52) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),(R Z7580 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u74 Z715 74),Z5284,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6838 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),(R Z7726 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3512⟩,⟨⟨(R u21 Z1098 21),Z5779,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1958,(R (R (R Z6986 u52 52) u89 89) u116 116),Z1958,Z1958⟩,⟨(R u119 Z2822 119),(R (R Z7842 u52 52) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3756⟩⟩,⟨⟨⟨Z281,Z4801,Z281,Z281⟩,⟨(R u32 Z1420 32),Z6286,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2169 74),Z7171,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3108⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5142,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1601 96),Z6708,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u13 Z2313 13),Z7603,(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3323⟩,⟨⟨Z769,Z5460,Z769,Z769⟩,⟨Z1831,Z6858,Z1831,Z1831⟩,⟨(R u112 Z2474 112),Z7752,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3559⟩,⟨⟨(R Z1173 u55 55),Z5859,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1992,Z7006,Z1992,Z1992⟩,(R u119 Z2870 119),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1236 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z7059,Z2025,Z2025⟩,Z2982⟩,⟨⟨Z328,Z4932,Z328,Z328⟩,⟨(R u13 Z1482 13),(R (R (R Z6511 u52 52) u89 89) u116 116),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2219,Z7357,Z2219,Z2219⟩,Z3158⟩,⟨⟨Z554,Z5192,Z554,Z554⟩,⟨(R u96 Z1646 96),(R (R Z6742 u52 52) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),Z7632,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3392⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5692,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6890 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7784 u52 52) u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3651⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,⟨(R u82 Z1348 82),Z6090,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2074 112),(R Z7123 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u51 Z3016 51)⟩,⟨⟨Z372,Z5065,Z372,Z372⟩,⟨(R u32 Z1531 32),Z6576,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2239,Z7378,Z2239,Z2239⟩,Z3210⟩,⟨⟨(R u13 Z621 13),Z5259,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6811,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R Z7710 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3447⟩,⟨⟨Z1021,Z5738,Z1021,Z1021⟩,⟨Z1931,(R Z6960 u89 89),Z1931,Z1931⟩,⟨Z2770,(R (R Z7818 u52 52) u116 116),Z2770,Z2770⟩,Z3699⟩⟩,⟨⟨⟨Z260,Z4739,Z260,Z260⟩,⟨Z1403,Z6168,Z1403,Z1403⟩,⟨Z2133,Z7147,Z2133,Z2133⟩,(R Z3050 u115 115)⟩,⟨⟨(R u74 Z488 74),Z5104,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1573 32),Z6648,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),(R Z7585 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u13 Z735 13),Z5303,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u51 Z1782 51),(R (R Z6842 u52 52) u116 116),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2456 48),Z7733,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3521⟩,⟨⟨(R Z1121 u18 18),Z5800,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1966,Z6992,Z1966,Z1966⟩,(R u119 Z2829 119),Z3761⟩⟩,⟨⟨⟨Z289,Z4843,Z289,Z289⟩,⟨(R u32 Z1431 32),Z6414,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),Z7325,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z518,Z5146,Z518,Z518⟩,⟨(R u96 Z1606 96),(R Z6720 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,Z7607,Z2329,Z2329⟩,Z3327⟩,⟨⟨(R Z774 u77 77),Z5501,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1846,(R (R Z6863 u52 52) u116 116),Z1846,Z1846⟩,⟨(R u112 Z2478 112),(R (R Z7758 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3566⟩,⟨⟨(R u119 Z1192 119),Z5865,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2004,Z7013,Z2004,Z2004⟩,(R u113 Z2924 113),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1203 32),Z5879,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2013 119),Z7019,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z2942 u89 89)⟩,⟨⟨(R Z298 u66 66),Z4875,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1446 96),(R (R Z6428 u52 52) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,(R Z7344 u89 89),Z2183,Z2183⟩,Z3134⟩,⟨⟨Z531,Z5163,Z531,Z531⟩,⟨(R u32 Z1629 32),Z6726,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2343 u77 77),Z7613,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5597,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1859,(R (R Z6869 u52 52) u116 116),Z1859,Z1859⟩,⟨(R u112 Z2483 112),Z7768,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1245 96),Z6038,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z7096 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2993 u114 114)⟩,⟨⟨(R Z348 u67 67),Z5006,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6528 u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2228,Z7363,Z2228,Z2228⟩,Z3176⟩,⟨⟨(R Z563 u67 67),Z5224,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1651 96),(R Z6768 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),(R Z7692 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3399⟩,⟨⟨(R Z957 u17 17),Z5707,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1911,(R (R Z6895 u52 52) u116 116),Z1911,Z1911⟩,⟨(R u113 Z2724 113),Z7795,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4400,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1363,Z6106,Z1363,Z1363⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7131 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3029⟩,⟨⟨Z380,Z5070,Z380,Z380⟩,⟨(R u96 Z1546 96),Z6594,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),(R (R Z7386 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5264,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6817,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z7717 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3455⟩,⟨⟨(R u21 Z1044 21),Z5746,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1950,Z6966,Z1950,Z1950⟩,⟨(R Z2781 u114 114),Z7826,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3708⟩⟩,⟨⟨⟨Z265,Z4763,Z265,Z265⟩,⟨(R Z1408 u89 89),Z6262,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2144,Z7156,Z2144,Z2144⟩,(R Z3077 u52 52)⟩,⟨⟨(R u74 Z497 74),Z5132,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1578 32),(R (R Z6666 u52 52) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R (R Z7591 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u13 Z740 13),Z5362,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R Z1812 u115 115),Z6849,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2465 48),Z7740,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3531⟩,⟨⟨(R u82 Z1140 82),Z5815,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1971,Z6998,Z1971,Z1971⟩,(R u119 (R Z2838 u115 115) 119),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1216 32),Z5951,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2017 119),(R (R Z7026 u52 52) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2965⟩,⟨⟨Z309,Z4909,Z309,Z309⟩,⟨(R u96 Z1456 96),Z6446,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R Z7348 u89 89),Z2203,Z2203⟩,Z3150⟩,⟨⟨Z539,Z5176,Z539,Z539⟩,⟨(R u32 Z1636 32),Z6732,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2347 u77 77),(R (R Z7620 u52 52) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3372⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5652,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1868 u116 116),Z6875,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2515 113),Z7773,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨Z154,Z3882,Z154,Z154⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6062,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z7102,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2998 u114 114)⟩,⟨⟨Z353,Z5053,Z353,Z353⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z6548 u52 52) u116 116),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2232,Z7368,Z2232,Z2232⟩,Z3182⟩,⟨⟨Z590,Z5247,Z590,Z590⟩,⟨(R u96 Z1655 96),Z6774,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7699 u52 52) u89 89) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5715,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1922,Z6919,Z1922,Z1922⟩,⟨Z2750,Z7802,Z2750,Z2750⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,Z6134,Z1374,Z1374⟩,⟨Z2112,Z7136,Z2112,Z2112⟩,Z3037⟩,⟨⟨Z403,Z5077,Z403,Z403⟩,⟨(R u96 Z1556 96),Z6620,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),Z7397,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u119 Z3252 119)⟩,⟨⟨(R u13 Z680 13),Z5271,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R Z1759 u114 114),(R (R (R Z6833 u52 52) u89 89) u116 116),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2431 112),(R (R (R Z7722 u52 52) u89 89) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3465⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5759,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1955,(R Z6982 u89 89),Z1955,Z1955⟩,⟨(R Z2786 u114 114),(R (R Z7836 u52 52) u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3716⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4775,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1414 32),Z6276,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2165,(R (R Z7162 u52 52) u116 116),Z2165,Z2165⟩,(R Z3103 u116 116)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5139,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1582 32),Z6680,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u13 Z2310 13),(R (R Z7599 u52 52) u116 116),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3318⟩,⟨⟨Z749,Z5453,Z749,Z749⟩,⟨Z1818,Z6855,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z7747,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3553⟩,⟨⟨(R u21 Z1151 21),Z5834,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1977,Z7002,Z1977,Z1977⟩,(R (R Z2865 u52 52) u55 55),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3870,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1229 96),Z5990,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z7036,Z2021,Z2021⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R Z322 u5 5),Z4926,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u13 Z1476 13),(R Z6506 u89 89),(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2212,Z7353,Z2212,Z2212⟩,Z3155⟩,⟨⟨Z545,Z5185,Z545,Z545⟩,⟨(R u96 Z1643 96),Z6739,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),Z7625,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3382⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5666,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1873,Z6882,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7779,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3637⟩⟩,⟨⟨⟨Z161,Z4028,Z161,Z161⟩,⟨(R Z1330 u10 10),(R (R Z6078 u52 52) u116 116),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2070 112),(R Z7119 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u51 Z3007 51)⟩,⟨⟨Z359,Z5061,Z359,Z359⟩,⟨(R u32 Z1521 32),Z6560,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2236,Z7375,Z2236,Z2236⟩,Z3206⟩,⟨⟨Z600,Z5253,Z600,Z600⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6807 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),(R Z7705 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3439⟩,⟨⟨(R u82 Z1016 82),Z5730,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1927,Z6925,Z1927,Z1927⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7807 u52 52) u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3684⟩⟩,⟨⟨⟨Z247,Z4720,Z247,Z247⟩,⟨Z1385,Z6158,Z1385,Z1385⟩,⟨Z2128,Z7142,Z2128,Z2128⟩,(R Z3046 u115 115)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5093,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1560 96),Z6636,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),(R Z7581 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3256⟩,⟨⟨(R u74 Z716 74),Z5287,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1765,Z6839,Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R Z7730 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3515⟩,⟨⟨(R u21 Z1099 21),Z5784,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1959,(R Z6987 u89 89),Z1959,Z1959⟩,⟨(R u119 Z2823 119),Z7846,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3758⟩⟩,⟨⟨⟨Z282,Z4802,Z282,Z282⟩,⟨(R u32 Z1425 32),Z6288,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,Z7172,Z2170,Z2170⟩,Z3109⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5143,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1603 96),Z6713,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u13 Z2314 13),Z7604,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3324⟩,⟨⟨(R Z771 u77 77),Z5462,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1839 u52 52),Z6860,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2475 112),Z7753,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3560⟩,⟨⟨Z1180,Z5860,Z1180,Z1180⟩,⟨(R Z1998 u55 55),Z7009,(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R u119 Z2876 119),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z7060,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2984⟩,⟨⟨Z336,Z4992,Z336,Z336⟩,⟨(R u21 (R u13 Z1483 13) 21),(R (R (R Z6512 u52 52) u89 89) u116 116),(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2223,Z7359,Z2223,Z2223⟩,Z3163⟩,⟨⟨Z557,Z5203,Z557,Z557⟩,⟨(R u96 Z1647 96),Z6745,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),(R Z7688 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3393⟩,⟨⟨Z936,Z5697,Z936,Z936⟩,⟨Z1899,Z6891,Z1899,Z1899⟩,⟨(R u113 Z2712 113),(R (R Z7785 u52 52) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3653⟩⟩,⟨⟨⟨Z185,Z4172,Z185,Z185⟩,⟨(R u82 (R u74 Z1350 74) 82),Z6092,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u112 Z2076 112),(R Z7127 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u51 Z3017 51)⟩,⟨⟨Z374,Z5066,Z374,Z374⟩,⟨(R u32 Z1532 32),(R (R Z6578 u52 52) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2240,Z7381,Z2240,Z2240⟩,Z3211⟩,⟨⟨(R u13 Z622 13),Z5260,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1712,(R (R Z6812 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R Z7711 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3449⟩,⟨⟨Z1023,Z5741,Z1023,Z1023⟩,⟨Z1932,Z6962,Z1932,Z1932⟩,⟨Z2774,(R (R Z7820 u52 52) u116 116),Z2774,Z2774⟩,Z3701⟩⟩,⟨⟨⟨Z261,Z4745,Z261,Z261⟩,⟨Z1404,Z6242,Z1404,Z1404⟩,⟨Z2134,Z7151,Z2134,Z2134⟩,(R Z3051 u115 115)⟩,⟨⟨(R u74 Z489 74),Z5110,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1574 32),Z6650,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),(R Z7586 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u13 Z736 13),Z5304,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u51 Z1784 51),Z6845,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2457 48),Z7734,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3522⟩,⟨⟨(R u82 Z1133 82),Z5801,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1967,Z6993,Z1967,Z1967⟩,(R u119 Z2833 119),Z3762⟩⟩,⟨⟨⟨Z293,Z4848,Z293,Z293⟩,⟨(R u32 Z1432 32),Z6422,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),(R (R Z7326 u52 52) u116 116),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z519,Z5147,Z519,Z519⟩,⟨(R u96 Z1607 96),Z6722,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z7609,Z2332,Z2332⟩,Z3328⟩,⟨⟨Z775,Z5505,Z775,Z775⟩,⟨Z1848,Z6864,Z1848,Z1848⟩,⟨(R u112 Z2479 112),Z7761,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3572⟩,⟨⟨(R u119 Z1193 119),Z5868,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2006 119),Z7014,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2927 113),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1209 32),Z5883,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z7021,Z2014,Z2014⟩,Z2946⟩,⟨⟨(R Z299 u66 66),Z4895,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1450 96),Z6432,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,(R Z7345 u89 89),Z2189,Z2189⟩,Z3143⟩,⟨⟨Z532,Z5164,Z532,Z532⟩,⟨(R u32 Z1631 32),Z6728,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2344 u77 77),Z7616,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5603,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1865 u116 116),(R (R Z6871 u52 52) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2484 112),Z7769,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u96 Z1247 96),Z6040,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z7097,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2994 u114 114)⟩,⟨⟨(R Z349 u67 67),Z5007,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6530 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2229,(R (R Z7364 u52 52) u116 116),Z2229,Z2229⟩,Z3179⟩,⟨⟨(R Z564 u67 67),Z5230,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1652 96),Z6770,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R Z7696 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3424⟩,⟨⟨Z967,Z5708,Z967,Z967⟩,⟨Z1918,Z6896,Z1918,Z1918⟩,⟨Z2734,Z7796,Z2734,Z2734⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4404,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1364,Z6120,Z1364,Z1364⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7132,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3031⟩,⟨⟨Z386,Z5071,Z386,Z386⟩,⟨(R u96 Z1547 96),Z6604,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),(R (R Z7387 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5265,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6829 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R (R Z7718 u52 52) u89 89) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3456⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5749,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1951,Z6968,Z1951,Z1951⟩,⟨(R Z2782 u114 114),Z7831,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3710⟩⟩,⟨⟨⟨Z266,Z4769,Z266,Z266⟩,⟨(R Z1409 u89 89),Z6266,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2159 u10 10),(R (R Z7158 u52 52) u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3078 u52 52)⟩,⟨⟨(R u74 Z498 74),Z5133,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1579 32),(R (R Z6668 u52 52) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z7595,Z2295,Z2295⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z741,Z5368,Z741,Z741⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6850 u52 52) u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z7741,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3533⟩,⟨⟨(R Z1145 u85 85),Z5816,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1972,Z6999,Z1972,Z1972⟩,(R u119 (R Z2839 u115 115) 119),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1218 32),Z5954,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z7029,Z2018,Z2018⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z310,Z4910,Z310,Z310⟩,⟨(R u96 Z1457 96),(R Z6494 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,(R Z7350 u89 89),Z2204,Z2204⟩,Z3151⟩,⟨⟨Z541,Z5178,Z541,Z541⟩,⟨(R u32 Z1638 32),Z6735,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2348,(R (R Z7621 u52 52) u116 116),Z2348,Z2348⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5658,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1869 u116 116),Z6876,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2516 113),Z7774,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨Z156,Z3884,Z156,Z156⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6066,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z7104,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2999⟩,⟨⟨Z354,Z5058,Z354,Z354⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6550,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2233,Z7369,Z2233,Z2233⟩,Z3184⟩,⟨⟨(R Z591 u10 10),Z5248,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1656 96),Z6776,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),(R Z7700 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5716,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1923,(R Z6921 u89 89),Z1923,Z1923⟩,⟨Z2754,(R (R Z7803 u52 52) u116 116),Z2754,Z2754⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1375,Z6142,Z1375,Z1375⟩,⟨Z2115,Z7138,Z2115,Z2115⟩,Z3038⟩,⟨⟨Z404,Z5083,Z404,Z404⟩,⟨(R u96 Z1557 96),(R (R Z6629 u52 52) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),(R Z7578 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3253⟩,⟨⟨(R Z697 u10 10),Z5272,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6836 u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),(R Z7724 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5760,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1956,(R Z6983 u89 89),Z1956,Z1956⟩,⟨(R u119 Z2817 119),(R (R Z7840 u52 52) u116 116),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3719⟩⟩,⟨⟨⟨Z276,Z4778,Z276,Z276⟩,⟨(R u32 Z1418 32),Z6282,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2166 74),Z7164,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z3104 u116 116)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5140,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1599 96),Z6684,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u13 Z2311 13),Z7600,(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3319⟩,⟨⟨Z767,Z5455,Z767,Z767⟩,⟨Z1820,Z6856,Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R (R Z7748 u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3555⟩,⟨⟨(R u21 Z1160 21),Z5835,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1981,(R (R Z7003 u52 52) u116 116),Z1981,Z1981⟩,(R Z2866 u52 52),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3871,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1232 96),Z5994,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2022 119),Z7055,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2978⟩,⟨⟨(R Z323 u5 5),Z4927,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1477 21),(R (R (R Z6509 u52 52) u89 89) u116 116),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2217,Z7355,Z2217,Z2217⟩,Z3156⟩,⟨⟨Z548,Z5186,Z548,Z548⟩,⟨(R u96 Z1644 96),Z6740,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),Z7630,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3384⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5671,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6883,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7781,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3639⟩⟩,⟨⟨⟨Z164,Z4032,Z164,Z164⟩,⟨(R (R Z1333 u10 10) u18 18),(R (R Z6080 u52 52) u116 116),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u112 Z2071 112),(R Z7121 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u51 Z3008 51)⟩,⟨⟨Z360,Z5062,Z360,Z360⟩,⟨(R u32 Z1522 32),Z6566,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,Z7376,Z2237,Z2237⟩,Z3207⟩,⟨⟨(R u74 Z607 74),Z5257,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6808,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),(R (R (R Z7706 u52 52) u89 89) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3445⟩,⟨⟨(R u82 Z1017 82),Z5731,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1929,(R (R Z6926 u52 52) u116 116),Z1929,Z1929⟩,⟨Z2763,Z7811,Z2763,Z2763⟩,Z3688⟩⟩,⟨⟨⟨Z258,Z4732,Z258,Z258⟩,⟨Z1394,Z6160,Z1394,Z1394⟩,⟨Z2130,Z7145,Z2130,Z2130⟩,(R Z3047 u115 115)⟩,⟨⟨(R u65 Z447 65),Z5097,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1561 96),Z6644,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z7582 u52 52) u89 89) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3260⟩,⟨⟨(R Z721 u77 77),Z5293,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u51 Z1773 51),Z6840,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2436 112),(R Z7731 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3517⟩,⟨⟨(R u21 Z1104 21),Z5785,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1960,(R Z6989 u89 89),Z1960,Z1960⟩,(R u119 Z2827 119),Z3759⟩⟩,⟨⟨⟨Z283,Z4810,Z283,Z283⟩,⟨(R u32 Z1426 32),Z6290,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2171 74),(R Z7321 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3115⟩,⟨⟨Z512,Z5144,Z512,Z512⟩,⟨(R u96 Z1604 96),Z6715,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u13 Z2315 13),Z7605,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3325⟩,⟨⟨(R Z772 u77 77),Z5463,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1844 u52 52),Z6861,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2476 112),(R (R Z7754 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3561⟩,⟨⟨(R u119 Z1181 119),Z5862,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1999,(R (R Z7010 u52 52) u116 116),Z1999,Z1999⟩,(R Z2892 u116 116),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1241 96),Z6020,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z7061,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2985⟩,⟨⟨Z341,Z5001,Z341,Z341⟩,⟨(R u21 Z1484 21),(R Z6516 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2224,Z7360,Z2224,Z2224⟩,Z3165⟩,⟨⟨(R Z559 u67 67),Z5211,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1648 96),Z6746,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R Z7689 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3394⟩,⟨⟨(R u51 Z954 51),Z5701,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1901,Z6892,Z1901,Z1901⟩,⟨(R u113 Z2713 113),(R (R Z7786 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3656⟩⟩,⟨⟨⟨Z186,Z4212,Z186,Z186⟩,⟨(R u82 Z1351 82),Z6093,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2083,Z7128,Z2083,Z2083⟩,(R u51 Z3019 51)⟩,⟨⟨Z377,Z5067,Z377,Z377⟩,⟨(R u32 Z1533 32),(R (R Z6579 u52 52) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2241,Z7382,Z2241,Z2241⟩,(R Z3233 u55 55)⟩,⟨⟨(R u13 Z628 13),Z5261,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1723,Z6813,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R (R Z7712 u52 52) u89 89) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3451⟩,⟨⟨(R u82 Z1027 82),Z5743,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1934,Z6963,Z1934,Z1934⟩,⟨Z2775,(R (R Z7821 u52 52) u116 116),Z2775,Z2775⟩,Z3703⟩⟩,⟨⟨⟨Z262,Z4751,Z262,Z262⟩,⟨Z1405,(R Z6250 u89 89),Z1405,Z1405⟩,⟨Z2135,(R (R Z7152 u52 52) u116 116),Z2135,Z2135⟩,Z3055⟩,⟨⟨(R u74 Z491 74),Z5116,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1575 32),(R (R Z6656 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R Z7587 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u13 Z737 13),Z5305,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u51 Z1785 51),Z6846,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2458 48),(R (R Z7735 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3524⟩,⟨⟨(R u82 Z1134 82),Z5811,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1968,Z6994,Z1968,Z1968⟩,(R u119 (R Z2834 u115 115) 119),Z3763⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4850,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1440 96),(R (R Z6425 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,Z7327,Z2179,Z2179⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z522,Z5152,Z522,Z522⟩,⟨(R u96 Z1608 96),Z6723,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,Z7610,Z2335,Z2335⟩,Z3331⟩,⟨⟨Z777,Z5508,Z777,Z777⟩,⟨Z1851,Z6866,Z1851,Z1851⟩,⟨(R u112 Z2480 112),Z7762,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3579⟩,⟨⟨(R u119 Z1194 119),Z5870,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2007,Z7015,Z2007,Z2007⟩,(R u113 Z2930 113),Z3852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28289 ok28289)
