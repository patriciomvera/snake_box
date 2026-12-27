import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35660 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3326247) (lf 14093860946) (lf 286731)) (node (lf 99517413531813) (lf 131948912115779) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 8855419042361449857082) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 9002920912068589207564) (lf 1990891) (lf 1990891))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 135248118464620) (lf 6346382602072256233604)) (node (lf 61026184060967) (lf 8043483056850111528976) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 17248141326) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789224625) (lf 9076743918260092289038) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801155093) (lf 756683906732064784) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 6715326497336932417564) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 16375513121) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 111060741341206) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008776331) (lf 1116979577059827742) (lf 102815008776331) (lf 102815008776331)) (node (lf 12684992669) (lf 918826688061177896) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 130851011411976) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 91270471270436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 7748542346939895201862) (lf 40134926016521)) (node (lf 12215238823) (lf 1135020364117164099) (lf 12215238823) (lf 12215238823)) (node (lf 99740291233316286277107722) (lf 9298140910026889052236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 1107963581577723918) (lf 1925227) (lf 1925227))) (node (node (lf 9961448981879765196810) (lf 3178861) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1071961176664227982) (lf 8043555114444149587984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465169) (lf 141303619682324) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 891797393312530452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047979033116695) (lf 711652306357305368) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16577388695) (lf 7896026204447548293148) (lf 16577388695) (lf 16577388695)) (node (lf 135804116066455) (lf 1157559258209747018) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946306041455445884986) (lf 9002920917566147346454) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 85837127663781805736280084) (lf 810742495423397932) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 945830695786921992) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 7748542328248197529636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006739467) (lf 3457353) (lf 9003083073541012045894) (lf 1006739467)) (node (lf 97318121824393) (lf 1117024657037197347) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162635) (lf 9372063014101892137072) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429734148749316948012) (lf 7748371179367729233934) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354310794) (lf 3252619) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879686289) (lf 6715317487938654404632) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846519874) (lf 1157533966220705818) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1135043461982617780) (lf 16375513108) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 31337759301653) (lf 1080947480969371672) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 9150566931048665137180) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 639585922064695304) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 7453232287984164061210) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882882575) (lf 95662344003630) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564833) (lf 8043708252224643252268) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 9076437672385918910476) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 135251071254566) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42333143965709) (lf 3162451) (lf 1098989367941038154) (lf 42333143965709)) (node (lf 8560118009301034107016) (lf 684626313029550096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197556295) (lf 1157509776025010188) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191861423) (lf 7453376396575170412558) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114910844559503) (lf 3309947) (lf 114910844559503) (lf 114910844559503)) (node (lf 133053390700690) (lf 7527046284777389129752) (lf 133053390700690) (lf 133053390700690)) (node (lf 12544308438262711230546) (lf 17248600134) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310421687) (lf 1071984262045827092) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 32437673631771) (lf 963856087935901724) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222637210) (lf 8855274911780210950174) (lf 104466222637210) (lf 104466222637210)) (node (lf 104575551798932480008470554) (lf 9076491713382424199176) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105599) (lf 9002902905366661087258) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 1144013269854748707) (lf 1318945) (lf 1318945)) (node (lf 14295867525) (lf 9298239972726016966702) (lf 14295867525) (lf 14295867525)) (node (lf 1827025) (lf 108861046964236) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 130855172161606) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 135255500439656) (lf 1204357)) (node (lf 98967590600869) (lf 139646433034307) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135754527527676485877768) (lf 9372026955618059157562) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 8781596011980690964492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980775231620) (lf 3539297) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567662002190) (lf 7526983229984559317008) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131406606491847) (lf 84664610144276) (lf 131406606491847) (lf 131406606491847)) (node (lf 9445818464106941382832) (lf 1044913187063660558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182981059645553180693) (lf 79169669586960) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 11437512784544570728486) (lf 7895918118056491204636) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804250415315) (lf 17248993398) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 130851950936086) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073868939) (lf 774711499381112872) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341815) (lf 9298275998224501112872) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 7453376393276635529224) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 111061680865316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989886728896521) (lf 3473729) (lf 9076707920249398837318) (lf 1188989886728896521)) (node (lf 26940786663433) (lf 1117009263874179107) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455051) (lf 9372081008709192351820) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255299691) (lf 8781325797102559870990) (lf 8255299691) (lf 8255299691))) (node (node (lf 96216999387275) (lf 3244399) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 783705504831881232) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 17248206870) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 1107970178647539732) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118208171548823) (lf 783709901133471768) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8043618171436002656284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 141303619682412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 1098960780235997206) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230797) (lf 918828887084392492) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 8043618180232095678508) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 8781695088973470040072) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 8781596025174830497828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033287691) (lf 3195211) (lf 945866979670638666) (lf 5033287691)) (node (lf 128104447402121) (lf 1144046255204073507) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285802504204) (lf 1157502079175065608) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574799) (lf 738668412401909774) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898509) (lf 3375481) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686353) (lf 7600761203478323494936) (lf 16174686353) (lf 16174686353)) (node (lf 133605361361107) (lf 1157560354500165658) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440148023) (lf 945864778902454292) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054144109948558278664) (lf 1134990677303123992) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16711622837) (lf 6420241643651337650206) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 5682272789415183171592) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 108861986488346) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550798350) (lf 1080959575597105187) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 8855419034664868462636) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 1107962482066096140) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 7748542329347709157414) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9887797112474236461066) (lf 3293523) (lf 9076843034835289964626) (lf 9887797112474236461066)) (node (lf 11068532865974057410596) (lf 8043465042451602014224) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 61028197523471) (lf 891801246301208588) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374734) (lf 9002902898769591320590) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7674566190327676371080) (lf 3473789) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 783709902878392344) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804051) (lf 14093533217) (lf 14832804051) (lf 14832804051)) (node (lf 1117028513516011702) (lf 7748326147769501958166) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738740763) (lf 1134992876326117404) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 7600977379558972555294) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 8781388844198808289288) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 8781559990880253329434) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 981884780365135907) (lf 270353) (lf 270353)) (node (lf 1736836) (lf 9371864822732938641460) (lf 1736836) (lf 1736836)) (node (lf 1810641) (lf 9396125708) (lf 1810641) (lf 1810641)) (node (lf 3490079) (lf 115462277578826) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 11074084997) (lf 3506479) (lf 16509747308) (lf 11074084997)) (node (lf 1368103) (lf 1117004865827602467) (lf 1368103) (lf 1368103)) (node (lf 43435877294091) (lf 1144026463994478664) (lf 43435877294091) (lf 43435877294091)) (node (lf 1621357445551554600) (lf 1098955283080577036) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43431850270731) (lf 3260771) (lf 43431850270731) (lf 43431850270731)) (node (lf 131403519221903) (lf 6420241635954756255760) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 1318932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007283) (lf 9076897040647423164430) (lf 2007283) (lf 2007283))) (node (node (lf 30238650343447) (lf 1080943082922860560) (lf 30238650343447) (lf 30238650343447)) (node (lf 16577405111) (lf 7600833263271384809500) (lf 16577405111) (lf 16577405111)) (node (lf 122609976631495) (lf 909835987185123398) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 7453376400973216923670) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618172539944263818) (lf 963862685005709347) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228309039) (lf 6715425585324827770924) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 8781541966586139164680) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 130852890460196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325701) (lf 3162439) (lf 9002956972751445442630) (lf 92919001325701)) (node (lf 89462576903014139050622984) (lf 1135024762163740707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416439435) (lf 9372026969911710318676) (lf 120410416439435) (lf 120410416439435)) (node (lf 15973834954) (lf 6051225688587089690638) (lf 15973834954) (lf 15973834954))) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288670225) (lf 7600977371862391160848) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 1157559254720086038) (lf 16174948557) (lf 16174948557)) (node (lf 134706483601589) (lf 11140382740) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 819738698689306648) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639543) (lf 9371783744745506291740) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 6051162634893771505672) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 7305649328194964455450) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 981879282807103532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056831) (lf 918828887084433452) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 1107960283312078856) (lf 6376054863) (lf 6376054863)) (node (lf 3293461) (lf 1071946879455838244) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3342667) (lf 945866980610162762) (lf 10403029131)) (node (lf 128105521160357) (lf 1144050653250650147) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980237) (lf 10805641224) (lf 13758980237) (lf 13758980237)) (node (lf 13503584177088541573198) (lf 111060204470286) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16308953269) (lf 9371648634557661675544) (lf 16308953269) (lf 16308953269)) (node (lf 1089990970954121427) (lf 11006910500) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684412239320891446) (lf 108859839004692) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119307280507017) (lf 711654507528044572) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 7600833264370896437278) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 675614719083724808) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 10335649818) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218076311) (lf 1144009971319988270) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105529) (lf 9150666019036560490540) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 84671790792716) (lf 778333) (lf 778333)) (node (lf 3277083) (lf 8560235097389424853030) (lf 3277083) (lf 3277083)))) (node (node (node (lf 95117487743115) (lf 3359063) (lf 115456909082706) (lf 95117487743115)) (node (lf 846773498580074636) (lf 6420169578360718196752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929432590) (lf 88520082161676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696787118) (lf 8560199055398266290190) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 16443187381) (lf 8043708241229526974488) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 17248878696) (lf 16443482325) (lf 16443482325)) (node (lf 66528440393833) (lf 693636814174634006) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10404369013426501148682) (lf 774706001822973982) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107741) (lf 9150566932148176764958) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 7748380183268449107976) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 9076743924857162055706) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 1144014369366499382) (lf 1319057) (lf 1319057)) (node (lf 1468216364308684866) (lf 1144014369366540342) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105561) (lf 9396240396) (lf 2105561) (lf 2105561)) (node (lf 3227941) (lf 134153975529546) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1351813) (lf 3424567) (lf 15972909166) (lf 1351813)) (node (lf 100617059377319) (lf 963883575726948387) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829174300683) (lf 1135039055815114824) (lf 58829174300683) (lf 58829174300683)) (node (lf 136355549880488) (lf 747675606019375118) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 25840603750411) (lf 3211625) (lf 25840603750411) (lf 25840603750411)) (node (lf 855780697969049742) (lf 774698305577123856) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 115457378631700) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 10066509844) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 1134986279256612880) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819292311) (lf 6862972507520915324956) (lf 12819292311) (lf 12819292311)) (node (lf 118211661586583) (lf 1071965573770756166) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979451) (lf 7748542320551616135190) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15944730714125) (lf 1116985074618228776) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 7600869300864496861228) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 9002920909869565952008) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 7453376408669798318116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92368641532036) (lf 3293511) (lf 9003056051943247773766) (lf 92368641532036)) (node (lf 97318121824421) (lf 1117012562409111587) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576194228362) (lf 9150666044325327929434) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129722466349) (lf 9076491716680959082510) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 3277173) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879702697) (lf 8043744265628499492880) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 10805788698) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 14093533204) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 963870386419859607) (lf 954846689523687448) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639529) (lf 8043744272225569259548) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 630578722809937928) (lf 5973385289) (lf 5973385289)) (node (lf 140754468896956) (lf 9002749782979330211866) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 34636696870935) (lf 1116987273641484332) (lf 34636696870935) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 1116987273641525292) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 78074720927756) (lf 6375989279) (lf 6375989279)) (node (lf 3227927) (lf 127554489745446) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13624369291) (lf 3359055) (lf 9076843030437243453514) (lf 13624369291)) (node (lf 8560118009301034123428) (lf 5829855753602429288464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 909815644542287880) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 130851414065166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015053) (lf 3195259) (lf 97316511015053) (lf 97316511015053)) (node (lf 102266796671122) (lf 6420223625954293252120) (lf 102266796671122) (lf 102266796671122)) (node (lf 1089990970954113170) (lf 11141128230) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672215) (lf 1098989367538040852) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7969822190145161576584) (lf 819740897712562204) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1414197357364871227) (lf 8043600158137004769310) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626072694859) (lf 7305604282303086018568) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 10335764506) (lf 1056895) (lf 1056895))) (node (node (lf 8191075032088930599054) (lf 981883680853491747) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9445588753034933305504) (lf 9372080991117006307372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 8781388846397831544844) (lf 1056861) (lf 1056861)) (node (lf 3440925) (lf 111063962566726) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112710479126669) (lf 3391835) (lf 1098993765987549266) (lf 112710479126669)) (node (lf 103365704188044) (lf 702640711539064848) (lf 103365704188044) (lf 103365704188044)) (node (lf 131405666967751) (lf 141296773791758) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 909805198242299918) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 684626310546522128) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 9150566928849641881624) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 15972810785) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 738672810448420886) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407060603027) (lf 819741997224189982) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091067) (lf 6641602578033813061672) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253801626) (lf 111059801817096) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326211) (lf 1071941381897699354) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 1080966172667043898) (lf 29140078370853) (lf 29140078370853)) (node (lf 1687751) (lf 981886979388538938) (lf 1687751) (lf 1687751)) (node (lf 9445732885817342951584) (lf 891789699281633292) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 14093746258) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548875) (lf 3375401) (lf 15570141288) (lf 548875)) (node (lf 99517145063557) (lf 136347495497763) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 9150566947541339553850) (lf 57729259986953) (lf 57729259986953)) (node (lf 1982698) (lf 9076707888363561631756) (lf 1982698) (lf 1982698))) (node (node (lf 7526974222789667537028) (lf 3473761) (lf 1099009159150338158) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 9371648630159615164432) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491851) (lf 891801246435426318) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011731804368) (lf 945833995261329422) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46732801187861) (lf 774698305241579536) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 6862900449926877265948) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 17248977012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 115458787917846) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120407194820747) (lf 1134993975838007326) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091053) (lf 1144006672785145896) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 134149546344456) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 7453232293481722200100) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 8560199086184591867974) (lf 40134926082057)) (node (lf 1384489) (lf 1144027563506122787) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976939) (lf 6051207674188580175886) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067841052682) (lf 3244397) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1450033) (lf 8855211853688846254096) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 1157509776696098838) (lf 5436448841) (lf 5436448841)) (node (lf 1675407239156768852) (lf 909811792090447892) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 87421443301523) (lf 756688302966595608) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 8043600157037493141532) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 141301337915474) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946297033705294348346) (lf 909809596288811030) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127663781805736280076) (lf 837764093187670060) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 9150395803058917769260) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 8781596009781667708936) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 8560199067492894195748) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1812045835) (lf 3490121) (lf 9076870049835984470086) (lf 1812045835)) (node (lf 128104984289447) (lf 1117024657037197379) (lf 128104984289447) (lf 128104984289447)) (node (lf 59929625469003) (lf 9372081028500401651824) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630434348) (lf 8560027918612425900046) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1187857) (lf 3277175) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 6862891440528599253016) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 1157536165243994138) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 16509747220) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 1116976278524944408) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 693629111150739464) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227967) (lf 7748380193164053757978) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 86440483642843358226989070) (lf 918829986596020270) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105535) (lf 8855392013067104190508) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 747674506507747340) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 11141070886) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42334217707533) (lf 3195219) (lf 1107996567195795530) (lf 42334217707533)) (node (lf 1417261) (lf 7526956208386795044880) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 9395511308) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773485263) (lf 8560181040999756775438) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 7822194189957278826520) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 13556596769) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310192311) (lf 6051225692985136201750) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029859676187) (lf 963856087936163868) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 9150422816960100646942) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 693629117593239560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105597) (lf 9076689881661633511450) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 837769590141796387) (lf 270367) (lf 270367)) (node (lf 1736908) (lf 9372026949020989390894) (lf 1736908) (lf 1736908)) (node (lf 2105567) (lf 111060070252556) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 134153707094086) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 15570255976) (lf 1204363)) (node (lf 94569275629700) (lf 981896874993221667) (lf 94569275629700) (lf 94569275629700)) (node (lf 12101532535098593320968) (lf 1080976068271767624) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129453998121) (lf 9076743917160580661260) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7527046286980976582788) (lf 3162467) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328850567594819598) (lf 8043492064049366286352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122609439662223) (lf 84671052595220) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011328954544) (lf 1098956382189486094) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1243039680132481045) (lf 918813493921603600) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 11437512784544570728470) (lf 9297870667660967264284) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311441748119) (lf 999457) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 134150485868566) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6862900449933387776138) (lf 783718698635870248) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 6641611587432091074604) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 7748524298456525225992) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 115459727441956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989886728962057) (lf 3506497) (lf 909835984567877702) (lf 1188989886728962057)) (node (lf 57727112241161) (lf 1135023662652096579) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 9298239990318203011150) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960523) (lf 9002686725987477143566) (lf 7449960523) (lf 7449960523))) (node (node (lf 113809185431691) (lf 3285391) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703087) (lf 7527055287578597376016) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 1157552657650221078) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 84670582833172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782161559) (lf 783709902542848024) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 8855274910680699322396) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 130852689231982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084797) (lf 1107967979624955926) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 846764701413228684) (lf 927836086473351212) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325151) (lf 8855274919476792344620) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 1044909888528777224) (lf 6376087631) (lf 6376087631)) (node (lf 3195157) (lf 945846089889234980) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5033385995) (lf 3244363) (lf 8781596046065551425610) (lf 5033385995)) (node (lf 97318121808009) (lf 1144046255204073539) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432139) (lf 74775447896072) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574767) (lf 91268994875406) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361882121) (lf 3408249) (lf 44531361882121) (lf 44531361882121)) (node (lf 8855234388183685070992) (lf 7895909108658213191704) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410819158163) (lf 141297579933722) (lf 120410819158163) (lf 120410819158163)) (node (lf 69826975031351) (lf 1044943972181000212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210772) (lf 1143997876691820568) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 6641602572536254922782) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 6051207670890045292552) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 111061009776666) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86441664369572614550765582) (lf 1116988373152940067) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 9150566939844758159404) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 6051207673089068548108) (lf 17114587343) (lf 17114587343)) (node (lf 3162395) (lf 8560199068592405823526) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9887797121270329483274) (lf 3342675) (lf 1044950570459005010) (lf 9887797121270329483274)) (node (lf 11068532865974057410572) (lf 9371630615761105649680) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100949364644900102929465414) (lf 945844441829752844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374702) (lf 9076689875064563744782) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716799950966136868) (lf 8043564126041450856472) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206611) (lf 14094180434) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 8559982887014198624278) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10404224882845128286218) (lf 1134992876326379548) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094074909) (lf 8043708244528061857822) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 738665113867026440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 9076707896060143026202) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 1080963973643681827) (lf 1319071) (lf 1319071)) (node (lf 14228750468) (lf 8043744285419708792884) (lf 14228750468) (lf 14228750468)) (node (lf 2105565) (lf 130851279847436) (lf 2105565) (lf 2105565)) (node (lf 3522847) (lf 127556905664586) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1122437) (lf 3391797) (lf 999532) (lf 1122437)) (node (lf 1324083581899038754) (lf 1135019264605519907) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979623499) (lf 1080977167783411784) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598065704) (lf 1107962482335334412) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25840603766799) (lf 3309923) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 6641602564839673528336) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 2105364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 1098956382592204814) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 1116971880478433296) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 8855211860285916020764) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068499) (lf 1157536168196784198) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 7748524306153106620438) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618171440365453450) (lf 1080956277062172707) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309023) (lf 6862999537914772619308) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 7748542312855034740744) (lf 14832853205) (lf 14832853205)) (node (lf 3391755) (lf 134151425392676) (lf 3391755) (lf 3391755)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 945864781586907206) (lf 92919001391241)) (node (lf 89464347826477860678582308) (lf 1144031961552699427) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 129207314768011) (lf 8855419057754612645974) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722712141) (lf 84671925010446) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911371) (lf 3506545) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703081) (lf 7896125277042280857616) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 1107974029086474262) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 909818389160312852) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 819742003801809042) (lf 837753097467224088) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3825639449) (lf 7600977378459460927516) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 6124949611188743929864) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 7453223280784909303834) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224588) (lf 1080958476085461027) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466993) (lf 963864884029227052) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 5682236762817187397644) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 108862791794726) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13624254603) (lf 3440973) (lf 1044946171472969802) (lf 13624254603)) (node (lf 128104447385737) (lf 1144050653250650179) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 9127862280) (lf 14027432077) (lf 14027432077)) (node (lf 13503584177088541573166) (lf 115458251046926) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16308986037) (lf 6346391613663047041048) (lf 16308986037) (lf 16308986037)) (node (lf 981902380739747986) (lf 17248321572) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684415537855774774) (lf 945866977925742612) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 828750302635278472) (lf 774704902311346204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 67624059232283) (lf 8043555122140730982430) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 6051225685288554807304) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061708313116862) (lf 130852219371546) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 122606218076303) (lf 918833285130903604) (lf 122606218076303) (lf 122606218076303)) (node (lf 1450145) (lf 9372026947921477763116) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 8781343810401557757964) (lf 778329) (lf 778329)) (node (lf 3293467) (lf 945847188461338662) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112709673787531) (lf 3424599) (lf 9003083080138081812562) (lf 112709673787531)) (node (lf 103365905588388) (lf 6641530507245635469328) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912858300615) (lf 141296640294924) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 909805197302775822) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 3473791) (lf 1237139) (lf 1237139)) (node (lf 12685058213) (lf 8043744270026546003992) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854716114) (lf 884769) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393785) (lf 90170020102166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 102815008792731) (lf 783713199668355102) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 9298140884738121613342) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 747672312182259720) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 945840592331096090) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 927843783054745658) (lf 303139) (lf 303139)) (node (lf 1468220762355195970) (lf 8043744286519220420662) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777825) (lf 7453376395475658784780) (lf 1777825) (lf 1777825)) (node (lf 3260709) (lf 135253487173706) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1122313) (lf 3359035) (lf 135256305746036) (lf 1122313)) (node (lf 100067236446375) (lf 981897974504865859) (lf 100067236446375) (lf 100067236446375)) (node (lf 99740291233317385855918146) (lf 1144046255204073544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16108036264) (lf 9529622542) (lf 16108036264) (lf 16108036264))) (node (node (lf 43432789794827) (lf 3260777) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176731410598) (lf 7527046280379342618640) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 141301337702420) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 909809593067159572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 1143993478645571600) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16577454263) (lf 7527055294175667142684) (lf 16577454263) (lf 16577454263)) (node (lf 135804116164759) (lf 945866983227408458) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 8560199059796312801302) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069845) (lf 1134999473396146216) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 7822230229749414133804) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 9076707886164538376200) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 7748524313849688014884) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92369178402948) (lf 3342663) (lf 1044943973389238342) (lf 92369178402948)) (node (lf 101716168335525) (lf 1135026961187029027) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173263995018) (lf 9372026973210245202010) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 68726792233005) (lf 6125057700878335901710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 3309941) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879702673) (lf 9372026932528314974224) (lf 11879702673) (lf 11879702673)) (node (lf 12470404365078758056002) (lf 17248239642) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1135043461982863540) (lf 15570108436) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963870386419851410) (lf 963853888912646168) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639513) (lf 9298122869240100470812) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 78074452492296) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 9076536759274302636058) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52228882915351) (lf 1135001672419213347) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 7600977387255553949740) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 7305550241306580729868) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 11140956198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3440975) (lf 1044946172412493898) (lf 1155085)) (node (lf 8560081976655523119240) (lf 6346364587667236257808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535523139655) (lf 1157552656710696968) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192090831) (lf 134149948997646) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053390700724) (lf 8043537104443686584344) (lf 133053390700724) (lf 133053390700724)) (node (lf 1744981) (lf 17248337958) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 111058862293012) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454280) (lf 918820090991370268) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 11585104751533025091610) (lf 7600896314765679738910) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 50033349713947) (lf 8559982879317617229832) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 7453376403172240179226) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104918) (lf 1080962874132160564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 8043618181331607306286) (lf 581699) (lf 581699)) (node (lf 106390194915959185433296928) (lf 9076536751577721241612) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 115462009143366) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552868493) (lf 3318163) (lf 9003083092232709718120) (lf 112711552868493)) (node (lf 846773498580074636) (lf 7526974222785304559632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858267791) (lf 1157509776159227918) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 8560235084195285319694) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1728659) (lf 684626312694005776) (lf 1728659) (lf 1728659)) (node (lf 1098981675520925860) (lf 9371927857734559154200) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 15973228654) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 91269531746326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102814874558603) (lf 918821190502998046) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058221) (lf 8855211866882985787432) (lf 12685058221) (lf 12685058221)) (node (lf 990912328639266970) (lf 115457848393736) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 9076897047244492931098) (lf 3350935) (lf 3350935))) (node (node (lf 1315075283132653602) (lf 1116994970222805027) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1753287) (lf 8043708259921224646714) (lf 1753287) (lf 1753287)) (node (lf 876611) (lf 8781541968785162420236) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 130855977467986) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 141841429446666) (lf 3424553) (lf 130857453863016) (lf 141841429446666)) (node (lf 99517413499013) (lf 136347495497795) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593321030) (lf 9298140900131284402234) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1908841) (lf 8560235083095773691916) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 1108016358405095534) (lf 7527046280383705464964)) (node (lf 11142112670088899641358) (lf 6346391609265000529936) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439694991) (lf 945844441963970574) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011731804336) (lf 1044913186124136462) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1243022086335823893) (lf 783705504496336912) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 65425170161703) (lf 7526983236581629083676) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215052822) (lf 16509747233) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456473) (lf 127553416003606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073901723) (lf 1144001175226703902) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 9298239969427482083368) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 135249057988616) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 747687705345048612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469110281) (lf 3408193) (lf 909835983628353606) (lf 1188972293469110281)) (node (lf 22542605918217) (lf 1144027563506122819) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 9372026965513663807564) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 82472901722126) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105863934074890) (lf 3309933) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3288719405) (lf 9150359758868735950864) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 10066599958) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 945840589646282772) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615582834835) (lf 774702701744513048) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 7600896313666168111132) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 1157560358258262098) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946306040904549089338) (lf 8560235088593331830806) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 85837127663781805736230924) (lf 94562832375852) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 9371756731943835041836) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 9076743914961557405704) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 909817292870205476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3539273) (lf 1071965571153510470) (lf 5033271307)) (node (lf 101716168335497) (lf 1135039055815114787) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 9372081032898448162936) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845393964) (lf 9002749776382260445198) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9346855575561) (lf 3309943) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879653521) (lf 702645109585575960) (lf 11879653521) (lf 11879653521)) (node (lf 133605092925651) (lf 1157552657918656538) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 999444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 31337759301641) (lf 1116976278525206552) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622761) (lf 9371927859933582409756) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 9126969352) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 8560036932408750424090) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664234464075638292494) (lf 927837185984806947) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548473) (lf 8043744281021662281772) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 9395404812) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 7453376409769309945894) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217805837) (lf 3227987) (lf 1044950569519480914) (lf 42334217805837)) (node (lf 59926403915789) (lf 7600743184681767469072) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 10805673996) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485231) (lf 891790798793261070) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114910844559497) (lf 3391869) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638464533) (lf 7895981166252251250712) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711230484) (lf 13557309514) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1144050661371822294) (lf 84672461881366) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50031738724379) (lf 981870486713819164) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9297996769550045495326) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 90169080578056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 891797396802551834) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 927841584031490102) (lf 270365) (lf 270365)) (node (lf 14228750468) (lf 8043618184630142189620) (lf 14228750468) (lf 14228750468)) (node (lf 1826977) (lf 115458116829196) (lf 1826977) (lf 1826977)) (node (lf 3440927) (lf 135253218738246) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 9799024772) (lf 3359023) (lf 15972810860) (lf 9799024772)) (node (lf 98967322140804) (lf 1080976068271767587) (lf 98967322140804) (lf 98967322140804)) (node (lf 1663051) (lf 1117004865827602504) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 945832895749701644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 6420223621556246741008) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 141297579147284) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 1107963581578444814) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039680132513813) (lf 954842291477438480) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639143) (lf 9371657643955939688476) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415303) (lf 1319034) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360888) (lf 135249997512726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043492070650799079562) (lf 92363809120296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 7527055302971760164908) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 8560181037701221892104) (lf 8389369933) (lf 8389369933)) (node (lf 3260681) (lf 127554355527716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 8560235114981610897478) (lf 84122371432581)) (node (lf 26940786647049) (lf 981902372551442467) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221707) (lf 9372026966613175435342) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 9076473702282449567758) (lf 8255266891) (lf 8255266891))) (node (node (lf 96217938927759) (lf 3375473) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288703017) (lf 7527091316375616405520) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 88520753250326) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320661) (lf 11006148628) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100615985488019) (lf 810731499300347928) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 9150422815860589019164) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 1157560360539963508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 1071939182874443798) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990879889489084556) (lf 954857684640227372) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516153) (lf 9297996777246626889772) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 74774978854920) (lf 8523604059) (lf 8523604059)) (node (lf 3227925) (lf 8781695104366632828964) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9814001127880497659915) (lf 3260747) (lf 9002956974950468698186) (lf 9814001127880497659915)) (node (lf 128104984289445) (lf 1135043453861691427) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 141296371138568) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 7453232281387094294542) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44533509398537) (lf 3424633) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550856885) (lf 8043483061248158040088) (lf 12550856885) (lf 12550856885)) (node (lf 133604958691475) (lf 11006148641) (lf 133604958691475) (lf 133604958691475)) (node (lf 1684415537923154006) (lf 108858899480596) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84628054252200188107210760) (lf 1143997876692082712) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 6862963501421172195358) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 82472499068936) (lf 14564368537) (lf 14564368537)) (node (lf 1153061708850118878) (lf 115459056353306) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 87421577519247) (lf 1135002771931029550) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515697) (lf 9298140892434703007788) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 82472767504396) (lf 14966972575) (lf 14966972575)) (node (lf 3195163) (lf 9002920926362240368678) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9887797121271134789642) (lf 3391829) (lf 1071972167417954386) (lf 9887797121271134789642)) (node (lf 97318390243469) (lf 5829873768000938803216) (lf 97318390243469) (lf 97318390243469)) (node (lf 100948774286038799349235726) (lf 1157540562351046668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913600174) (lf 891790799732785166) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7674638256168252850312) (lf 3383707) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716799950966136852) (lf 8043618169236979400728) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443416787) (lf 17248698450) (lf 16443416787) (lf 16443416787)) (node (lf 1144050111280234678) (lf 9002704744784033169430) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10404368998033204142090) (lf 1144000075715076124) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 8043744273325080887326) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 91268592222216) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 8560235090792355086362) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 1116992771199516707) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 134149814779916) (lf 1810593) (lf 1810593)) (node (lf 3178789) (lf 13556875338) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 11074117765) (lf 3359031) (lf 134156391448686) (lf 11074117765)) (node (lf 1324087979945549858) (lf 1135019264605519939) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829040082955) (lf 1135026961187029064) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905372803241) (lf 675618010907705358) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43432789811215) (lf 3342691) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458746023) (lf 6715389541134645952528) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 108862456250388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023667) (lf 1107963581846962190) (lf 2023667) (lf 2023667))) (node (node (lf 47832447000599) (lf 1116971880478695440) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 9371720694350722990108) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 945864778902454305) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979499) (lf 8560181045397803286550) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8043618172539877081226) (lf 1080956277062393896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228243487) (lf 810742495758942252) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 8560199052099731406856) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 135250937036836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756688309946753156) (lf 3227975) (lf 1044943972449714246) (lf 756688309946753156)) (node (lf 89464347790445215167578120) (lf 1080983764853276707) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1053962173398221003) (lf 9298239994716249522262) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930637) (lf 7305604285601620901902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 3539313) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703057) (lf 9150503874056812068880) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 1157560354231730198) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 13288128532) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963857191877664914) (lf 83567715835928) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8120639541) (lf 9371864809538799108124) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 76974940848136) (lf 8120901719) (lf 8120901719)) (node (lf 139104664395965) (lf 7748371185964799000602) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 1080958476085649452) (lf 1302559) (lf 1302559)) (node (lf 1056825) (lf 981879282807144492) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 6051171644292049518604) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 111061815083046) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10403045515) (lf 3457357) (lf 8781695125257353756746) (lf 10403045515)) (node (lf 128104984289417) (lf 1144052852273938499) (lf 128104984289417) (lf 128104984289417)) (node (lf 14832738445) (lf 17248092168) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666798638) (lf 127552879132686) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550856851) (lf 6862900447727854010392) (lf 12550856851) (lf 12550856851)) (node (lf 1089988771796639890) (lf 11140382753) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672243) (lf 1044946171204288532) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 972865490711134344) (lf 810733698323603484) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 67624193450011) (lf 8043564129339985739806) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905995) (lf 6125012661583527231496) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881518900173848766) (lf 134150754304026) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218043535) (lf 954862082686615587) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105521) (lf 9298276000423524368428) (lf 2105521) (lf 2105521)) (node (lf 1056863) (lf 90169349013516) (lf 1056863) (lf 1056863)) (node (lf 3375389) (lf 8781596026274342125606) (lf 3375389) (lf 3375389)))) (node (node (node (lf 86321394720901) (lf 3539287) (lf 9076870056433054236754) (lf 86321394720901)) (node (lf 96768634421388) (lf 6715317483540607893520) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405666967755) (lf 1157559254048997388) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 9002920913168100835342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 16443220149) (lf 9371909843336049639448) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 1319020) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 7305649325995941199894) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120407194837147) (lf 783713201077731358) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 9371927861033094037534) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 9076545756577952743432) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 9076843004048964386842) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 963872580610506787) (lf 319523) (lf 319523)) (node (lf 1468220762757849154) (lf 9372026953419035902006) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2105553) (lf 7748524300655548481548) (lf 2105553) (lf 2105553)) (node (lf 3309861) (lf 13556990026) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 22541666230281) (lf 3391803) (lf 16375562356) (lf 22541666230281)) (node (lf 11678318759) (lf 1080977167783411747) (lf 11678318759) (lf 11678318759)) (node (lf 99739700883462732043010058) (lf 1144052852273938504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644907176) (lf 891790796242714638) (lf 16644907176) (lf 16644907176))) (node (node (lf 43433863536651) (lf 3309929) (lf 43433863536651) (lf 43433863536651)) (node (lf 1071953480082833550) (lf 7600833256674315042832) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 141302814277652) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 738675003700232212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777044239291973655) (lf 702645107102547992) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12282290327) (lf 7600842270470639566876) (lf 12282290327) (lf 12282290327)) (node (lf 135804653068487) (lf 1157540566511796298) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 909809595349286934) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237020685) (lf 1144006672785104936) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325087) (lf 7896017206044386557996) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 909801899707416584) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 8560181053094384680996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92369178460297) (lf 3408201) (lf 1071965570348187718) (lf 92369178460297)) (node (lf 92919941079177) (lf 1135026961187029059) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398212746) (lf 9298276025712291807322) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314408012) (lf 90169483231246) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927837190414786698) (lf 3211639) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16174686383) (lf 5829873772398985314328) (lf 16174686383) (lf 16174686383)) (node (lf 1522263958689046594) (lf 891801247240732698) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1117027414004367540) (lf 884756) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1253401) (lf 981868287690563608) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 9371909845535072895004) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 8559928836122088685576) (lf 5973385241) (lf 5973385241)) (node (lf 140754468700348) (lf 738675009471676442) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 34636696870927) (lf 1135001672419401772) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 8043699245025388494892) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 8559928838321111941132) (lf 14967070935) (lf 14967070935)) (node (lf 3293463) (lf 130853024677926) (lf 3293463) (lf 3293463)))) (node (node (node (lf 15944059559947) (lf 3457359) (lf 1107996566927278154) (lf 15944059559947)) (node (lf 8560118005452542083208) (lf 6420151563962208682000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028331806791) (lf 88520081440780) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735759) (lf 135249460641806) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015049) (lf 3244411) (lf 97316511015049) (lf 97316511015049)) (node (lf 133053122248850) (lf 6641602569237720039448) (lf 133053122248850) (lf 133053122248850)) (node (lf 64327672045651) (lf 13288128545) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775308983) (lf 1044950569250865172) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 954848888546943004) (lf 1269787) (lf 1269787)) (node (lf 12685107355) (lf 7896044219945569435678) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694811) (lf 693629116653715464) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 7748524308352129875994) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 1116991671687872547) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 614467) (lf 9297996778346138517550) (lf 614467) (lf 614467)) (node (lf 1827037) (lf 91268860657676) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 127556637229126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112710479093893) (lf 3375457) (lf 130850071887980) (lf 112710479093893)) (node (lf 1433647) (lf 7600761199080276983824) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 9529729038) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074417) (lf 945833994321805326) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004497941) (lf 702640711203520528) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 9372026936926361485336) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 15972966510) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 7453232285785140805654) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073885339) (lf 927828389891956766) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 783718698971414568) (lf 12685058205) (lf 12685058205)) (node (lf 999919527894007962) (lf 127552476479496) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3416479) (lf 1098962979661971482) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681179164706) (lf 1144016568389754938) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14362984647) (lf 8043735281518988918842) (lf 14362984647) (lf 14362984647)) (node (lf 876579) (lf 7748542315054057996300) (lf 876579) (lf 876579)) (node (lf 3260711) (lf 134154512400466) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1138821) (lf 3457321) (lf 134155988795496) (lf 1138821)) (node (lf 810742502202318980) (lf 138546787188803) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12101460473106039095304) (lf 9371927876426256826426) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528037642313) (lf 945832894810177548) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980976582794) (lf 3514795) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328850567662002214) (lf 6862900443329807499280) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 131405532717199) (lf 141296774627342) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731607728) (lf 9076842997451894620174) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1243039678521868309) (lf 810727102260609040) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 65424633159703) (lf 7600770212876601507868) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 16510099574) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 10067214358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073868947) (lf 1144001175226966046) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 9372026945722454507560) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 9127804936) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 108862657576996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989885655154697) (lf 3440961) (lf 9002920943954426413126) (lf 1188989885655154697)) (node (lf 57727112241189) (lf 963886874261880867) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509478091) (lf 9372062994310682837068) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 8559964868217642598414) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593105864873607183) (lf 3211631) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 3288719401) (lf 9371720687753653223440) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 10805755926) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 1098962979258581012) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100615985504407) (lf 774702703288090648) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 7896044218846057807900) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 141302814310504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 945838393307840534) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 918828887084204067) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 837764093523214380) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 945830696726446088) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 8560235096289913225252) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1812062219) (lf 3162443) (lf 8560235117180634153034) (lf 1812062219)) (node (lf 128105521160359) (lf 1135039055815114819) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052440094493458444) (lf 630578723279699976) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1957999) (lf 9076536752677232869390) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 3342711) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686377) (lf 7526974227183351070744) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 1157559254988521498) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511223) (lf 909835981346619412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 48932092846101) (lf 1134990677302861848) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416622745) (lf 9372026939125384740892) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 909801896485748744) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 747682208726433818) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550798358) (lf 927837185984978990) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 9371909854331165917228) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 909804095509004300) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 7748524314949199642662) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9887652997286160605194) (lf 3277139) (lf 8781695129655400267858) (lf 9887652997286160605194)) (node (lf 11068316686594672459788) (lf 7822104113566684741648) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61029271330887) (lf 17248124940) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773255855) (lf 8781541969884674048014) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6493974569610265067656) (lf 3416479) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 33538661720085) (lf 9371720692151699734552) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368595) (lf 17248632906) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371822262) (lf 7305604289999667413014) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 32437673615371) (lf 1116978477548199964) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124061) (lf 9371783745845017919518) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 7748371176069194350600) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 7748542322750639390746) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 963870381587218467) (lf 270361) (lf 270361)) (node (lf 1671300) (lf 918833285130944564) (lf 1671300) (lf 1671300)) (node (lf 1810649) (lf 127552744914956) (lf 1810649) (lf 1810649)) (node (lf 3473695) (lf 13288554566) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 9463472261) (lf 3457327) (lf 16375513196) (lf 9463472261)) (node (lf 98967590576260) (lf 1080976068271767619) (lf 98967590576260) (lf 98967590576260)) (node (lf 50033081294923) (lf 1135019264605519944) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098088) (lf 1071933685316304908) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 17043571204107) (lf 3228003) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403519221927) (lf 7527028265980833103888) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491791) (lf 270356) (lf 131406606491791) (lf 131406606491791)) (node (lf 16443662547) (lf 78073513738254) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 1080943082922598416) (lf 1237015) (lf 1237015)) (node (lf 12416639127) (lf 6641602571436743295004) (lf 12416639127) (lf 12416639127)) (node (lf 119311441649815) (lf 2105466) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 10067329046) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263826) (lf 918826688061136936) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341883) (lf 7600842279266732589100) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 891787500258377736) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 11006738468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 945864780647383110) (lf 92918464454789)) (node (lf 57727112224777) (lf 1117010363385823267) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 9372081009808703979598) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 675618017618608142) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 8043618164838932889616) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 1098966829831716886) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 909817289648668692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 810731500307120152) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 9297996768450533867548) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 5682227753418909384712) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 90170288537626) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990895282853224602) (lf 963864884029186092) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516145) (lf 9371783753541599313964) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1071931486293049352) (lf 6376087583) (lf 6376087583)) (node (lf 3277077) (lf 1044925281691566116) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3293515) (lf 9076743951245441122378) (lf 9597722763)) (node (lf 101716168319113) (lf 1135043453861691459) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738507) (lf 9127075848) (lf 14832738507) (lf 14832738507)) (node (lf 69826438094895) (lf 108861181181966) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12282405011) (lf 9297861658262689251352) (lf 12282405011) (lf 12282405011)) (node (lf 133605361377491) (lf 11007172644) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537923153974) (lf 1098987168514752532) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107194376) (lf 711654505380560924) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 7527046288075924013086) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 8559964864919107715080) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708850118846) (lf 127553684439066) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 105014032031895) (lf 1144009971319816227) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515681) (lf 9371927868729675431980) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 6051225687487578062860) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 909818392381833254) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887797121271134814221) (lf 3424597) (lf 1108000964973789266) (lf 9887797121271134814221)) (node (lf 103915460010125) (lf 6346382602065745772560) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 1157552656979132428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788145326) (lf 7748542316153569624078) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622757) (lf 981868287690866712) (lf 12416622757) (lf 12416622757)) (node (lf 16443449557) (lf 15570108449) (lf 16443449557) (lf 16443449557)) (node (lf 2039929) (lf 9076491721079005593622) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930954) (lf 756691601501478942) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 8855419026968287068190) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 9002956948562189631514) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 1144014369366392867) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 8043618185729653817398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 135249326424076) (lf 1777873) (lf 1777873)) (node (lf 3195173) (lf 130855440597066) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1155205) (lf 3408183) (lf 135255903092846) (lf 1155205)) (node (lf 1324087980348203042) (lf 1144026463994478659) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 50033081278475) (lf 1144034160575987784) (lf 50033081278475) (lf 50033081278475)) (node (lf 16644964585) (lf 693632409685622798) (lf 16644964585) (lf 16644964585))) (node (node (lf 43433863553039) (lf 3178857) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 6862963493724590800912) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 111061479538708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990867) (lf 693636807732150292) (lf 1990867) (lf 1990867))) (node (node (lf 47832447049751) (lf 1134986279256350736) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292327) (lf 6715398554930970476572) (lf 12819292327) (lf 12819292327)) (node (lf 135804116164807) (lf 945864782056669254) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 891795197779296278) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286173) (lf 1116985074618007587) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 909801898767892488) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 11006853156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 83572548509828) (lf 3260743) (lf 8781695123058330501190) (lf 83572548509828)) (node (lf 89464347826474012186542088) (lf 1080983764853276739) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 981897982156300426) (lf 9372026971011221946454) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727060930605) (lf 8781343811501069385742) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3178869) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 9371864802941729341456) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 10335035418) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 13556596756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386017198226) (lf 927825091357073432) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825541145) (lf 8043708243428550230044) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 7748263089678137262088) (lf 5973401625) (lf 5973401625)) (node (lf 140754468896988) (lf 8781388854094412939290) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 17044242358287) (lf 1116987273641295907) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056817) (lf 1080958476085690412) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 6124958620587021942796) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 115459861659686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624270987) (lf 3539277) (lf 9003056054142271029322) (lf 13624270987)) (node (lf 6789194545579406164104) (lf 5756068777307456864272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 990906280989769868) (lf 891801246032773128) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538449985582) (lf 9530343438) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953235) (lf 8043492068447412797464) (lf 16308953235) (lf 16308953235)) (node (lf 1089990970819895442) (lf 11141390374) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775538391) (lf 111057922768916) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 972878685320454294) (lf 810733699330375708) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1414164371881811994) (lf 6863008537417445982238) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 67626341195803) (lf 84671522357256) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 135250265948186) (lf 2105473) (lf 2105473))) (node (node (lf 7010483411371519295630) (lf 963869282075574307) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105505) (lf 9372062976718496792620) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 7748371178268217606156) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 945847189400862758) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112709673787525) (lf 3359067) (lf 1071972168223277138) (lf 112709673787525)) (node (lf 103365905588364) (lf 6862891436130552741904) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300559) (lf 88520082276364) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991998988336) (lf 9076707889463073259534) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269907) (lf 3539327) (lf 1269907) (lf 1269907)) (node (lf 16443154597) (lf 8855419023669752184856) (lf 16443154597) (lf 16443154597)) (node (lf 65427317907539) (lf 2105452) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950943320) (lf 7453223278585886048278) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 102814874558611) (lf 810734797835231262) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 9372026940224896368670) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 108860778528776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 84670583504922) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 1080966172666970147) (lf 1351717) (lf 1351717)) (node (lf 14362984647) (lf 9372062982216054931510) (lf 14362984647) (lf 14362984647)) (node (lf 1712289) (lf 8560181039900245147660) (lf 1712289) (lf 1712289)) (node (lf 3326245) (lf 127557442535506) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 40133852274697) (lf 3522875) (lf 16509780086) (lf 40133852274697)) (node (lf 12215189671) (lf 1117005965339246627) (lf 12215189671) (lf 12215189671)) (node (lf 99740291179273090748661770) (lf 8855419052257054507084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880488) (lf 909805195020632078) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 43433863667727) (lf 3342697) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176731410574) (lf 7895981161854204739600) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 10805411860) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 10334978068) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033067543) (lf 702645109250031640) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16577388711) (lf 6863008536317934354460) (lf 16577388711) (lf 16577388711)) (node (lf 122609976533143) (lf 1071967772794011722) (lf 122609976533143) (lf 122609976533143)) (node (lf 13946306041455445885018) (lf 8781559988681230073878) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 85835946946058649289785356) (lf 783720897659125804) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325179) (lf 8043591158634331406380) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 8560235080896750436360) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 9076689887159191650340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138699) (lf 3424585) (lf 108859839316038) (lf 1138699)) (node (lf 128104447402149) (lf 1144034160575987779) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314407980) (lf 7453223274187839537166) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 3228023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686313) (lf 6346382606463792283672) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157712302146) (lf 891797397272313882) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1135041812513849524) (lf 15972810772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 13745439023113) (lf 1080947480969109528) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639145) (lf 8855419025868775440412) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 9076437670186895654920) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 91269800181786) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 1144008871808360492) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 9371864818334892130348) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 9002650696090946486284) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 134151559610406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 24740957921293) (lf 3539279) (lf 9076870052035007725642) (lf 24740957921293)) (node (lf 8560118009301034123400) (lf 6641512492847125954576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 52232104534087) (lf 141296639574028) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735727) (lf 9530458126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114908697059465) (lf 3277179) (lf 114908697059465) (lf 114908697059465)) (node (lf 133053390684306) (lf 774702703623634968) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327135158293) (lf 13288874054) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 115456908869652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17044376608779) (lf 954848888547205148) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325083) (lf 8043618172535514284062) (lf 12819325083) (lf 12819325083)) (node (lf 67626072629275) (lf 9002704737087451774984) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 8560181047596826542106) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843072142) (lf 1135006070465912884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 680003) (lf 9371783754641110941742) (lf 680003) (lf 680003)) (node (lf 1827033) (lf 7453232280287582666764) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 13288439878) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 134148606820460) (lf 112711552966797)) (node (lf 26941189316623) (lf 7895909104260166680592) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717255) (lf 10805690382) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191877809) (lf 8781596013080202592270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190542357) (lf 711647910458277904) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 6346391615862070296604) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907527) (lf 17248927854) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775554793) (lf 108861718052886) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120407194820755) (lf 963857187447529502) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091061) (lf 8043618178033072422952) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 9127690248) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1107970178916728858) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447600162) (lf 117653516124195) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 44535120453641) (lf 8043744288718243676218) (lf 44535120453641) (lf 44535120453641)) (node (lf 194620672196642) (lf 8560199054298754662412) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309863) (lf 135254024044626) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p35660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac61b85b519861d8c3b0876718860dc42c881e507960f0c0d187d50f0e1f840e3838d06c23022660c7630ec21d9c62183710b2207942f585e3072646340d187d50f0e1f840e385af198146363b087670bd6178c661481591da2052663c7610ece0f5c0bd8b770bd6178c6638cc382c633062bc8c3a98f71d843b3876318861d9462085f10bd6178c34c869b186213cc34b8c7b0af2136263dc7610ece0f5c0bd8b770bea178c26185191876124c0b18c2d18f6330c2318cc0a31717c41eb83d1001e056a5f4c5eb07ae0f2c5f4518987ae0f442f881568f8f221c3e3518780ae00328c2c12b02b1457e1b881a49a531a748af4b838ece1d845c186071a512e0e3b387611706306a8c1d18110f91e963e188cf11011e063c087a4a30323b43f0517f829e45dc0d248bd91b622f28bec23d041930a6028817a97b31d9c3b1876118522f64621517b81de2aea694c60d170d2e0e3048b829a4f1b2461b4bd98c722f62614c7670ec230a262dc7670eca187c3b08c4115fa2e1c60d860d0046316a614c6350c762f4a612c1110d9232d2375c3270dd52efe5df83e68f4f1e143d34bbf802e2cd61ea8b350ec21d8c6148767184a0f2c13d8bbf0c6e33da639d09b0bfd2cd659a801507cd309e0288c1181f600325f4c051035d2cd63b08765184e1d9c6128b350c0e304259acd270ec21d943b385eb07ae0f2c0d98b350c321d846948be91a4e1d8c6148767184a17d41eb83d50402080c1298bbf01de31cc55b51798ece1d9411f86189a531d943b08c270ec630a434e9179217234a28bcc7610ec630a43b38c2507aa0f2c8bc4d2787960f543b08767184a1d8c6148d2722f318dc13b8bbe9117222c2ff51778fae239c3e048af8f0222ba8bac3d107961a6417d4c73832e098c31b805f011631ca420c8b1108145ce34a86e6a2e30064006516f803245b6009826084b30f541e8825904be0044006516b802645a6129820aa2cf0804139516581e643825fac7650ec62fd28b1c0f10019458602c800ca2bf0db4399515d8d2e180a8adc68f0c052fde3c287c897eb1a4435c4bf18ec21d945fb876717ea2fc430b91598c0e33c28abc71b1995455607b8360a2a703dc006515191ae222a8a7c3dd0092107a85cc6912171219e02a81948ee7001443388ab0ee543b60e6818c8f13235c3c44217a196085a400c80121da0fca8a6c0f922970154006514985d207fa8a3c7610b9617e28a2c39d030207728a1c5870b52444a8a0c2bf0402095a89fc75d0a6a16a42ed513d8a6a1d7419883910d9244ee1dc86fb0efe209a889d113034905ee1e185e303b905de0bd8177001944e60f681aea2671d642c0871d0bb644cc3a251378c9244d62ed9109226723ac43e511fa23e1d22895c1ed06ee0e641ec4575a25615d20c8c2b704ed063e0c8800b031d1a2e3b3868aa263164c2ca83eaa25f1094249512d8cea1952895c57909a544a62128456a23f447c1dc51278d2a0b7a892c0510101448e29a9112919b1e14444477f8efe2332889c5db0fae239c43f419fa226067a442c1ed0b4601fc0d8486d91ce21b23c1c783110a176a890c3b92212447e41188eb91da23aa88ec4250ae91ede46d87b69f4b3eac2ad8fa4a23705c443287cf91821f3a88cc2bf06f60804138511783de05642f883d8a22b0dec15f83d882a707bc0a941d783d6075a889c7dd07721e0c4154cdb99ae336c1ec50d9a1b21eda649cc9119260f620acc1ef02b144461cd8360a21f07ac1ce81d68ff343643fc510d909621923e9c7d310f62382885c7fb0f3f23043cf481b91da206a3a4c7590b6e1d22884c7590e91441e47387d6a20b1d7c33c83b9115e22c4414510390ca440646088dca1ff1a54301487191da21c287ec6950dd1216647688589143235c45050fba196084a446c88d0bfd30be3fe87bb91561eea615c7670ec61d84617864b185543e61418c80a1ef17ac2f180fb01ee15da87ac3d5079643ce00c90f1802e09ea41cc87b10711dee3bd8800a1df20041fa90ed8ef620ea3b6c76d07b620cc1fa50eb87be43723cec8db0f39435e1ed846321ad43a63b387650c2d439e41c887b0ffd439600983e6a1c71dcc00250e18026003286fc7670ec219a286ec3f50982436e41990d991b6218a86bc627216d212e460884a8ed31da400247f78ef61fda86ac01708a20faa25fc3df097d429e00290a703fd05be021819902de0434869c7cb0f53235c3d450d1808606640b750c983ea4322434c87b10d1224644885fe8d430f7c35090cf8bfe12fc448c891219b22ac43350cb8bfe1fe446d888ca1930a0c10b50c7844e0852862c0170019430e0cc810ca18322442ff50bf91ae1fb23cac8d70f2942f61ee86270ee142ee06b804f017942e63b2876305ee1aea85bd0b30845213e43d884ea16b005c85147718842212c3b8876f8ede0012859d097109542c684c8848a15f1d943b085170dc942b61ee85fea13b42743fc47778bfe224c3bac7770eea0012855c0f3001942a600290a78fda235c3b4406d80960994222819900d9429600790a3809e0032850c3f5213f20cc84ec76d0ed71dac002509b911a426646d8832a12f1dc484ac88f0bfd424e37283210a494246460888ea11f236c3fc4d1387b60f74689508d83ea336a845ccf1044e334a844c1f5042d12ee1ef84baa10f1294159860b0cf1) (ReplayFast.packedGroup 6 0x1df440987630ec21d9c62183710eca31040e1836d038a2fb434e833505d50db60bd801100e21d9c3b08765188217d41eb83d51706187c6558c6f033200e466280eb04b301548b141c582f600440fb80c90efa20243b08767040208f41298bd306da42e42f885eb09e60f9c07d81c504b10db63b187610ece310c1b880710bea0f5c1ea80eb1576017c1578266838b01c42fa85eb00ae115a0e1c3d507a20f2c1e18c9282f7070c3b0876707ae0f442f8815b15fa03f45f685f507aa01c40778abb1836316c0bd820100be2f4a0e1c7610ece306c0d7c7610ece17d41ea83d700e203bc55d85f107a2056c626801f15f905e63b387610be20f5c1e880ff02f105ee3b087670bea0f541eb807101de2aec2f883d11892007c0bcc15b15f903263b0876703ca01c43b28c410bea0f5c1ea87c101922bf42a1833b029a006c0778abb003e306a064c5f107ae0f440ab88cb00e21d843b2876718821d5c2fa83d707aa070c61b853502f22aec07781c500662e1c30f833918de327437d8199019105e63b087650ece31040e18c3702f22fb40d7836d067205ec5c3436d8ec21d9c0bc8bed038630dc3b087670eae232c3b28c410a6a06bc2f883d707a20f2c0ad817b09ee00441b682fb0d321bf227bc3d707a217c40ad80c3007105ee1eb83d10be2056c00d87610eca1d9c620853510fe1e843b18c430b2207943ab80311836129c2ed913f01a616d461d808d16ee048c0bd81830019070e3b08767104a1d8c621837103ca1d946208757025204ac5bb8bf106620e4c1dc87610ece05e45f687e303ca01c43b28c410bea17c41eb83d507a2056c0d78abb006603ac0e2861f011a32746378199038506be03887670ec20ac41578b8722322f4a0bcc7610ece1d9462081790a7e306a0bcc7610ece1d9462087c102f22bf419a876318861a7417188cb0f4207943ab85f107ae0f4437e815b00360db40d781c51576161427b80d48b0b1d9c3b084a7183513de00d80710ece1d841ea83cb07860abc1548bd317c6306c13884a722fa033c0468298838b00cc5c141af87ae0f443b087670eca31043e0817915fa17c40d78157066a1d8c621869d0eae232c37c88250fc60dc40f280710bea0f540cc80c9186e04a40958b7717e20e4c0e183b9011a031c27b40c990fe1f8c3b187610ece310c2c881e500e21d9462087570bea0f5c1ea86c917e2049c5bb85b50bb6071404680c909ef03ac55d41af8ec21d943b38c41066a1d8c621869d0eae232c37c86fd0f8205e457e82e3035e32821b6c031170506be3b187650d820f5c1e885f102b6006c361887f107a1d843b38c430b22079462087570bc613b464d8c1b170600cc55d84a70bb6101c27b83ed0a4630da0bcc33503ca150c07e814a80e31d8c3b0876718861d94620805b17d22bf40f38543067630945f68071190e01c400b87610ece2f645bb8be915fa079c2f583d7079606bc0ae805102ee0db40068c0911c605e41c6878718761f842d781c686db1d8c3b0876718861d946208c2517da1a741b680170eae01440bb800d181205e461d85850e361cc2038c7670ec22fa457e8bd916ee044c61b810f184a2fb400b80710be217ac2f183d7079645cc29380fb001a013c028919101fa32340db8c78984b005c3b0876717b22ddc038876518822fa457e833b0a86016c3b18c430be217ac2f183d7079643a48b98c25217231ec006804f00a245fc0d78b470b220dc469380ff1862328c0878113022230dc5f8852709860b3461d8c0902c6455a651c7610ece0f2c2f583d7002e2fa457e807122e631ec0068051035e2d1c0298bd916ee016c6608bf1063a0b346518161181131ee07980fb059e463c65a8bf0984b005c3b0876717b22ddc5f48afd184a31ec00680f3059e46346584c7b8ec21d9c2f583d70796013c0288053035e331c5a34c2580e245cc87480170ec21d9c5ec8b7717d22bf43b18c430eca31042f885eb07ae0f2c34d8c3109e603ec00690b500a2014c0d78b4718f633240b08163181230ec16684c317e2309461b4cc9998a1bc466451738eca1d8418f9172a2ff1d9c3b085f507ae0f541e8801b04c203b45c3801d1575201e45888069a4f079c8bf4cb58ec21d943b38c410be2178c65a85271a4d457e3b2876309da1a3c35c4cc381e232ee028800c8f87233c3e14bd997b243142f183d7078603cc07b81da990f2d1c2c880fd22be45dc0a54c29904e0ee25ecc3d7009e30a2038c017197642ac3b3876107ae0f541e1804f00a2321c14c817b17c62ddc0498abb00e601c45df8bd919ed32ee3b0876717d22bf46548cbb190e005c006876318861d9462085eb07ae0f2c8c78bed0d3a330c65080fd01ee46460d78b4699872fa465487610ece2bf465d8c87002e00348c787650ec61aec3b387610be2178c1e883c30d1a1a3c19485271985463e3b387610bc60f5c1e182cf01ee2fc40ed811116ed46360888bf0990f1d8c3b08767188617ac2f183cb0786013c028805306c215e46438c090e3630ea65dcca90ec21d9c5f48afd0bc60f5c1e1808d03be2ddc08881b717e246348628051197546363b387610bd60f5c1e582cf01ee2fb40d78c8d01fa2d1a8c5c3d507a2097c62d4cc3986e04545f84be9a31203cc8c59189021e016c3b387610bd6178c1eb800d009e01440298be902f62d1c5bb8cc117e2)) (q (ReplayFast.packedGroup 6 0xee23bcc829077101363c9804c800b1de400244bd87be12f2260c3df0981071e0f181c68393078c0e440d383d2034a10ac1f50429084e0fa821287eb0f6c1fa41cb83c6072a626c629189920f62e4883c91c716fc4714abb8ec22aea35bc7630d6d23963b188e495fb07c457e4785802e1e123ebc1ef0fad327600c83e899370dd40c840dd80220372398c1e90e610d9e2c38366991b00448be4c8783e64522615c1eb22892cd61a2914095072cd461540ef83e203ba074c1f101d1039e0f880e681db07c407640eb83e203aa0d6c1ed035906ae0f681aa836307b40d841df83d6077a0edc1eb03b51a263b386888d0f1d9c34346858ece1a12341c7670d0523363af908682b707bc0ad415583de05520abc1ef02ad1c4e3b287128eab1d843aa47118eca1c42387c7650e1d1c363b2870c8e171d9438541d983d607620eec1eb03b91d4e3b087528ea31d843a8474f8ec21d3a3a6c7610e991cf63b1873c8e771d8c39d47398ec61ce239bc7630e6d22160f88a82901307bc404482787022212402c3b9104e233c402482d8772176c466882c9047208c1dc4c7b877220bc4164c79839a02ea639c48d07f931be02780d70109219e07881cd10cd31860fa90c698b718b43128fec989b188c8094b8580aa2e12620c3db09f23102454c5ff212222a2150c2831f650a7614e83bf0541312602490d6970f18a45c34c4387b6310a406c8ed1019311684c87ee988707d43e04c418ab2437261bc7650ec217c42f18c36842f0f6c0fa86291882085c1fa4c418c520f6c0fa8c7291bb18a43a088dc842f2cd410b4c3f801e330a1f8d09f07e11fb60f987ec987714041fa4c378d2a424c3734c318de21b42616c571087930961ed83f50da220dc461c8ab118507fe0f981fe91bf22ac46f4c219a1233b427c8ce0983f1ca427b483391b620cc60ec3db07e11fb60ff85ff22a21fb260dc5eb0bc615e407c85729833188c8604835980e20d2604c3db21de42225f6cbed1069301e46088a897e31d0439248dd8e4a425c46e4bed918222a432b48118fd2221c4084be9863a04ea5bbc7670eca1d8c5bb4be38e4a440c2604bd981e2073409d4bcd87b64282448c89109812ef68658214970f1d0432b4b85839a0302453c8db114d2e0e696915f1a49225644a85fe96ef30fc5c2860d18312dd638e871b09ed2d9e38b8bac968f2ea438c8bcc966b193c3268070911f223c8564aab95562ac404f8a88966307d487d4b159842307c31b8bbc8f9317fc84d83f08efb053c204877d0f912c36357860295fb0b040754abb8b821d52553c31905c20e740994a83896a0b2407648e5870a1cf2471c4ab225d19e63af8678907b07bc09481de8d6f1adc2ce873a836707b40d94825858209da409c0fb09b1202609583410fad20062ee85e108ad112625184488fd7176c8c181ca86cf07941b3816503411f860f480610b1e06923d2c33b0a86176c3d2814a8fbb014c21b47d78a92055a06ec0dd049600e23e0c801042913de87484f68f0f1a4c857478588a2014c041477d905e21123abc0ff0b16349a398c2b5095203422e9c68d0dc91616028801722a513de3b087630eca3114038915918390f5e28c813486db221c3ee42ed8d1a180a065c0cb168a2cc40b48b0c8197032c5b38163180d0bae3c287ea819705940b08b74819303245418065154d03260308063162901c63b387610bd60f5c1e58071019206cc5a340c980e21d843b385f507ae0f541e883cb0786032408782eb01de445c55d8afd01962efc0308c49027e317a065c5f500e2032c2f5845685d7032c03885f50bd6071422b8b34838b004c0e1c43f07cd05e60f2817882f714ec0f2833b01fe05e60a791770341032e0bc817b0ece1d840658c3b00b243dc87041798ece1d840658c3b21ee05ec02c800d0ec21d9c1ea83c307960f44064810f222e2bf42fa83d700e203bc55d8c1b003e312403081791669032e0bd80590192043c3b187610ece310c1b881970eca31043ab85f10bc60f5c1ea83d107960f0c2a880cb0ba616ac2d785a9185a2ddc61b81df0902149429580f90d261b0c0c9800d22e6004c88b8afd23160cec30286fb0dce232c166877d17da204c34e80fd05d9032e2a8817b00b2065c06580f70325032e2a8817b00b20574064810f032e1d9c3b085f10bc60f5c1e883c301ee06340ef815701962bf407e8bed059a0b4c5f88115186e1d943b085f10bc61b9c29581af89020fe2065c0c9021e01c43b387610be20f5c1e8815718be032c57e417b8192043c03887670ec2178c1eb83c303b62ddc0bd8c3b02c616bc63081c315fa04445f880cb01fa2fb466587630ec21d9c621871b059a3022065c7610eca1d9c620833b0a861d8c62183710b22079403887570bea0f5c1ea81a10fae1df43e0887f029e176c00d80cb22f505ee064810f0ec21d9c2f883d707a206bc0bd87610ece0f0c2f180c9021e0f5c0ed8b770bd6044c61b81c51862130c2bb41c581fe32320e1c0c9021e46220bdc7610ece0f0c2f180c9021e0f5c0ed8b7702c205ec60441af82ae2bf20bcc7670ec2004c1f08c1b186205e40d7417b87960f0c1b040c980e2319c06487610ece01c41e583d502f609ec5e9826519a503263b0876702f603243be88e50ec6310c1b885910eca31043ab8d290e6645d45f6417b82f600441f481f70192) (ReplayFast.packedGroup 6 0x30e61f18c23802e115a60dc7670eca17d42f585e31872308c60d85791946115a87accf70c7a2e243b38765087e18ec8b68bd121ea0f9a8b6c605171210fc31e8cf70c7618343b383e721ea45bc5bd4c3d838e2dde17585da8c7b1d8c3b38b89148a291c5bb8cf70c4a181444588a1248e18f25ebc01322992f2e0078c2697132e2467b86070c6e1ca45eb87171a061d942f585e307aa0f2c85c82731796457c2b94bd78eca1d841ea83cb17ae09cc85c8d028d9b1d043664b8999ce181c30287650ec617ac2f18b8922da49242b98c3d24971564676524989b61d8c3b28a4d0c5a0f748af888b11021a8c68151aba3561912923c43f22df0f9c1ea83d122dd4916113821297131d943b18b770c16181c5c45243847a082a920c2e903f9302622c8c08a47f1a4c301477187ba1dc28eac2fd05c60b72690c22323a934761ef83dd1a3a457c690515587960f0c8aa523d8d22180a910c43f07c5305e9108cfe982b1d8c3b08bf9182e1c6460a50efa1de0fd291dc7670ec20f541e1829b0532121c33452398de21b3291bc7670ec211fc334523590723072919c8df0e4948c61418212a45f011c3ba412d825a076a102c009040a0b7a03ac055031601d405c522d8c2e33c2915d0e919e148a62ac84c0a44f230c860522583ea42528b6c3d507a232748b683e8a447149c1fd509b8082426a65ac041196943e61ea83d107960f0c87c8cdaa443343c3a08d08a43f07ec90ec7ef2437423c10a52199106184a424c41f106720cc4244791983a1e4441d5217847a087290ac1890019484e3338754a4230d0c388520f83d221f441587810f86034c1d9814ea41b001c905c0eb01d20b1401d41b18b3e0ddc0d852098b2615e2903c01907cd48161c08276a4070fec2a38616a4030af434351ff853a0a7c15c821ea3fb0e9c0ee51fb802e0fa28fcc675235619028fbc6f10c1d47d606080bb23e70aec07751f190d213028f7c2cf040d34b613e8d2ca3db03cc16f51eb88c2107a8f4c4f907e91e6e3cd8850a3cf04cc8f2c54902b5478e27e84bca3c30c1c10a51df857e09da8eec1db018131b61bd82b707b131ae6368c6b07b1476e37886a4a3b315340ab51d785861a1a8eac2e30419474e36887fd91861ff28e8c2630415473e27c83f2a39b12b41fc51cb847e08728e4c34504bd471e17b82dca38b0b0c10551c3802a428a8e0c4f507f546fe07d82e0a37b14641fd408b89560f8a043c08b000e021a854d0a903f546ee1bf873aa3730d0c38751b788f20fe28dac0fb05bd235e23188d6a36713b41f451b1881646be420887ca34f469c26b51ad802e0f9a8d5c8a1111546a627684d5234f00241f551a588c6468e41c83f4a343091c189821ea33f069c0c9488f883e212c447519d895a1a1a8cdd10d097d466641c83f2a32f19d43085195851e464e121821ca32306340f681a90bf1463e26f84bc9993156c664518d8dde18628c5c33b1059462611281faa307004c1f4517f88c20fd28bec307211145ee3f483b8a2ef11648bac1b50181458e858842291cf239c46251598efe23c242ec85d10f9455e21f915389b60faa8a8c01707d20f9c2a2859b0bf1452630d8617228b0d348a1c5470e1d45062a884c0a27f136c1f4513397c61d1a897c40307e5446617e91178446087a88ac6f10d4d444e47385fea1f7118c20f90b107e943de26d83f321df436c25e50d7827e047c3dd90e2a18f136c25e42f985f208ec10650c5896603b2857c28f215b08e410e50a188aa0faa84dc0c500d5425e2318bcca12704fc082509189f213f477a5087845e07ea696c2fd044134a611181fa9a4f13d4692c45907f9332e2ad83f907f6116427a8cc9884644344584cc790d21fd2662c2970439330e22c83f8998309f4339866c996b03143b7879700d532c618e8220995722243224ca380a24312650c8bd0da130b61ba827697c71e0c47a4aa7901e1de2476c01907d5239e43484bc91b7006410748d78386107a467c445083d230600a8cc29173207c2ed48b785c607fa458c55b098122ae23183f48efb15043be48a387be2f8a44cc1e52225067e0f2819e912f07948a147a5871e44ca3abc1e70f4914f629e875682f7162c0bd488780b230b243dc0f3154d210e009803a8b13004c01c44498b121122417c34522291bf63ae86fc8df71d7437d46f78eba1bda0d1c1e5034506860f281a0834b07940d247458eb21d123a3c7590e8d033e0f480ce8df31d7437c41fb83e607ea1f9c3db07e507f60f981fc81ab07a406a40d183d203420a7c1e7029d05260f381488297079c0a5414d83ce0532399c75b0e65107e1ee841e88430f74210441d87ba107220dc3dd0835108e1ee84228cef1d7c33b481f905e207a3efc82f0fbd208644388428fd3221c3f44005904200123dfc8210f7d1ece41087b28f3720843cd479190421e423dec87b0f791ec643d87b08f3321ec3cc478f90f61e3a42ec8b110b921564588854901f22c4407480b9162202a439c8cf10e521be467886e907f233c41f4819919e2062026c8e7009921e64738878903b239c40e487791da21da449c8ab11711f4645587d08f5f22ac3d748899182228a3cbc8c10f2d220e46d88988f17236c3c5488191ae22da43fc8d7112d17fe44985fe8bb722242ed487d9106176a415c8810bb520a643f85da8f2721f42ed43b99056))) (q (q (ReplayFast.packedGroup 6 0x315400480f701f603cc6368cd698eb06dc4904c6d8bca0f3c0f881eb03da0f242f683d3078207bc0f98c93199e32e46538c3318a204fc48e8921033206dc0b18c6518fe24f4041911d017531560f99171199d30ce0f881ef002230ca61ac1eb03de344a619c23d00693086111803c982f1a5c26a47c187b61f0260ac4ad0cc20af43444be18bfa17ec3b54bdf8b9207625eec12107ea2f6e3df883a979f17141ea4baf801242643c5908f07e600ac10a84f5027a0bf409b4bad873a170c0c281da96eb18b42af842296cf0f7485b4b2fa11e42641f986c904292c2617b82da94770e0489c48e38dba46e2417c5470e211d9e2a284c30a4d1d961bd8375236a149a093c12702ad1d8e2e383a50dc61d423b0c3830e791bae2a7834f02b51ac616480ee8cd71a4417a82da8bf3153c0ab45f1a1ca056a2f5c5950b36135a2f1c247062a087a038c07118d9174e038915089ef01c48c844cd80e220ba1ecc07122550f5603885f887970f64038c5d31a1e01c43008b09246e437c22c83cb16ea33841ea8d090d2633b4875807107aa34243498ced0c02174c584923719c21d9c3b0866b247613d427d86eb19510f562e98b0900e2180486f923719c20f6c68783cb16ea116436183d519da308486e43cb87aa0f2c67b85e30be201c430085d3161248dc34a85231a1e1d9c3b18b2f18421ca461a43d58d2e01c21e5c7670eca185c1e585d3161201c430090df08b248dc6878cf70c4a33c46698ce103e60f6c446888b213242fc60e860b0806315400983e708a230cc0fd43cb99ee0f2c13185d300e218043b38761161219ac91d917921be17c42f580190416083c8b783e908521ac400684cd09e50f2e27b8d0f00e218042e9876307aa0f2c51d801911c615445b3845104ee2f3c5d64a3b89ee343c38b88e380320f9c00c85d3161201c430090df090e48dc687876307aa0f2c471845104ee2f3c5a344f78ba601c43b083d5079613dc51d86370032114413b8baf179f0b4c1074b2f80e21a446814b0980e21a446818d0f1612422c27b4b0980e21a5460b4a83a1ee2dca448c163165d223e020877480e301c467b478797ba2f7c38b8bda87a311bc0e482eb10bd0f0e35484bf10d222ea10bccc7097d01c60388c150c0501c66878787042e1c5c5848070842f343c32385d30eca1d841ea83d107960f0c27b8c170dca1b9c27a82fd111e2a0c8b98cdb21f2120410b8ce0911f191c3b387650ec60f541e1888f05362f8433a922c911f191c27b9173182d1e1e2e986030c8e1d841ea83cb0f0e223c60b90b900e213dc51d82730c6e2f3a3c3cd0f0c4a1d943b083d507a20f2c1e186e50dce45cc27a82fd211a336c687821719c21e1c4488cec98d710ac3014bcf88562f3a60ac5d30c5e33fa607c23d043d2fd622890e4961319d49154b01911a220c8cb4acb961204445654ac19602044c5604b4d95fe2d4c0b28b4c97ab035c01b45d38ba6343a5dfc1a3177b1cc43c087da962b220c45e861322321b422e9d0e90ba528ee6078bbe8beb07d45de45d399ee174c92385f4941708ac10947c98032082a2e9c7c90bea1e1c67885d319ce18b41ee87650ec60f541e587291a121bc4526888d2182220c449861323b6088c1718a0b146b0824879820c94171d943b183d5079609cc66981f917a917d66788a0b0ba617d42f585e30ae6339c676855919763052505c0170beb17ac2f1857319ce17d422b914f141633dc2fa85eb08ae339c31687670ec62c542228bf518d628ec31a8a3498d70f748674c5f90d212fa5fac4db17ea31d426f8c5e962b0f541e582771629282e31683dd07aa0f441e583c31a4631ac02284450842282c859514fa496339a65dc3cb0786455465d83608f931f2491546eb8eca1d8437547c183ea140418387c098f3015463c50f7980a05845a14b158ece1d8c58a50cb9142211a845c72919ed344e18e813298df003c6374c81a17e07f2633c55b097d10162518404986f012c2114c1f8efe20aa454c8a9170d304e91386cc91230f7c4484b678ec60f541e583c308760164029836104ee2d1c5ba8b66981f01c431a84f6981b19d44da4c0b80ae03025f4c0f317d12f9e0fa90cb2191228e3a088a2976313f44484b8180b215c421d4b5796ba2d5c08a8ad4911f343c60b8c1f1a0521260298451087120ce313888e8f93174c6898ce719ee2ec45f38b81002e33843e48833087e46b2419c627109232042318833229d21263b087670cde09f43138605052e42341ea83d107960f0c6878cdb0e52425459888890446422c8e886448f9333845c08ce719ee189c68985d308b246b421f884900021f225c0cbb119ee339c2e985f50bd6115c5c0844518cd2f9e2fa85e30922339c67b85d319c21d9c67f867508c2304a5d8cc371a052e063b387650ec60f541e58c0b181e30348b3869d0c122ec45c08be6986f174c67087650ec6457c6768691186e1ae461090f6a2cf1d9c3b18c0b0c6e303a5c0d167170143d622b83e69a3b035c2c44c3399ee334c1328c66983703ec26b4b89807e00322e9c5d31a1d2e0e008823d007518f600892428ba72e240388cf70c4a18f438b872921ea306c8b692491a0634743b38a352182433426d915f0ba613d425d8cec8ba701c43b387650ec230cc36285d3097e2e0a924c5eb0bc615cc923d15f1a0545b62fa85eb07d2) (ReplayFast.packedGroup 6 0x1cb62f683c90e7a07ac0f68a8316861cb467a4a8382c216445b9478783d607b40f78ad702c22b32298c75d0676150c60f86fa855f191c0f881eb03c207b40f78b5f155e30145948aed18061d6c2c8833b0a861bec46888d3115e14b4600865d17f616e42508782819717b41e4873d03e207ac0f081ed0bee0f4c0f780cb0eb22a0c5b28b5f155e30145948aed0b7616448bd8531055e0ad415882a9168e30045bf878723ae1a2c30a866118062fe45fd8543003e129c04a887d241e1e040cc80ce8a6307b459485ed07921cf4602859106e207ac5af85bb072e07bc57681f1155e1d640f0853117f2129c2a0882c8a6307ac5af85bb072e07bc57681f1155e1d642f983cf03c20cdc197833b06662dfc5f78c0317ca4b0460084a925861c4495486c30dba2ff48848bff0a622f8a961c6050cf22fe445985410f054b062fb83d3257f1854345517b8bda0f2439e81eb03da032c5418b65165230141b88b5f0b760e5c0f88aaf0eb217dc1e986470d0e300432582b509521e1c0f78aed03e22abc0f58b5f03c20f4c1e0829b053e02348bd8bef04322dfc00e833701a61e043bc517b82220cbc8bd81ca950707ac0f6871d0e322a0a5b2c1eb03da1c5c448c89116c94af619e8328a57713e48c752b9a54220ec60e52b78b3244e251dc59914751dce3b984bea56b03dc1ae82dea5671f3c0b652b1868e15340ad52af826217240ed52ad8a6616c42ed52ab80fe43da954c3490d6a1c4a953c2c101dd4a960238004a54713bc27883d4a54307d40024cc98096332285bc62b009242da88dd2590aba446a94fc43b095610f294ec01307c94a6e41e854902520ef40ab52998b2a115a94bc01701014a561e383bf030a0d8285bc3dd08ca42da949c851084543b6004800721d94a462e78750a51f0bdc946c6910d7d4a2e07c88870ae24a2630084d8a143005c850528581ee0b7c19e82e0a50710949034ced8732083c676820ca503139c1f4527b8c46222a934c62f087944b63d787f2a20712fc8818722a1e30e0c2ce85a107d623b487850cfa12a301c8964cb387be433a20dc55124d232cc93d9265007e07b40f880170102020c21f81eb07920f4c1398ce519ea189c05d84590836213486684bf24fb136c64e527ba4d632ce93e842507ce1544934927d085e49ec94185ed0be612dc26d845900124a04279928505da32ca3b6c76d10c54a0e93e927b08b249a42a8928900124a0c940c1eb03de4a0409a5289a4fa10941f5528784ca07ea942c3f521b612ea941d0eb09f6329a940c4f521d549ee93d9279007e49c466f527f85ee08328fcc62323f1228e31488a2a4fb49ec01f81f103d602ec93cd27918c932ce27c84fb196549ee0f881ed0f0949e60208c7ea4ef088c30e527583e207ac05d5273a1ce3072938c1f103d6120405d526f85d21aa2934d26903e207b46758571197249b6021878518c949a6934926b99ca012463f5269a4d2499467580f9216934ae316862b1a550f5e0f581ef01ea0f5a934cce5009632e2933c6ff0d754996632804519c946ae39491aa98531f0c61452638b760e5c0e45261879e0f241e983c11925497e1668132a4bb1bfc30e47a38efe1e8a92dc69105b9272625789c8a2e70d148b952598aba130292bc35d0795495602a81cd10ce03c40c592538b3206ca13cc0f3027604cc2a485230d2e0b741b991be84eb09d41e38278a4a30cf410651eb8c5647aa296c2b5095219e2294c52d0bbe14a2927c33b0df1443e07d869724a20b84887839d03ba145492752518d2e03ec1d18ce703ba493e2e184d8a49b157425f524b8c02088410f82dd05c20e6c15c834505ea0f2a924c54507f5491e2ee85e90929490e2cc857684db09b413783ca8d6f0dfc35b523b81fa259a88ed11d240e166c64e523787fa1d8c3374689a39a1a22916cc1507f148ae15e821ca44f18bc2438438a427151c38551d18c5e21228c8c789005145e627d84bca2e70cf410f517189624802191c323044145be2568682a2db08f400891cb041a18f48b3c21f07420cf4038515f8682087a8aac815100533de2cb873c8407080c10e490f921e33dc4c94a1d880604fc49a49cf847e0d0c10f49c9857602c407549c5939e27144e4864f1439271632586491389288e2e08750939f288c524864d139d45462a58c9ca1170ea4845514f8b960e961d2875091730e3c45c8358a2570af4345511d8b8a32742a283d4a23319d4320510d8b9247f287cc373079543de2d181b2a1e7167c0d9424f8022093c10650e98a8a14aa86fc011047a291286ec297044142e62cd83d4948b082c1bd820c941b08fc10f49bb895612524d3c9bb141a269c31b8a129377291431c8635137529164d9863b148942ce37386ed211b151c389508b8b96484a691c9ed145e1b2c52849eb93d629243638a409a270d2c0994d0f8de204fc4a14d09827e00aa67fc55919fd2f6e1c183ca900b2f6c08f4231900a08c2681c249043933fe211910d098133de00e893e99e30ddc0be913899db0cfc65d4ce7874604c4670c5c903bd334e2e685cf0ce132ee15f8375079531b611f861c98ab0f3c0f881eb03da0f241e983c103de07cc62a800b18da30d46498ccf194e30cc628813f11f224744908cbb197201540288c7f018a319265dc199036e31940278c7e995306dc0cc894e98db07d466b4c5583ea)) (q (ReplayFast.packedGroup 6 0x3a623b6c4fb0eda45e296ec0d7217602ec600c3a703b52126424845108b230041d752db81e63bca96cc55b180a21ac25d52d789f60fca96ac30d04414b4e01c81528103020404285a322714b462df9208a59f012c719516d87f2092410e821f11c645b2966c2271ca934f611382251a794b2e442861ea5930d8417050c58102431404452c786f609ca962c3490e254b0e1b98b22a583224c35452af844607f2956c7290e454aae0ff8645255322243f8529f83f21a92948c83b07e549c6124821ea4af0e648df525186ee44e2747ce8f1cb1493e7288d138c5639625e7c43d253e2f3a189c3131a26087a8dfc39b044146d6122821e9cd739ac3788e629d1f188c3148e8ea3170d040ab516da2da462a8d5c2bb01d9462e30f84ad0cc21a1a8bdc3a90ea545b615e861ea283165c39b513b892616fc2e2825ca19f03ec867511391261a9a87dc55b0841433e18f82dca12f092401d4e73869a1c4a67ac31d0af9332e18f80f705b932be07d82dc995b141c1fd4c3b89f22dd261ac50f07f530a63fa81fc983f164c2cd843a982f301443588b098271fdc9208e20980b012c0024c0385fa15f223fc47f07f111360298475089a10e2600c55121d52ff61fa8bfb88b2450421e477390a2108220acb5b1129104e20984150ee52fe65fc862d0c4a39ca5fcce790c4e3a3a5f7c1f517cb15643168cb297c31bbc3744bd59cbe189472b4ba78bbe15da46bc04911ad0d560f3835496ff188c8674b7587be444a5b9c62918252dc60258cca8373079c0dc40cd83d203325b7c39924ad2dae02490968be315342f84b018c462c0227bc05109ed1df60f3877c8f4b16b43d2453183ce14c25b2c49d25592d8e0f98c1896c307cc3ba4b5f809243ea3abc75d0ead2d7625583e68f0f0aac3c34b5b87b64a825acc33f24a12d5e0208be096ab003c5ea4b4787b630ea395c5430e55097634b881284b709741e6825a9687150c92741278682049a3b3c5bd0ecd2d060798c34967f012c5ba4b098d222c2253bc0f314ed1cb61cf872c966f0e8c9574b2f87024aaa596c54b25512cae02b927096530eac9484b27986645b2471c54711c51ac625a86b0964b03ec60b45f9869e17e2511c39f14451d862d0876096471a5c8df48e58d2e46d22d2c5a511c92c7e59786129633154427a84d8962f003401b80f1162b0d2c0ab4b0b895e03aa581c38315db167439e4ad585c22b0e1b982fa955f1354545c00907d115f607982dc8af715f42ee857a950f137c6594a83851e0882540c50107e51fee60387fa94ef1a5419082dc916b1a4435e48918a7e181c37d48758b2e1cea438c2ab0cf11e1e32686788e5f0ae41d0821905311cb62e087528e570cec37d46778a420fea29bc71d0a6d155e36a86028aa7086414d4537871e1d12281d0c30f521da21d8c8810d510ebe029843a875b1bc458a4395890e49a21aac54323150d4e3a086d2865f007c5d340cd866e0332157c6ff0c2d06f64538652837718948d541b98676150c89d40cb83d607b40c78cb9019634320a5c4fb0981033600e82b11852053a065c5e503d607b41e081ef01961d440a586db0db204e406681b90f0e06ec0b08b391646045c65341bb83d607bc09c8b5916da045465341b983d607bc09c85ed07921cf40f881e103da17dc1e98b5f155e30145948aed17fe2fbc3ad859106e2045c29b85b5065e0e4c6568729195e1bfc3458c01056a12a441640cd8bca0f043a886c30ea617b41e4873d03d607840f785530aba155c0dc81bb06a61d6c0668163037a2d5c5ae8537105621cc28140cd8eb607ac0f7813903e207840f68b0314ee2c7c5938111065e0e4c29b8503195a21d4438872f17ee208c3c980cd029906e60f581ed055d052e06585ed07921cf40f581ed029606e4157c16902ca1c6c58541b98bca0f043a886c30ea607c40f6835503720abc0de816314ee12a42508b2b0cba2c92157c1bb0a860cec2f683c90e7a0d4c3ad85570aa607c40f081ed0bee0f4c29887830c0a234c34586f90e5620b4157816314ee0ad459542af83e207ac54382b516c106e62f683c90e7a0d4c0dd85e507821d4c32387510d860abc0dc435583d607b45b1816316590d4e0f581ed11210abe0f881ed037a058c1ca8a77163212a432f8b2a837b07c40f58a87095212845b0865d16b506ee0f581ed03de2b0c0b18ad483730ebc1d683b10aae154c0f581e103da17dc1e985430a621e0c30288d311661a2c37c87290cee2d840b18b2a829717941e080cb0ea6191c3a886c30bda0f2439e81f103d607842fb83d303de06ec34588b506a62d7c5578c0515da300c600875b06e20cec2a182b509520abc3d38bf718f606f40dc87310332052a1a9c1f103d607841a983550f0e05845b88b7315161cb45b748b583e207840f681ef16522d0c5a08a81159a2cfc1a983550e5b1d6c19d8543056a12a463d82af91aa22d437c87290ced06ee2f283c101961d4436187530bda0f2439e81eb03da1814157835306aa1cb40dd8b4102c22dc20ddc7870d8607c40f081ed0eba0cec2a186fb1192234446a8815115e31ec5418531168e05842dc85b503762a0459b8b3906160aa433386e3162d2d1e32381f103d62a2c29682a916de197c5aa4a838c8e07c40f58a8302c22a2c29684a116de19745b54a838c8e07c40f68a810a5a128459f865d166d) (q (ReplayFast.packedGroup 6 0x2af40168a6c95a3079c0f281e3215605dc0c08189157a202412e4acf86823e92566c1e703ca2b34567871715a150961ef8774a15b0a348565423852a0c8aa10c31f2495507e34882dea7d70c7410f5185995e2394106820f061e0c6465d4fa58a9246122c9c5930b820f52072c0e504aa00f20b8c04702e13cd60c2910e9e673e9479e8f350ab23cca7d2cfa50abe15747d04f9fa12213ec7cf4fd7836e26164bc89810d8e26127e7c01904193d1e004820e9e873d1c7eb8f430abe3f227a3cf470aba15647a04f479f9e3d1a60fc6971835284e60f93ea922f25a45098061122d507625686612401506e2ca84250af150661778311195d505e17b8208a82703eca09541586421bb2a09c51b064204ea691c0f3062527be69186c50d9227baa08c695063e1bb2a07ca3114661c644fa52bd96464af447253cfa79e04825d3c593174e13caa06c3f90a51502e07b80f303b5502607b818b280f0e8c170531f81724c7c05e4caf8d2e32baa02c69505c1500e34a874ea803167c89c53ff863a086a118c1f303ea08c29fec2c901d54fee49d89e7022225fa9fcc1db017d4fde16e8ced99da0b7a9fac68f09ad4fce1d082bd07954fc628793ef82b604ca9f6c68f09da1352216d207085a09729f5c545179d0fc620183f0a7d3164c2a285bd07a94f9e2e28494a7cb04dc09d854d0b9a0f5285cc3e907ce151485c51cda39a185a9f1c45107cd42760fa804121394f8639483b0a7bf01f487b53dd80b23cba99bc1f3266d4ef600a93bca6a70f749a951638092458a9a5c3dd26954f6e1ed8774980b0f7460252b987b64ae203ac00900e9433e34990cea59f01249674787893e1e1a9ecc013006d46a634791a8889b18bc22653d780b23cfa9eac0411cb54f4e15f838304ed4f461fc83fb0492171430e85470a4d4f3e3db886309814f36129801104194f2e2de8576a79312041fe52678d1a499a9e3c0f31dfd4e76315939ca55f0b8c95753c58da24f0e377861ca78307940f38106a77f151437453bd841a083c11d826ca7770c941498220a77301146f053b783c6079c08c53b589624eb29d9c7590eb61c829d8c2210dce1ba48bdc5c722f54ebe30e93ad858e1a1a9d5c4f90979383e3118e0ea75318bc17648a389f2228a956c62525594e9e3128fdea74b18bc34353a39fce18b47ec53a19fce18a47f0539f89f6156423090eaa73b13e42308cc8a737118462053998aba40aa9cbc7ff24611c7e3a0871e986f156c61b53958086379a9c9c0451ba14e462e3874ca71f436425e538d83ea3bea9c5c62d1e1d2fc63148bf0a42f18a490b509da13a43229c4c55906a64cec2605387827e047a9c2c86924514e0e11f820aa70340043148ffaa6ff3fa4316900082e306dc0b8537d9fea18a47f7519b98b6404a87dc55b233643ea87cc39b21f13f3e2ad8fce9e5b18a47874f1f9e5a18b43148f1e9e5b3c8c3158f2ca5534aa40fd537b868620ba9bcc5c70ea5385e07b8e16a6ef011c0db937121c54cfe02381b7267e438a9bac6ff055e1874163919c9ddf03dc0798eeea6e703dc75453718f76048290bd0c111860d4a619cc33242d4dbe07b8f46a6d31a349b4536d97b61aea9b5c62520314da637f86bc9ed703dc7b54f6981ee3da29b3c009047e087c167820ca6cb3edc6759166a6c71bfc10793618d7a2c0c35d5217a1be485c11e863d043e083415b83a122e60f2a8b3d1cb047e08348b3820aa6bf45cc038535d8092394a9adc6bf0d720d24417530583ea4c129acc6271fe94d5e07980f71dcd421e85f9086a6ab0ddc0d546558c4619529a9c62b11294d4609f810aa69b4d347f6532b8c4e4caa9a7c48b08f60f5258bcb1700714d36315900ca69718ac2ff48a98c5222a29a4c0f71e914d1e3ff8214a68b03dc74f516da2da0fea9a1c1f31d594d0624683f8a67f1f440b8533d89fa239e4738c30a67721a4462533989fa2dd2235c85d08d54cde1328cb4a66b100c09f822b005543ee02590fa8f37137c25f406d888a01b43cd8420a527012c2319301252542a611390a89dd303ec774533381e63c028b1c46322c622aa998c1f3082d195633a8654882f13ec20b4ea381ee3a8a7b3c0fb01ee3d9a20bc3db0bfe20e443492e10982105c3bb532f9e0203c47a5532d8ebe1d743074853907e214a995c6231fdd4ca60f281e70209427e1ed909f25ad4c9e3cc87f4a64b010c6ea530b836e4c2a991c13d00754c860798f029dd303cc07b8ee8a63f17340ed531d808238c2281c04303e60ba4281531b81e603dc772531984ca321a86dd2d721b645e298bc2c516154c56161868aa627137c8bc53119f7609946ee530f8f3a028a986c0f71e99081e12f8206a617140409053098ffe4222983c6230eed487690e81fca60b011c3bb53039eb218947a8522f87b648ba980c3db25494bfe22c92e0a5fb0b8c0fe52fb907621ac5fe52f189f64bc496b52f9827a042a8cbc227232d4bde10e8221067e098297ac22724814aa69548640a5e70c9c10f52f1a1b61302976c2e909be4bb2614cb6118514bbe6639240a5db042c8969240a5d7012c77252e98fee490260bc4fb07b6305a922c0d7001249123c8c4030f223422922cb55162b2c5401c47fba5a600d232ac6550ff64912973c227045e35c2972c2bb07954b8e18f86e89a13100c1178d08a5c313ec1fa52df81e6) (ReplayFast.packedGroup 6 0x3e4c37889b7149a18dc31d8a41142212c48954231863a43e20a2c1f305f23e3c0b88f8d05460efc0f98f9519a23334a2d832318aa4fe418e82cd1de6051410e828f00e20af415d8f910eaa19d44fb8a49148226cc4c9890f0e861bd41b28230828b0a8c0f98cd1199a07d415c82c7057e09046b281450dea4d0c09f8925127e24a41438932828b07d44a189fb139629044db8145050f0e2c33a8365154e0a1a87cd45b18aa2c8c87c8220a8bb0f2c9fcc21f0572088291bc7411f2d2aee120828d043905c60f98abb1f0e330c0b84c25851e08741639236934f1bc44c0496d8e5229320b8c1f315763e1c34b8cf51de632bc472839906a23e547c6945b01f631548ae8f9712da18bc7c78f8902e23cbc95a8b6f051e087465d82c7246e11e44f089a70bd6115c00b8c2693c31ce467b94290e7925b60f98f970d2e33d47798caf11ca0e647ca83231f221d543a08a5113c2252c3788f93116a1aec275837926860d8409f80fd1aca25b45e581b282e307cc2fe8b3f0abe21343e888df02e21c9471e874126823e4255dc1f30d2e33d47798f951f1a14046128abaa45703f49a14c258d2e07cc3018c251c7a11a42318f910c5e3e22612c69708b232bc472839919ea516c62a8c25052e3314915866f14461d8c12e522b87320b1c5b7868b0bc212d49fc4c2583e63e547c68f910eaa3e3c33a8f970e82292434282c724552aee65782fd03e630943788f9309da22d23aac7551576171c12e545b861a32bc1a2821e86470c8c1869459868e32ba4eec39b07950c8e34b80fb28ae056c07d869728ae055c18e8b2319ea0dcc4ee8c5504820c8c1e554578a92153426a54558a9a462aa27c1f31f0e3e547798f931f1a1404969c6f1145d32365188a2f0d3a275a4eec21f063a47644048b2485f307cc0fa8fb71f160be417782f313ba08f40088035181e315418b831d07964b4c15d821c806b004411e82f305de315401a8c0f25ca08724eec1f31f160be475c82f305ee0bbc0fa8fb718aa35ec4ee8f0302a604fc6468239047e0f2ca2b831726ca4db61d48220a6cb1a543739411215b151c9624c8d9af607cc7c582f91d722774781813f05de054c17982f703ea3edc62a8c8d062e0c7c1e59457043a42b49b292e51ca6005447c80c51bc932360fa821f1f6d27760fa8fb7063a087c07981f51f6e0c740f98f8b05f20bcc1778c5504720f2c4ee887b05c2056c1ce8549027527760fa8fb718aa07cc7c582f905e60bbc11c83cb200208fc7fb831d05ee3ff434a822128463ffc38683a91ff61bc43a08a5085f307cc7c581f51f6e323411d823d26da33d434881f51f6e07cc7c58c8d047608f49b68a771ffe08fc7fb82f90e1a27747fe536d9e063ae417c8d7b02a604fc49649dd8de22772191c39b06452616088898485f30be417181f31f1607d47db8eb926da08fc11d823d1af6513c7818153027e006410794570d2a0c7ca2a54579fee3ff47ff870d0de2250aa27c1f31f1607d47db936d04760b8c62a810f063a513c110839b28a332ec46d536d85c632360f98fcf1f150be60f98f8b003207cc7c581f51f6e0b8c6468d7b0d2233d47818eb9027e3154a28820d05f2459c107823902a624e42779455062e0c7c908936ca8ab315416d9453a37e32ea9fbc69118aa4fdaa28c4db03e632747c5544f83ea23947db8f0326420c7416c544d858a03baa25c5450b3a0f52a24c05100a615e2a23c3a107360ef41dd82fb288b1a4417051218b6e1d6415a86492241510e90382faa883502c09b81daa87f1ba43a85399a2c2003402b81d6a06740cc7ad9399204140cea1e90330abe3d72a1ec55b0ab23d92a1dc40f0b0620a443c856488e30fbc238543985760a7aa1bc2bb0cdd50d6029800ca24f449c1945433881e1592972c3a125c950c61cc8328a85f1774928542b896601e42d18456a7fb12d49fe418983121eaa869d0d302d904763e5811c99db223c9a34acd8d220bdc676411d959a329418e8cd501e6004c08e8ce9191e07d41ef93c10f5e003401f90e2a84f0c846525401857e48129dbc2c104153e96959886495a30b0401a4acd85fa323c9db87b50f524f043e5c4db230506263db811882fb0df40d9411d82fa0b8c647869701f6079c0f281e305fa4ca43d587b703121f2c26a8c1f09ea20242b4811d15a232940988abc8f97323c17e817d05c64ca43d587b703122b3463187ad0f2e07940f487cb0ae2338c02281c500d12b360f381e315992b460f381e306fa06cc566cc3f023232923e5c189191e05f417193290f561edc16681e703c60bf412e84f5023a329461f8131031e16661be90f28313323c0be82e326521eb43e780fb03ce07940f18cb7159a05b42a8825d183e2cdc4048abd06fa50020bec0fb03ca078c472835102fa32dc566816b0f961ea40c492510b3250aa566c043008e318c8528c7c8313323c0be869701f62b3459b8188959b323c34b80fb03ce07940f18abd1012062626a84db278105f647280fb1a1605f45668189030a3e940064acd83ce07940f081e903c6097460f87631012151452b8abd159a339c2e4859d01be0f520becc8f11ca1a5c95a8ad1194a079c0f182fd02fa097460f84f509b604743da87a927812b4661f8ad1284e3e94a16c1b324a650ae2cf8c1ea85313ac9fa5427839a04c479a825c9f4b079c0f281e903c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5140fa80dd271a07cc7c08c55061e0c64142423183ea05140f98f8118aa03749c682f902de00648c2416f85f21a5c07d84d509b609742a8835103ea051417182cd1d6204ec2e18f35030a3cfc0b78ddd214a0e7495894408337051406e938d03ea07cc7c082f9283229dca09851b05e60e7412e929519b5037617c81f503e605147c0823128321a5c07d80dd09ea135412e810f054632bc37682f323b20e7c3968cdb03360af633e861a854708c417c81f503e605147c0941918aa0c6c142c2cd046700647e78cbb041d08c617c869701f6037427a84d504ba07d40f981451f023f04511823305de0bdc166828513dd03760fa81f3028a3e0417c869701f60374361823305de0bdc166823104ba135451189b3050b152c387423183ea05140f98f8104663ac416682f305ee0bbc361810f0c0a31548a187d704ce09a409f8d6d050a094c1e5838706be0e741cd8f3f1fae08c2142c1f503e63e040089169049a2b42134c93112861b1c4a54267873e08d62e3875084671b0c08781f503e605147c082f9195e0e6419480e5879a0f1419f8a3481bb07d40f981451f020be47e0941901ba0c6c16680e50dba07d40f98f8118aa514430e4159827e24e2072c14503ea07cc7c080dd059a4f346b68fc105f21a5ca0c810f01ca1b943828159127604fc75840e5821e0be412e8bad12fe05140fa86971f82180c7e1855101ba0bf41a88605000217f439f86db0e5a1c94517862f0cc623644708fbb1f6a28643db884f084211042dc811f088614c206ec1f503e605147c082f9195e0bdc1798fbf01ba097443a8fc314621ca47dd40dd83ea07cc0a28f8105f232bc17986971f82506408786050fae144c0cd823519b6037437386190cfa1d4a06ec14503ea0be40f98f811f82506465782f30c0a043c3eb819b046a336c28985091d620bdc7df82e30dde1b6407281df175a307c26d86a711761ec49a880dd1ad903960a281f505f207cc7c08fc1283232bc1798cdb05463ac430280e51ada04fc491894b124224c41968233072e099a072c14503ea07cc7c082f9195e0bcc66d869701f6315407283d50bd6439211ac1f5028a07cc758838706be0e741cd8f3f046206dc490897912e625bc09f8141054e08d4133d155061108c60fa81451e7e07cc7c082f9195e3ac417980fb1c9608c409f8d6d214a37740d5819912b204444a7423183e607d4491892912620a9c1968233050a2034401419b83ea05140f98f8105f232bc75882f32832181434b8c55049a094c10083cb1ada0e1c1cf835f073a0e6c09f86e71e7e2494494894b1242185415281b7126a24fc14284a50c9620344568678828b0be462a945b028a0af4121819b07960c5c87c8cae833707cc15e823f03363e1c12182311de609246b2945b064628cc7ca850104ce09a44728caf07b24d0c1acc13f127624744968545020624e2134c1f306fe0bd49a18f93027e24ec4a385470a8a250c34d893884cf07cc15e823f03363e1c12182311de628cc7ca8501049235941919343027e24ec29585bd0b8e24f44a5826903e623941bc8f970e2e251a0cdc2bd048608fca2d8c5504ce0f2c0cd934284cf0c5c92b8b22833707cc15e823f048608c477982491aca04fc656945b06461a5c1b18a3304d2239465792b5125a0f641bc837504323cbc48e8947124a24a40cc819b054a099c40588e906b21a6435d87330c2a18dc49f435983e63e4c387869d128509a60f98a331f2a0d8c6688ccd28b60c8c1b9837f06f60bd487c8933128e24947c9870f0432250c49486f3054a0e2c3bc88231016206c134872906b10af6a2d832318aa07cc32b8743057a0f2c1188ef314663e54329821d117e38f414b8f910eaa25dc9a1813f246e252a4bbc0fb03e635941fc90a5139200f245fc653043e32b462a865728b60af41e58a3303e61d0c1188ef30646023445f82f526861c3c8b692cb1aca04fc49188f991f2008449a48bf811a07cc7798c5507961a5c47292b507b23cbc0eb81b7124225dc915894e8ca71d0c0f98f87117e194c10e48bf83e61d0c62a865728b60af41e58a3304623bcc66288be94670c7c96190ce84631a5c1188cf4917f07cc7ca8f971c7a1a5c7c78f8701f6140445f8a119f1226de3178602917f07cc2fe8b5f22c611142a8855f1baa3cbc1ae8051233d194e13e874303e63e4410f82fd063a0c7c7798f950a023e5c2fe874106a622fc60386530ce6186a15ec2bd0439195e18b865716451d0ea2d8c55043a087c8b383a1002a0af41e582f311ca326c10442bd857a186a0a2c2f9028a1d0c11c89b7056e08724fbc25d183e15142e2852a936f1d0c11c87c8936728bc4f386c71465264e4a18913003a265a487c2191f9d226e6bf900320223c1c8078d0f1d791d0e00c8743195e239462a945b07320f2c1ba820e8e873154a2d82f307960c5c87c46f58d2e03ec1b290cf165a0bdc8468b24828b0be4a2d869701f605141b2831f219e0a1c87c46578736086a1b2c711105e152c26a4287863e4fe20a2c2f928b61a5c62a8145063e433c3738b2306e60e7ca2e417188d2195a0a2c2f903e63e34a2d832318aa3e540b882e31f1e05149638287044643e418b83cb06fa0dfc17a93431f261bc44a189b712ce293431b80ff0c1e4454449889a850f07cc9638f8f1f1a516c62a90f9043a0c5c1e5837f05ea) (ReplayFast.packedGroup 6 0xbe41b286b709b61a547618ec526860bdc76082e301661bc488a89fb149a22ec38d8c5e86cb32749a142f9870207d475882f9062e495c16c42f987024d0c7e782f903ea3ac400c820f1d8a08fc75d841f1d864fdc76086f104720d94649838312da3af21c0c41f06ca3b0c17c81f51d624d0c0598c5500124b7c07b934522ce13f475d8fcf041e08e421682d5062e0b5c649838107061aec76086f1145e27ec4b38b3702c22602216c00903ea3ac49a18c5522ce3aec20f8ec301664b7c27e934501e60d942168b091d821bc47628a2f0aba28e43b38c9c885b4d0c17c81f51d62315492b8232883f0be40fa8eb12686315434a831f05b608841cd823286cb0be40fa8eb1268631541b2800922ce0e5e8a8871086cb0d9400c9342870f326c10e436585f207d4758934327ee1c3411f820c85f307d4758934305830c34145c23b043d066e4f789b282df3e343788f94828b4fe411083a70795037662a82d906ee277411040b383ea05140f98f8101660bbc17c80e5195d02ce0fa814505f20b0405984ed1f7d02ce16084db033603740fa814501663ee40f98f8105160b8c1798b2d19b63ac40b78fc10de2445445d87b10216280c09e81f503e63e041428d6d003e008c48982c5132d05be17c83210a3605bc591432387f63eca160c1f5028a08c60f98c9d1f01066e06e81f503e605147c082f90d2e03ec0cd8caf05e6336c13381f5028a07cc7c082f9195e3ac417982e316464e3434b80fb000217f400c823104ba13542a8913109b6139c1609207050a10fc2258d6d1f6a4d44210884b0f590b0662a83d50ada0d82118c1f503e605147c080191d620bdc7df80b307d22cb40fa814501663ee40f98f8105f20a146b6813f128624d437884031f82145c7d9419b828a4e3406e81f501663ee40f98f8105f20ca40cd8eb10462097428b8fb305160bcc66d8285143a35b2118c1f5028a07cc7c082f90462130c64e42a385ee22d2118c1f5028a03740cd8eb1271a02cc0f98f8105f21a5c07d84d527da139c389828b05e60b3466d82f90d2e03ec26a84e703ea05140598fb903e63e0490382851ada04fc4a189351266181c11884b1127d0a2e0fa81f3028a3e0406e82f918aa08cc47242858032092c9db803c83370be434b80fb04cd037617c869701f603740cd831904cd066e17c80fb0d2e0374a2b832d077e0e1c0fa814501663ee40f98f81195e2c8c17b92c5073e0e6c7df826702b63f0c0879413027600448558fc10582146428a86f1139629442dd8741033602340e588110515066e0fa8e4b0126027c4898a1f095e2c2c029849281bb0be40a2869701ba21ec9c640dd877607d40f981451f020be407d839706462c8c1af8eb101ba0a8c6b690a5002237740cd828486470e5c1dd81f5028a02cc7dc81f31f020be434b80fb07320c6c16f8fc106ca0bdc7588fbf01ba0a8c3788d6d214a250c0088ddd229a066e0cd81ab06450e5e17c832d03ea07cc0a28f810d2e03ec1cb839906360b7c16082f71f7d0e5e17c832d077607d40a280fb16460d7c75880dd054635b48528ddd0356066c4a7432d8d2e03ec1ce9406864707d40a280b31f7207cc7c082f901f63154088811312b2258418d8acd105e3f047df86f112cd0a8e1df83bb03ea05140598fb903e63e0417c869701f6392c151832306be0b7c17082f707420c6c1d18fbf1f820d9416086f11396024c04f89131616287a191c1f5028a377472582f91e7e443c0d58ca8854705140fa8e4b03e63e0406e8d6d00220be407d8c550546309c0068f3f221e014c0db8fb506460c6c56682c11f7d0c8e0db81f503e605147c082f90bfa32bc4bc82f7022a3efc7e1897f0582157c28b91631f650b060fa814501663ee417c869701f63f041b289a685470be4613814503ea392c17c8f3f221e31d206ec3bf028a02cc00d813f04be248c06e88f8850b0eec0a282f903ea37740cd942d1239066e0a282f90d2e07d40cb81991e7e0d7c02a940881bb07d40a280b31f72006c0f98f8105f203ec0cd91c30d6203720cdc88501bb24fc3058934816b1ea49a840b383ea07cc0a28f8105f21a5c07d80b305be0bbc06e80b50336094c01d8267a8ae055a118c14505f21a5c07d8c5503ea097426a859312963f0c35b8719128d066e0fa814503e63e0417c80b31d6203749c68d6d027e1a5c07d82df05de054c0cd8fb3016a003417082fd05c600042fe893507d2481c26d843f26a21eac3d687b71096047c27a83ef085a107c7da419b828a07d40f981839f0231541fd83f9223a12ac90340b583ea07cc05a40dd828a07d40f98f81003203740fa81f3028a3e0417c869701f602cc16f82ef05e60b8418c8cdb049a0c8417b820b05820b0c0c191430c31060e26a813500724ac206ec1f503e605147c082f90d2e03ec05982df05de0bcc170831919b6093475882e318aa00040da813104ba13542a884db01ba0034105818304da3cfc6ee90c30332434a06ec1f503e6051405ac0191f0102ce0fa81f3028a3e0417c80dd271a066c11882670a2a0a1465782ef05e60a8c1ce8cdb049a00640fa81f3028a3e0417c80fb001a082c61580b3016a0b0c33789c51f790a8e0fa814503e63e0417c8285195e0bbc118819b05ee450c15182530c390a8e0fa814503e63e0417c8285195e0bbc06e938d0462142c07d93ee850b)) (q (ReplayFast.packedGroup 6 0x7cc11b81731de602cc01a8f9309be12f41018089236a359443087a926a20b8c1e283bd0d2a332c1b082da811307cc11b81731de602cc01a8f9309be080c2fe80dd05c60bec1b9837d06f60be427a84bd10c21ea444093511aca49c47c691151f2a1a54170800b001203dc79790c31baa022421f845121f63e2217cc0dd05c607cc11b81731de602cc01a8f9309be080c17c8f950d2a1ba437786a707f622ec7c3886922f10be606e82e30ca607cc11b81731de602cc01a8f9309be080c27e84bd1276218409f88811aca44549388f8c81bb194c0f9823702e63bcc10180dd08860be2329c173046e080c0a987d70bf249c487e83fb289d110e1018c5501ee0b649fc835f07950be60f98f97016600d47c984df096e3cbc926855d10ca1f3c2168ba7256e0be206ec1f3046e05cc77980b3006a3e4c26f8203096e037400480f71e5e3e5c926855d10ca1f3c216857b22622e9c86a81ad05f110b601a800113d224f44ec811101fa05b206ec3c7016600d40f982371f26137c10184b705b203741ae8f9705f23cbc5d3855d12ca24f407e89d882e708dc10180b318aa07cc00080f3085a04cc09b81b509ea05cc22182d906a23e5c0a2911b06ba3cba221c0b3006a07cc7c984df09ea12f4430888105c61aa42218f968b271514247c59b09e505ce8b981f3046e46847c683c5077a02cc01a8f9309be080c079842d026e13d425e8861110204cc53b93eb05b23e541a6836116521bc488a8173247609a2216c42d06964faa216c13d01e602cc01a81f3046e3e4c26f820318aa17f421682d927f20d447cb822107360f2c1ae8f2f0aba440c221c7291f1d10b607980b3006a07cc7c984df05c60bec08583730f621ea417088bb10c23e5c34a86a90d4e12f425f871b1f2a1b244f14387a6da1b9a17cc0351272275407e895c846f327410182c1046e152c5068712846f136c101823705f215142a68c6d07f643f45c1835901660e1c0cd83ab083e3c2c77f842d1e09107e05984fd27f50e1e0598f0d1fca3614804840321b50be611b82f9077602cc25b84f30b36510a17cc2f90b36481a17cc0b3096e3f3c11e8019041e080c27985450a9a481c1fd8b2f21fa0be41acc0f3026d0be610182f926da066a17cc03501663c347f28d8509f60d6211bc035016612dc00c820318aa08dc9de8fcf0466123c10782d905b608fc11c823d01e6476434a889b240a0be427985df0a8a1d440cd8f0d1b0a110c1ac42f9816612dc2ee85e70bd2166c2938751289a066c80d8def203e1ca448b42378032080c62a82f3079608e410580710435080e05982fd063a0c7c1c38f0d046e080c7858f05083e13d427c83fb1dfd08de11b82f9062e0c3462a8592870f08dc17c8317061a31541c385938d220bdc35d848f80323f3c107823917b5110e22180b2870f0c7c0598387088713d427e84fb07f63f921c3c387046e0bf40598443097a218c3db811f027a2e0a221d27d046d0e1e1018237063e0bf401a80b3070e360c09f811f0f6e218c93e84bc870f00d405984df097a218c3db811f027e361420f8d7c840708dc17c823f0c32080c7e7423785f20c7c18e82fd006a02cc0f98f951de613f41c38f8d046e3e4c26f84bd10c61edc08f813f1aca092430e423783e60e1c7c6831f1f2a02cc18e8ef309fa0be418b830d18aa1a6411b8863097a136c45a82f50796090c30e4441827e24ea11bc1f3070e3e3418f8f9501660c7477984fd05fa00d425b81f50f6e22f408f86d10282150c09f86fd1aca23449e88249100e14a411b8990870f07cc17e831f1f2a02cc18e8ef309fa107c7c982f9061a00d41c380070012110426d88b505c60b340098d6502a604fc499811f0f6a1edc3d48863020a13040cb81650aa2064c7974441806a02cc0f984bd10c61edc08f813f0026359220fc0350166137c473438787d207cc01a831d1de60c7c7ca80b309fa0bf426d84bd10c61edc08f813f1aca04f409081b5117a1a4417c8317061a315401d83e7006e090410c84b307964a8c17a86bb256a0de4797941f1f2e06dc00583531c7a3e4424780c087030fec1fc83658b8a149a17cc31f063a0bf401a80b303e61bbc17c8f951de613f436888c50f7a21a408f84bd027e136c8c18d6485f30c7c18b830d18aa0be434882f706ca08fc11c87110796152c35f837907063d1ca0f436598aa0c5c17c82f7277a1a4493f9417070e081217cc31f061a45443874203862e0c3462a82f3040500d60598c5503ea4d0c75882f905de0bdc179836507020c5c18e831f11c60f2c74c85f91d8608e427e8035132227fc49d80231a890e061c081f51d62107c34a836526860be417b844122a24b12220c23f04364d9c1cd82e0883f0d949a182f905ee0bbc0fa8eb1141a1c321b2c1f51d620d9492b82f906ca0b341c0d34303ea3ac462a82f905e60bbca2e4365a6860be417982ef03ea3ac462a83811d76107ca2e8c5526860be4177836507023aec20f82e103ea3ac4179814504424d1496f82f707520a4c9b28e1b1fae3b0a216c4f925a5107e9a182f905ee3b0417982ef03ea3ac40598c55062e0c7418f83cb1d323b0c11c84fd0de228bc404821d006a0aec4c98d4487030d949a182f905e60bbc0fa8eb118aa08fc30c936705c20c5c101d3f30796080c8e2436583ea3ac49a18c5500320d948b38eba86cb) (q (ReplayFast.packedGroup 6 0x336401a8fbb04620b8c16691bb021a1aa44fa940f06e2164445c423183ea07cc0448f810bfa083c4eb82630d3a19120c1c43f03ea07cc0448f810bfa0bdc35d820f0e4e098c3228fba82e707d40f980891f0200640a28001016612dc62a817322a20d6456683fb07f203cc1b2417382b2136c0fa81f301123e0400c81451f8200040598c550bfa060c17b8acd0d76083c079872704c64e3427e9207097a10fc4328cab1f75056604481f5046105160a2808900020c849c6831b03ea07cc7c080350166315400c8fcf041e08cc15f826d224e336c6ee920501ee0e0c79f819912aa25a40ac8fb309f6258436e89670d761a747df415983ea02240a2800106420c6c62a81f31f0208cc89380f71e7e02cc2fe860316e2481c1fc84271f690516044800106424e3418d82fd03ea07cc7c0803501660b8c17b82f3059e0b347df8cdb09be05647d981731ada054c0a29351027e1eac3d489330f6e218408c84bf036a15440b48f3f031e0654028859882e707d40f980891f02006400083fb0496202401d4159816600d404481f503e63e0417b8fbf09be0b8c9c6931310c21ea464e935123b20a146b6414581124e3401a81f51ada054c0ac400183ea022401a80b3028a1bbc1458fb300023efc26f82f905c609a445d87b110d2042c25e9313027a13d40b942f9828a07d40f980891f020be421644418d2a0b72216c4410d2a10b2220c0b3006a02240fa80011f7e137c1458fb3028a3f04387914309f2152c513442d800202240fa828b1f6607cc7c080b3096e0b742be80f7271a3cfc27d8fc302de32742ae8ba71459000604481f505163ecc0a281f31f0202cc62a80010d220bdc58482dd0afa0d44005800901ee4e3493f820f1e7e13ec1a68cbb073a0e6c7e1855d223643ac0db84590182392a145c1f503e602247c0927d0515107e15f825e85170a2c1fd435983ea07cc0448f81016612dc8a88c9d091e481a145c1450dde07d40f980891f0202cc27a84bd10ca21843e7888104d20a2c348869522860be61a68fce851705140fa81f301123e0405984b705ba15f407b938d0bf23cfc0b78c9d1f8613c42ae93cb085909a60fa81f301123e0417182f70d4e3efa0a2c269028a1a540b786e884d3051434a81f503e602247c082f705ba03dc58486bb06f2080e373819b873e0d820c0c691238d05de3a08650828b07d40f980891f0200d400c8145077a0f141778fcf049e0d2c6b68177027e06049c64177811207d47e081f31f0205141778fcf069609447dc8177077a08d4134418181e604cc16c800d03020d820bbc0890166080c0fa81f301123e0400c8035145e275c49d86f1020203f47df8a2712c22c24278817724a105160fa81f301123e047e080350166051417182f705e63efc26f828b1f664aec43087a91102042c88a813d1f7205bc30b861d03360b1c1298cdb1ada0eac9a8813927190a2e04481f503e63e040a282f703070fec0b7c1f503e602247c080b3096e32742c99206828b05140fa81f30112060a0a2c1f503e602247c08fc1016612dc62a8fb3048e05bc0a24247816613e40fa81f301123e0400c820f096e1a447df8c9d240e166c3b084f30a8a32320b7c57d05b608cc9e6938d0a520e740a9841e828b02240fa8fc1006a02cc7dc81451f7e137c3788a2902de0b8c88a88bb0f6221a408584bd027a13d4101c4fd02e70d649c6416f93da07d40f980891f0231542be82db04664e348ec839d073e26144a1414583ea07cc0448f8100320bdc93f86bb041e0afc12f876121c9022662a820301121a440a2828b05ee2c2410f82dd0012514c1074145840605140b7810f043e05cc11bc34b0fad05ce1018145016612dc0b7810f046e08841fc82470b8a087c9fc8089006a31540f981731f2a149c2a2854704d204fc6b29271048a3e3460a89eb05f23e4414a83cb0cd60bd41bc86c085f307cc33a8f8e82e7080c0a2823704420fe412380890d2205cc37342478752199c9bc4173828a08dc1fc85c50406087c9fc80890e061bfc1308247001200dc2578172848f315404486912842180a11bc16f021e05140448691040602cc25b8529046e171c37385f903e605bc0878145016612dc29480890d22080c11b85c70dce1bfc7c686ef18aa3e1c30185fd048e3594009821f24960fa41f3822301ee136c21f8f2f22f243ec4318f891f1e220c317860f0cea3e42123ca1d006908de0b7810f028a02cc25b85290a4a17bc0b9c14518aa022434890b90c060024a10416f81121a440f98ef319ea0bc417a92db040631549fc8221288e0f2a0a2c0890d22080c62a81f302de3bcc67a8be905ea0bc40a2416f83e605bc1fd8f8682df043c0448691006a02cc0f984fb02de0bc40b98d65027e24ec2fc815509de1af20b9c203236a05be05984fb021e02240b7801302e624ec0ab84ef07d105ce0b780130406279c08780890d2200d4088897f02e603dc11b82db13ae0e7407e940b285e258211bc0890406315417a814482e7080c0448691016607cc00682e1175a0e740c08a2d27323cbc2ad8f8882df043c01a81f31aca054c22040dd8a9a0552044c0dd011207cc11b81731de63e4c1018035236a087c6b2834d048e0d2c09f894321fa05ba06ec08903e608dc0b98ef31f26080c01a91b51aca04fc06e8f95043e0d34123834b12861bc47c640dd89ea) (ReplayFast.packedGroup 6 0x9a24fdc9ed13de01844fac06514b527be0f881ed03de27b455f806314ad27ae27d823093bb27ac4ee49ed83da07bc56381f103de2b8402f8a6293d707c40f581ed13d62c1402f8a8893d707c40f581ed00ca018c53647738ab21dca499c361126527a602b922693cf015c0f881eb0171278e27e894e93bb07c40f581ed169e2bfc0308a8493b307c40f68ab11776017c59949d783da07bc55f806115c127560db92b306b1272e6328c7f213a33ea499c0cb0bca07ac0f685ed0aee15cc07b8932938b18b467f48dd88b223724d9c4fb129d261607c8984934f1fdc17c406980d21e5c1ac498583d607b44c2499183d607b44c8499781f215c4139499383e207b40f78a5f01fe29ca4c8c055031526162b8805903192606044912492ff0004653497981ee452a467c0450c4e233a4bbc4fb25f525ce85f924092d3010c05949658f120d9249cc0470aba253a474c04716b50f5e11281fc821b0f6c4b4821281cb18ac61b400191d23394072810d009e17dc2f280010be607ac07984f703de04d427a803f12720f5c66f870d18fd24e665c893919d503960728c649273156c4a740e5968224e48b28b411272001c072427383d607b4139493983d607bc47480f302660bf402d926512ca0f3c1e483d30782339466d8c51199e0f74112893892df32f464a819918d1259647480890032083c0798001019607ac0f7925e928f2df4546801f15b123a6086800101960f041e4805906c1043600080cb07820f240f581ed01e606341b0400183e207ac1e983c1168223a40868c7f12ca03cc4b7894711d20f5c34b857107820f241b082e105fa337c20d800107b607c40f581ef016624c411887ff2112085404f809718a2008c52c400192de259447483d701e61a5c2b883c107920d8417082fd19be03940078c6507b607c40f78c21000125be5a08cd6928f07ac07981ef128d25b63d4836492d302cc3ff496583de07ac079894712c9259e4a78c8492cb33ac20d89618aa2253e1ef894e927f29fc54f8065156523860f881eb03da2384555893f171a017c58d493f8126025c5b448e981e607ac0f788e9115204d427a893e92bb4334168493f883615444a78cea91d333941eb808901e62d0420d855103d617dc1e983c103de337c474913b053231fc4ae8947127d25760f881ed087e23840438c6491d30f041e783c916820f4c66d83d719be03cc0f581ef026a04cc27a84c305fa250c474495981664c22474c1f103d602e447480ba92ab4264123494f926a13024a5d0d10f9e0d62086c057021a02ea338c2990ce124c61ed8930928f13d409a4943800e0fa249fc463115642c420e493d87c2135a052c0a52216084a49dc225185124e690d842c926b0014435493380b2062a498c00525212496492801903d607b446880f7031a17dc04481f1252e4a641f34773800a1dca496c6e70cb2185a494c51707f524962f685f7011207c40f6800711a2449487a41f3888a07ca470c1f103d62384492892900ca2a1404f8a90925307c40f581ed14e2027c536492583d607b4031809500c22bfa470c92300c22382491c1f103da2a740328a7c91f317940f581ed0bda23442b980f704e701540c6408987920f4c044827307920f4c07d8277002a23e400648dd91ba108a490cc59027e325a45cc5010461022645c808904ed2476618891791860b42456c9171a2222b468c491788c611a468f4913822608c247cc5e5079217b41e9827728920222474c27d1811239e011802114b923860f581ed163a024c58348dd90960d62468c5e5079217b41e088d091b307c40f5848d017523461b08579019522fe1b080ca917317942f68572915b11842328c8291530f7c1ee8d1a84e70f241e98272913702cc3fa4001800233b2447c001111d2256000942487e300041f8488d800230ea445c001242d1056000841490f700045f2487580024ce2419c00126a520be0008bb0903700049bb481180024c1a406c0012695201e00092929007000485444178002105a3bbc00125491dd600090a68ee30004917476f80024c023b5c001213d1da600093da8eab000496c474380023012399c001182d1c960008a86837700040dd44138002104a388c0010eed1c360008b6a8e07000485b46f3800232ca36dc00124f51b060008b7e8d7b00045b346a18002306234ec00110651a6e0008b008caf00045ba4653800222a2322c00116e517fe00087708bfb00048fc459380022372221c00121ad10b6000876a86cb00043b4435980021dba191c00121c50be6000889485a3000486042cf8002222a145c001212909a600085fe848f0004446400580020012118c001179907d60008c4883e7000485e418380021a820b9c46907e905be000933e82b3000465a4145a1fe4af2086c0b9090e0a6a072c1f103de00da044c0cb0be617940f583c90bee0f0404440b380021dd2044c36101ee13da01ac5e503e207ac2fb80b901760a5c248400183ea07cc0448f81000200d417780e4806b00d400082d103ea07cc0448f810d2a3f0434880b3096e3274903816f0b3613cc8a88247064500d600082fd03ea07cc0448f81016605147e0801902b2136c0b98fb309f212f4877886310ca426445e888907e61b44369853f093a1bbc2db9207087e166c0c1816f011207d47df873f016612f443088810f522194444800119aa)))) (q (q (ReplayFast.packedGroup 6 0x5e2199c7df17ee0d9c0a7833317251f1629785df03ce2ea45cf8bb517920ccc3af8179029e05740b087c517ee2d343c08b6503ba2f0404680af15421f1e15a80d289ff14bc0f3875d067624840a787c70f86234c41585a9176a2f24303889109fe1df2490c75d0dde13d429785df0bde006c3ab805b1132225c2da85b116a624945e080af01d91d5e0f3801b01de248449189250b0e16a449f875d1052441c3ab80fd172a007c54947578eae043c08981a102ba076c5a6493f9772007c5524925976a007c550492392462edc2548a989247007c2528aa292432ecc00f8a9e92270d1c0a948f983322752479c135027602262a6808891c3073409a4189a6a204fc0c448dda826146c0e9818504b923662e185c904b923468448c2f024109163148be6837b19d40de82468483090412281ea915b1714454c3e70956174a3b3c4d525a21362138c3e708a609c2371c5590d7917de62d9359233517ce10990e707e900060008acc8bdb00049af45e580024b922e9c00121711386000944a899b00049f9441d8002284a20dc001179d104e00093e88467000411943d580024f921e9c00127790f3e0009166879700049a743c980024a8a136c00104d90f060008b6e872b0004925436f800244721a0c001197501c6000807084e300042e941f18002451a0f7c001099907b600083d483d700041e541e180920012092d271212e0494a2a41d3864250120e0c057072906fe03d92a6828b01540e991f48197156c2ff40c9826a02261a0815a806b18ac35e4001828a07b40f883cf028a00d42f680010bee016422b4065a64e426a01ac001006a019420983db000a214421f841b0aa228746724035828a2614675806512fe13ec01a4065828a07ac0f680cb0aa2286201ac41312c2106a000c03518fe31940f78035028a00042f985e507920f4c0328985083a14942a88089240e09c2044c0cb082625fc4ee8767012a244c454406592fe00042f985e503e207840f685f707a60f04044849313ba138447081c1037e22b404a82990c8e234408887670a561b0c0328a9b14de2a5424d858f0dba1b8c55280c90eba150c5f1874880cb1b0c3b389dd12fe234408881f103c207b40328a7b155a0dbc10c86dd0dc62a3c55a8ab7066e0ab43ae911e80cb07c40f68065063e29d23b3c97f13ba234408981f103da24fa0f7cc6503de07c49ec8c5107da032c2a8841d01121d9c4bf80c511a204fc64848d183e207bc4f689f513dd1d9e01a8c7e883b051402c841a806b051402a81eb03da286420e855103e207ac3b38459017e09f4632808903e207bc4ee89fb12fe032c1ed841301661ffc0a2805507da00d4088908919ad1d9e04481f103de31944ee876713f522a64f6806313ad1d9e065897f0826244a270c1ed13b2248c0318061162110764bf814500aa106c2a880cb24ea11644cb841d09f633aa20ec0cb082608c220dc14503d607b450c4413883605140f581ed007e28621e7c785002e2602065c0cb2382337a065ccdf019607b40f88785165649e44a78a23028909ce4b280248197032c66f8ce524d60f7400288511a1a18b466184228197051406580f912fe07c40f581ef00aa09cc20d83cf19be4f6446c8921017634ac1ee88dc879f337c06583fb028a015407c827313222364396808d0002145c3b3808924c242d41e7841318c90f3e64e84b7028a05741e781f103d607b41e481ef14ce29ac5308a5914ae162c29c81031326498c17d87e30d3221b42704413828a05740f581e103de104c0ce805f15a62b9c5718adf0eb216ec9318539094e2dda209c5f70bda115c4f740cb91f2104c2f280cb0bda15cc4a8841d24d6259a20ec1f103de29a40f58ad727b21b0c4bf85e5079e17dc1e981c1037e02540498af115d6125457786470cc2199c57b8afb221223cc457852d119a18143038adb15f2098436b8924882717940f781f1000217cc065852527b225fc49083f90bca17cc2f68573028a03dc2fb81eb09ee49944548359109607b40c6800708b2107421183e926fe136c20940cb8bca17b42b981ef15e625fc0f58b6d02222fcc0f68b3903e22ae406581450be617942fb88d092a3032c0a2897f000217cc2f281f103d607b42fb81ef0a4e2ae45798b6d167204445f988d185aa0b3427b8beb011203f45e2805f18b905160a288d092972b2c5904145828a341c4a88cdf12fe32e40f681f10f0a0f241e083db0a02272c0598361019615444f38d0d0bda0f2439e80b3129627fc64f494b8bca0f040a287510be600044a8852b03da06644a58b3d0e322cea4f3cc7713fe31c24e5c1ed03e249b24b7c00707cd258e009918692a325442f280010be60514911495187920f048ae836111a2032c21783f892674cac9a648bf88c208c20a2c3c907820514499429b92aa4b820a2c3c9078222fc07d869507920f040a2831f2591051651483c10bca17b42bc8a2703da07c43c283c907a60d8414d8b2305fa335c4a8814512de279c4e5414580020f040a28517085e0fda4a8c97f03d607b40f78a2d07b6247c4a8811312c6145c62b813f192928b61e083c906c22394171841b06461ebc6288c91212625fa514c1f103de4f624e5c3db139524f6004893c924b180c3178924944f18bc87f4a23930a33aa50fd1c102352876210862d1a19286607b818c9407188c13449ff8c4a) (ReplayFast.packedGroup 6 0x177c2d3838306f20dfc5c983c50a7214fc2998b9b17462e742fc85bd0b8e1b0c5cf8ba50e3a1d12158c363078e1f7c17581a3054e016c04680ea822715fc0f2811281a70dfc1c1837917260e14587857f172a07941e28363094e1cbc1588add0a82034c5a581138b86173c2e685c9173e2e945cc8b9d0e3a1d641c7835b16c9034e2ef85a70bba0e340698095173207c42e28ba5173a1d640898c3c81a707243f391810f021e4c1db80d285630e141c1837f161e0de45c98b95078a1cbc25385a703ca0f1c3f58b4b01261fa43f381c70f022e8c25480d317420ac495f8b788fd7177c2d385c30b9e17240938b9f174a2e745c8871d0eb20e3c2998be313b91fa625385df0b4e17740f2809501262e648c081f10b8a2e945ce87590a661e4a397c5df0baf006c00f815b15b90d6e40f835a83bb05740ee457f82c205945a585c3173d0a9e1c681c8838f0e0c1bf8b9506c605341c1837906fe2e4c1c28b0f02c21f8c88381a300b60bac06382a717321d740f283c70a7e176c25384a3094a2a4c5cb8ba101d61684343848708ad05361c1837f018e0a9c5cc837917260e341c28b0f02c20f1c2bf85d70b16163c2c38b9b172e2e7c2df8425082607b45ce854d15ba2e54089833b038e1f943e1814d0036007c54980ef00ee01cc00684cb0ae5031e1c1837906fe2e4c1c68385161e05841dd85e1018e163c5cb84b3096212ac5ca8a9317422e64303809503921f9c45785658a5a191c32481418ea62e92063c49907060de41bf8385161e1d740f28727018e46044e440c789321d740f280c7220e20b441440c797260e340b081c9038e126428284db0eba26841b181a30342010404980b315ba22ec1aa854302821f1c06388d3152612d45d08b950c0e1aa437e4505972605843ae81e506c62e6c29d88290bb6441c17581a1012627ea153c38306f20dfc5c9838d070a2c3c0b0875d03ca14145ce87e9054e1f5488388eb230221dc0e48565173614ec39788288acb0e0c1bc837f17260e341c28b0f02c2104c2708b9f0b8e2e9438e874708ca15923f4c37f070614145ce8385161e162c514854517350a9e1bf83830a0a2e741bc8b93071a0e1458781610eba07941e2836303421fa45cd89fb0a761f5c049810f054e1fac54947e986fe0e0c2828b9d06f22e4c1c68385161e05843ae83c5082613845cf85c7174a1fa42a18add0fae043c50e47e987060de41bf8b930e3a0e341c28b0f02c20d8c1e387e914461d1a282c38306f20dfc5c9838d070a2c3c0b0875d03ca0f141e38a1305d614145b28b948a0b0f1c1e2837f07060e145878379172605841c68a130fca21cc29a83bb0b162e6c51485df0a9a2b745ca811307de141436186c50ea22e92514c38306fe0e145878587173e15fc51481ec942714d43ae81e50392071c0468095021e044c5498add01da00cc00d8b79172a183424e83ef0812210443e858b23b22e6a3f4c1e511de23d488387e90f06068c0e484a100b602345094a2987060de41bf8b93071a0e1458781610b7a17045ce8ba50d8a28a43a488f50fd2071c087811702262e448c58adc94530e0c1bf83c71447191c3248687174128760e391810eba079439789c98f2620b629f8b948e5f12745ca45f98d661c3a0eec16102ca2d2c5cf85c303b90a9e1b187e3220e068c02d82eb23020e0c1bf810309b627ec1e283c7054e1f2c0ad42a78bde153c2a480ef17462e545ce80330eba2de45b283391732208c4e482a71715024e5c9838d02c2078c1e28363078e071c0e4810f011a055c0a985f90fae17bc2978ba3173a2e543ae81171722024c549803301d62de402d83390c1a068c3ec836d0fbe1dfc1dc8b650df60a9c5cc86c30d8a2e2c8458ba481271d740468b93071a05840f183630126129c5c58829220e068c063882d06721cbc5bc4a19894620a488381a300b60184509c0eb152527ee4fd8add01fe2e6a4fdc10301fa2b8a4fad1ed06511fae0f184a1012a16e43f549ef873a077a4f6c5cf03b5061e0c3921493cf43b412c41bf896606fa1a7c54f069e1c3a4eec6cb0e8911c62d884708f8f079c2a187828db30fbc08a8504846b1b6411a44a989521f1a4eccf871fbe09946f049d79fba3f7c33a8fe093ab12ac894414d822605324e5c6930a2613624cbc2831cbd264e348900e93230dcc1cd81ea930b0c744c0c691072a180a4bfd1bf0681259e2ac85fe92cb18ac13284450cea4aa22f6c019043a087c7e7820b074217b24b0c4e703d925462289206927f0f6c4aa91ce924b0c1c280811e924712bca26492180864c7244bd23305a11f16234828301491d5e25983e685671d7c159882289ff13ec78644b988f207b224dc3dd0e210cce1998f2e876b191c3a343339ba209947a8432f8b56126ca1d417981da05e405780b1169105e65a880ad171d014629785df0bde079c27a805101fa03fc5cf8b9317362e545d085a902ca152c3af85db10562e8c3ef8bf70efe20fc19d86070346224402d8757029a140420440518a5e17bc27f8179003601445e489250ebe03b4077805b113216d42d88b53015e2f02028c01b0a5e17bc0f385a900a2225c2ed805b0fbe03bc1b3832f152d014600d85ef0ebe2eac5e88bb702ca152c011801f17862dec5518c8b097251340288c9901f2064a0bcc52f03ce1f142d483330bb61d7c1da8bab02ca)) (q (ReplayFast.packedGroup 6 0x162c5cd85d1029a2d2c2e183c9228101461c2838306fe2c3c1bc8b93078a0d8c1dd8b9501a6063c0668ba100a205045d2814903da167439a85970ea61c4c5cf86471746181c0bc8113173105261c1837f02822e9406983bb0bce05243a887010e6d05261c1837f0a5e05045d28b95019a2e8425280d3031e0e1458781e507762e8c30381490f06234c45987530ea2191c361867907661bea0a4c38306fe03345d08141174a034c1bc83bb02922e743a887630dbe0b6a0a4c38306fe2e545d18607070a2c3c0f28363077616c42da8b9916962ca43a986630cce2e2c155913d17221b84301414187060dfc0668ba101a62e540dc81ed0282152c5d1860702f5050606981b903da0e0c1bf8b95019a2e84252818f070a2c3c1bc8b9306c60f1c1dd81411746181c0a741418a5e07942a3854f173a2b744fd85b31056176c44c87c30fbe016c0d0815d02c22d2c0ed810f0292006c00f80ef15250146028838306fe034c0a08ba3034a2e940dc81f103d906e6069818f07060dfc5ca8385161e0de45c98363078e16842ce8597172e2e6c5cf8539054d0506028860507060dfc06983bb0282053e1c1837f172a14fc069818f070a2c3c1bc8b9306c60f1c0a781ed0b42165c5cb82a7173d053e1c1837f02f62e6c1bc8b93071e2e5429f80cd17421294069818f070a2c3c0f28363078e0eec2f381c7173a152456e89fb029e16dc2dd8b9916960cbc5c886c703721cac15a82ab11962a4c5c59107016207740d0414f86760794415835511321f0c15a805b029e2a4c00d80ee838f16cc362878311a6071a0bdc38306fe2e540668ba1094a034c2ce84e103da2e742a685b30d8a14c456e405181a60334158835b0c0a0e0c1bf8b9f00a205e6323838306fe2e540668ba1094a034c0c78385161e0de45c983c506c60f1c0f685a10b3a2e5c5cd8539054e2e943338b8b10e222cc1b6882106ce102c4fd801b02b501461c1837906fe0e141ad84590c8e181406680d3031e0d8c1e383bb066e01442a7861680a32e6c2978b93161e2e7c0b28b95174212940f28add13f601441b38b9d0fb6441c2a388af10522e8c29688710b5e05ec549801b02f10cde1c1837f172a03345d084a501a60e14587837906c60f1c1dd84e1066d0d6e323860507060dfc5ca80cd17421294069818f070a2c3c1bc8b9306c60f1c1dd8b9905622e7c089859d09c207b419bcb9d0a9a014456e42b18b2e07b42cb861703e31c2439b4113973614e425281e502ca16ac3c185db11661f7c466852d06ce068c5bc8a9313f6016c019944c819b034c0c7838306fe2e541c28b0f03ca0de45c983c5078e0eec0668ba30a7e044c5d281a50c8e196432f865d17162e6424e81f10d1618141588b9d066e2e7c2d585050bb62d2c3ef836713f60d3e09487d6866f165c3a882ed0e6d0ac624e83ef0b6220ac3c9883f10b21024238801b011a025c1a741f187060dfc5ca8113174a034c0d2865d1732127432c80cd174614fc0c78385161e07941dd859d09c207b45ce854d15ba16c441587510c0621cc36186e10db22e420d2c3bb0ea5044e1c1837f019a2e8c069837917260f1c1c781f103da1a2c34386050c8e044c270854d173a2b742d986c5221245643954113878e0e0c1bf82b1172e1a1c323868b0c0a034c0f881ed02260de45c9838f172a03345d1853f034a2e742d986c5221223c43bf81c78dee1a6439b41a587060dfc5cd837917260e3c1c28b0f06c6152456e89fb034a1b1c5c88337169605842dd81c702f6072400d801f011a0d3e4428a92866f04c419788e5281906961c7872b1192232c47591070e920d9c0d28b99173e016c4ea42b181a60e0c1bf843f056216cc19b432f99ce2cdc057815d1526007c0bd42b187060dfc5ca84a301a607c40f6837917260e3c0668ba30a7e063c1c28b0f03ca0d8c2ed87930fbe23ac1a7864722121b143638b9d172213842a4850513f62d2c0d0815d166d0a9e25181e502ca1c7419785ad14322e642ed808d0fbe0bac15381a3169601840578a9283e30e0c1bc837f17260e3c5ca80cd174614fc069818f070a2c3c0f283c70b42165c5cb8687173e128c323871d0b5a44ca089c38306fe2e540668ba30a7e034c1c28b0f03ca0de45c986c3022607b42d0859d0b2e07c2089c73f019a034c1bf811305624da434684e10dc90d3e1e38686866f2e7427083e28563179c39b4113878e1a2a066c3c70d160f1c069818f07060dfc5ca861516f2044c5d282b10c061a1c323865b17320cdc06687350e1207b219bc5b707060de41bf8b93071e034c1c28b0f0d861c1437f874903da450447785a1173e21e45cb81650e3a50ca158c38306fe034c0898ba50c2a2de40c78b95070a2c3c0f2837917261aac06686c30e0a1b5c0f68b9d0b4216742cb853303e32e5c5cd8b9f09461e92066c38306f20dfc5c9838f070a2c3c1e283630e1e0d3c297854b15ba27ec5cd8023066e033429e8a9300b6460c358418f86fe0e0c3af87590eba2e845d28ba302270eec3a987510cb2155a069c37f07060de45c98385161e15fc2ef85a70bba2e540f28363078e034c549811316960e3415888f706b6063c2ed849d094a2e645d081f10b7e2e945cf86870e3a0ed20c7c37f07060de45c98385161e15fc2ef85dd172a1d645d281f10b82171c5cc818f173a0fbc1fb8cbe86b7) (q (ReplayFast.packedGroup 6 0x16e40e5417b8bde151c1fd849682f30eec1e3829e82cb064415b83bb053d058615d80ea829f0fe41fd8c350b8a11cc1e481ed089e0f8a0a6c5bf0929052634791a6828f13a460f41278096010c6f1411380960f7495040cf886e001c1f540cd8c2e186c1a680c7a2860fea000c001030102b61a681ea81270b24a1b4087866a1bf2028c38306fe0e141e28b0f03ca014424c85ef010e2e6c2c580c701262a4c25a84af17422e545cc875f015a27ec0ab815b019e006c019887d16f22104305840a815b0e0c1bf805101262a4c0438b9b096a2e843af836306f22e4c1c28b0f018e162c2f084990bd2079405685db10561f7c43781a106ce138c0ae8b9f096e15da056c38306fe01440498a93095e2e645ca84b517420e1458780871736162c2f0849903ca0de45c98363077616dc2d885b9174a2e745a582350ec61d4c3a88ba31722191c36183310c0e0e24448910511960aac8838b8b034202b40ee409386fe0e0c5ca83bb06c60f141c2837f07060de45c98051010e024c0668b0f018e2e6c2c58499024e07740d087d90fb61dfc4378855028e2e840a48b990956044c5cb80610892138c22386330aaa012435e414980a217841bf8383077616dc2d885b9174a2e745a5823519ce1d445d18b910d860cc4448414786c60e141c1837f161e021c5cd858b06f2014404983bb1726049c0ee81a10fb221bc1e280cd018e12b45cc85ab173e139434c9140824f0eec1b183c5070a0dfc1c18379172601440438093019a17542f084990bd22c3c0f2808d02262e642db85b10b562e945ce8b9f046a1d8c3a98ba31722191c1988389024e2e84258865f172e27a45c580610af20aa40ae819e824f0ad43039104822712ac2568b97174201845de87e081ab0fbc23640cd961e031c5cd858b0bde03340ad8add01aa312c00f8b9481ab17bc24c81e50bb61f7c0d081dd172a02342eb920e819b2c3c5cd858b0932079400d80cd17421d7c43e85db0f021f7c25481130341024e1e28b0f0bde27ec0ad809317420336258929c812727ec1e285ef02b6006c0ab83bb06c62e4c0638b9b0b1612640f2875f019a01845cb84ab172a2e64067879310fa46044208093169604a45ce83ef080d033e2d885b9173a04a45a540cd856a1d7c5cd858b0bc212642f481e5019e03542ed87a1220e068c0ae816102ca07745a58b9f0252048c5ce85750b6211dc5cc40c7973614e45ca408780a20e0c1bf83c5018e2e842588b95010e15040664087870a0e0c1bf8b0f00a2031c5d084b1172e163c25a8a9300c212b45cc8087172a17bc24c81e506f22e4c1e283630776175c0678857108a101c223845f0bb6439462340cf8fbe1e9c0d180cf022702340ee40c780a217bc24c838507060dfc58781e5078a1d7c0898b9f0b0e031c25984ab15262e545cc85ab024e2e7429983ef105620fc2eb8406824f0e0c1bf8113173e014406384ab173216ac5ca84b315260e1458785870ebe178424c81e50776049c5d1853f0c0e1e0c4598564824f0e0c1bc837f17260e145878113173e049c1b38051018e12ac5cc85ab09662a4c2c3875f0bde12642f481e5078a0d8c1dd86b30bf208d427986c30dae2e94263851b071e19241339121226a051c56e412787060dfc0898b9f00a2031c2558b990b562e541c28b0f0b0e1d7c2f7849903ca0de45c983c507761f5488388eb105214fc5d185f9046a1b0c29b8ba4818f0e0c1bc837f17260e145878113173e05942c3805109320d8c1dd8b97018e16a42d585af173a2e645a584af15262e5403082b503462efc3ed808d0f0220f406a801f15b9031e1c1837f172e0de45c98385161e044c5cf81650b0e1d7c028849903ca0d8c0a48ba3018e2d2c0938a9300c205340d191231739049e1dd837f07060de45c98385161e014424c85e10bde1d7c0898b9f024e2e940b285870bd207942578b95173214fc303840f0f061e4c45988770f0e15843a98b8b096e199458684f2829b1d7c0f2806103462efc883808d10524a6c2a18adc82930e0c1bf8127174a044c02885ef078a0eec35985f9046a1b542f785e909e613640a0c00907cd049e1c1837906fe2e4c1c28b0f02262e7c0b2858700a217bc2f483c5071e1c742d6812717461acc2fc86c30e8a23bc43c8563096e13ca093c5ad07060de41bf8b930e3a0e3c1c28b0f0b0e1d7c028849903ca0f140638b4b024e23d43c187c70a6a2b741a78b9c824f1d143a386c50d8e19243258b9d17222e645c580b719cd044e02885e90e6e01442f085e9022613b42b94113822610ac586411387060dfc0898ba300a217842f48385161e0eec5cb858f02821abc09384c30ae605245d2882d081a130c1c2838306fe2c3c5cb858f0ebe01442f785e1093207940a6852307da11cc5cc85b70c9211aa0a6c38306f20dfc5c9838f070a2c3c5cb858f0ebe014424c81e50d862c342178b990b6e44da0a4c75327521d42093c38306fe2e8c3af80510bde178424c837917260d8c1dd8b9d02922e943a9943f0ea20bb4331866517322e2c2d8838b0556031c1aa8b4b024e2b720a4c5350ebe014424c85e9070a0e0c1bf8b0f03ca071c3038b94828301442f48736822701442f486b30e6d034e10c861a819b17c456e405186fe0e0c1c28b0f00a2162c2c38b9b173e03345d186b3228103361c1837f070a2c3c0288587173e) (ReplayFast.packedGroup 6 0x1e4647807f165e028c7e7810907de29e40198ac482130474597859b03ce07940f481e30212295c5368a7d024612ac1ea4109823a2cbc0f381e5006601ec2598139159202bc57e40a384c610fc0f381e503d20b8c100810900721eb403d879700de318a03fc4f5023a019c66e84fb194a323c26d801903ce07943e488db04460b8c08487ab0f520d643ce886107de01fc65b924d1a1501fe0f481e301e22f640068c7d007e028a03ccc9d240e166c00c806719ba13ec65284f503ce07a462784b900fe1f2446d82e3256204e40ac837d191e05f489c812927c6114c03c81d107de2f642498a6482b3079c0f281e914ae2b1425982c507de03b40578ac880ff313c64e92070b3600640338cdd09f6329427a83df03ce07940f481e3037e01fc52b8a6d14f20fbc53e8b5d0b9a15340f6407f84c610fc413807f17b2318c0ac8c7c8973019c66e84f91a0a13eca1344a98f5e0c8c1dbc03f21550d66009806719ba0f7c3d587af2132423c60e835918c60edc19144a783ce079424481fd225a0412244c2e314ed0ede01f8043001a03c465b435980ce3374109827d08b242ec63e846312a2338a094c1e703d24ca4013878b0f5502c60798695026e1bac374406780ce32940f381e903c604a4627835907f60fe427a845902361ee43da879f0f120094111821f043a2b3c13e80b1014e296405b8c7c86b333540338ca50252313c0f381e903c60d6464e8ccd044a00943c687bb143d0d660338ca5238204aa139c489097104ae26d81e703c604aa094c129191d04ae9c7811a8253019c65281e703ca078c8c184db020e1eac3db8a1e80cf03cc1fd836d09ea323c0338cb70256338c25e84a880cf04a40988c8f189e073463e806704e62e2462783df03ce07a41db842d18c61e2c4608025044a3332094cc8f0a3e04a42538ca318c6138c6718045076e31f412c801906b23332271d161097b019c0d78c7c894f078c0f381e5157a12dc65b8d0b0aba490c56b412b809612f2094c4a707f604ac09484e327e20ef41e2834706c20b62271c51f097f0fe400988a88953313c006803f095213d425e8ce3230e31f41db805318c50ede62783df03c6330c1db44bd83ca078c2ad8fa5116112a6006803f07be07940f184a918c612f463e918719c6156c0b687d103b912f60f18d25076d12a601f81e503d2078c027805318fa338c2ad816d0f9a1e7469280a284e70f7c0f381e919aa003410f803f044609ca033c019002e3334631804100cd129e2538ccd003200040068d01007e0f7c0f381e5191e137c4b68106894f328c631835900820114252cc7d035e338a1accc8f1946318c033c3df03ce07940f4842d06b20d943c587970f52019c99493c103f2136c0129183189d128e31684630dc502c625780b088e30b8c92d446b885a1edc08d428f99a233342ed42058b7a15e20c0c0fb000101c6038820507520b0414781eb06ea264446d407180e20ea4a0182c10ea64de43a785df063e4b8c506871305ee3d1c0c0440f906a0fd2102c3a905820814a018071081e0bcc0f582b90f91103e16d82df0432103a102c3a905820a3c0f582f3040a0ea4160828f03d60bcc47286670d221a541e987510bba177c2e0846b04320b64005926909e620041f1446b85820a3c0f582f31f9d112602088f8885f13e427f4205921e0b6a038c3a905820adc0f5826d193601c4a01820505b60864522440f801247ba205c0490ed102a612480a88813170c20485770af6015c05b8595087110262e191fc876f0104062930f08590ed63148268873316fc25581ec871f17142e9436d80260fec8c190e507f215142cd85c516ba07b21a0c399041e083419f834086cf404c26d836706da403c07d8ff9071e3eec07b8f51076a400c1ef924d076e218c43090cd202222f444086f109fa48e416887150d450ede75e838f1f7603ec7fc836d201e136c926831f10c21a5410f90bf0766088c27992410b36481c7c743b580120f3c7c783b5097a21843d490bf1d7a0ba49209351044602a46bf438f81f63fe41b3838f076b13d427d83fb1fbd0ece2a593be871f03ec7fc84db097a0e3c808838d219a03ec7fc83df05a10e3e1c7900301f63fe41b384db060e13f425e8863211e22f410a86d10757088c9e1438f86da403c07d8ff906ce136c1c79011060e4cf21c7c0f71ea23af41b6900f01f63fe41c687250aba404a1c6c62121fd0e2e310860286db0db42768ff886db0db407b8f5086db13c427783df09b60db47ef9013249a21ac3bb8e5707130f2c1fc4385926a12f21b8c55b097e012c1ef893486db0d9c004901309f615743998fed129e010c9f18de886cf03cc783436396ba0fe21adc009024b0fe445683fa81530874009918321ca049401c84b3001a02a4039816086ab099c2a6918b28b10d3e31282d111be4ab219dc8db05c649f49a843378d26135c26a85670a1207b219ac57108a2112c227805909ce07b419885c90b9a4a2a198c195031a0ddc87b40b1816246aa14cc2b905320ef412f432f8de2486412342c98c5a157c2ff40e7858a039a15ac3f907f612ac1b742b1a3fa04ea155c18d13de064a153c6a7046b220416741f18a2e146c78841dd87be010c19141cb84ba107460f41c781e623748879412837303dc16f928500e106961d589ec83430d2c12b419f8b220dc40d1418f8726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134068813f020e4d4408f811b06560ba41c9815f03921f943bf8819010e0c24366936e81a300241f3800b1d660a3c70c404d90c6423c0058225042609f414080c11c3621843d488630f6e1e2c09f8107023600940af805d01a201343d0419d8012218c84c83e909b613ec8bf886b07be001489788610f521edc15d819d0bb604fc083811f02360c0c0af85f1839201343f145db9d6e00242ebd3e31b89175600483e70016385c751828f818202ec9f1844b23e50676004886321324b5c1f484db080221ac1ef800509f643340ee934510c621843d487b70f1604fc0839351023e046c02e819d05c60c0c01281c904460bac7e7828e857700241f484db10c21ea4431878b057638642ea8e3b027e041c9a8805d1a42009215dc00907ce21843d4801b0016030405d82bb096606fc07793e31d660cec7c145d18012002c1f385d5018202ec14684b301de4f8c2e845d5801217549f18db71b7a12e46da45d59c7e39c425c8e4c8ba33abc9b38ed48b9f09948c445bb87be189422280450ee516de4ae84c08b6b099472b45af8b5e00da2d9c5c50b8e19a2286c50d03d916be0f68549241516b62a283e88b5336446fd80c51ccd164635f84db0cad163e2ca85bd03d9045e4a58ac1022e045455e458b87be20ba2c3c0431b9915fe234862912aa0fd22bad19903d115960c4856d03d9158e31191188ac303ec19081d30a361cb42ab4201a19e0c7c10045578d2e1bb22aac5bd0a56179c2bc4553864a0c540f5454f85e20bd40f5454387ba11142fe45418d26136210bc217190d01ee872918322d64f34129807b007a0d1e1a391d88197012c065453d880648d40f44537809e035c98f447185fa11c21d0c2b90742154a29ac501027e100c4028a80881f103c5c343f187b60fc2298c3db0e2114be05d8c01017914b600391b28a4b0e9c6704505950220e40f444ff844a089c6be44f7a0f63b8426f906689e3168439e44e386fa4f7a25ec0f7000112e600c83ce895303d434b831d094f080416e44a58bc217bc2924493808a126a235c47b07ed0f5622581ec87874a0438543b3800e16fc2e180c086ef1bfc157861d06b30b1c12b432787be0b3a14dc2830d8109c61ef829a846b32bc100c139164507e627693f483d30f6c13441e7808626ca0f1c47307f1074637486e7073e4de209cc37324ae4fe409c418989b2135c0bec51102d713a40f64159846a4452051c4df05d20f0a042c55f0146108a041c0831476021209cd17303d504762768c9c82130fa415784b10791029e50184692345028e3a1885080d31a4c07d8b2505ba1ba41d993ed258900ce019806907f63372019c1e703d2028c62780a700661ed43c48024806701a466e803319d2146465284f503ce078c08d40a78146313c053806919ba00cc6748519194a13d40f381e9044604246668225045e3354677821f0c3604e417e8acf0d62323c47d84428213088c0518c4f00d233740198ce90a2200642f68cd5045633bc30d92070962174a051c013014e00cc674811d01f2458467183dd0145029e0198ce900d2337428c8ca509ea079c0f1811b0f6a1ea40538109189d04e60198ce900d23374095c5110253005c138411d80d2337465b811d008e012c252411d80d2337408e8c4f03ce32dc0198ce90a32329427a81e302361ee43e781e502da05ac2a883510252307c47284db05c606246474129806633a417e8b22824713b43478c1a823b01a466e803319d214646528cb709ea079c0f281e3023a048c08d87b90f9e05ac1a88b22824700fc0348cdd006633a428c8511196e010c023804b18c631f4671848125b9028e0348cdd006633a428c80a31949029e0348cdd006633a428c8ca50036144428384f503ce07940f481e302361ee43da879f0f12009411181230252029c63e83cb090211ec67180450096318c65b80f90ad206a40aa84f7015e295a053c06919ba07a40f18049014e338c13e847f043a33e41418cd4825301a41fc8cdc824701a46618cdc821304740198ce9191e4ca41718cae814713d40f381e308d501e64f3886706ee06ca034c3db006633a40f381e500d2136c64781070f5e1ec4191807918c60104021804518fa32dc6718571038233e43508cf280f30f6c00b93e319e6338c313826880df03e42b689ca80d30f6c0f281e900d2338c86a8c63193a0f8c666843f19e6342c1328625059e1e54037406987c60f6c21f806923f6318a034c1e503d20114034403383ce01e4652803303c6046c3da87a90f121ee43cb81e503d2028c0098019002e323c6278ccd18c64ca4095802503f2488403740b1a27e45e203cc0790026028a03cc07919aa079c0f48c4f014600646478ccd044a4bb40128d010f1a1e3c34887af0ffe4ca410a82e31805028e1f484db006633cc68586250cad01fe31686e280f3323c019807f0f5221848638079193a333203fc079199a49f49e04079a7d6088c0f392ed1a02019e07989848067019c66e84fb09f23294682803325e6088c6478079094e333203cc03300ce337427c8d0509f63294979832709ea08f40584033991e079c0338cdd19aa01e46278033199a08940f480250f1a1ebc27c8d0509f63294244932880f3019c66e84f91a0a13ec65283df03ce07940098c8f091212a4082403399aa019c66e84fb194a13d40f381e503d2006464e920709b6) (ReplayFast.packedGroup 6 0x8ea3c3c69505c20b740cd92c50dcd1e06170837305b91dfe1328de48ee740043948ffc8ebf3fe431290008ebb282c660866c8ce31d4433844678ad6119a3acc971130618ec4bd4757860e47843fe86d28cdb08ac30845b59b7216d471e423b832209dc161866c847308e411d81ea8eab03cc18e83948e93010406287c48e8f1a441ca9195061a0c5c0f5854f05be0de435f448f87d2123c1f340ad857e02b23a2c0110415075602b89e90382121c2ca8b85018207542bb473f89f222aa355c6cf0d551cd60238530837b1d040de472f8a962c92396c5c501751cae85686e68e3f47540fe471d85c60bf465747158c5a0be2389c393188a44ba37ed08908b21bf2380c70705f517461ee85d08dfb09f45c246fb8a2213ac0f646f786620f8a37ac4f903d221a492c46ed8ec6453c1fe4599983e03e4472859903251ba627c84df032d1b962318c408dc713e497d46e189f6048236fc00f28691b6644d918887cb005c22983e48daf09946f54415882a0b7236ac5490b1d1b4602a80c08d9f0cfc1a28cae87a70cfc1e9409f87b6027c468812117ba1eec04e8322813f0f6c367883b07ea027c04d89588d9f1dec5ad809921111b366b38e410cea375c07480c512222042362c6f1122e1b3a360c469168d1ace2308b468d5f12140f646ab84aa07aa353c3df0ea91a8e1ef89350f3519f632c81528cf311444f44669890607b2331c3fb09ea198a333c62d0e21198e26f82e9231e197c43082230f524be4421465fa482331c8c741d997be07642e683fc8cb30d2c8af41bd8c4606f2321c3dd0c8507860f088328a6f010c29b464396c22032319d16f07f118661ef8fda8bf34bbc3cd45f18c4e111406545db89be195a24dc04b093517661ee80b31019175e1ee862705f114de1328774873b002c06b8537073a02e22eac3230f5e4d422e8c049016516de2ac85b68b7318749da86168aff4ebc30b44a1928e11be4738aa9003a2ba2233c56703d9117635d86bf0a96484220ac13905c11046201822b11062c7a1d1c67d0c3104b61d1812c87ff12ac1c743f38b2a20042bc43d38572086412b43d185be0d042204399871e0fe21c9c22f03f90e161ed857e814f0f6c053436b80960b221aac69706a90d9e316896681ab16c406a41458bc2051219dc31f26c90cd60878f9e86570f6c16843098c521c7a10bc4df042d0c0e34a941485ff03e419a42bb87b6280a159c35f28110abe16086f4829313b40a442ad81e62372154c0f111c10a3e00b93e2850316fca0d422d802230ca114c6951995084e1bc8cf683bb16541cc41d381e6074a0e4c3db082906fe37f868d0d720dfc9b441a58dd2171c3734161935625c404a809f120605844cf41a3a45a08720cfc1eb04da09343e4419d81e60c7409b419787be0e12083c3e702120abc37f85e1275d0346004800b018202ec3ab91f2811f426406883f2810f151c0f6404d90c613ec3db90cd096e01340da8121023604fc0df8087011e041c0ee9344820f0bf408783ed0012370c1838dc901ee1a540d286ed094a17242e9408f837e021c43187b709f601340da811b027e42648978861217e002496b80231d760f3c6e280091d5a0fa49438366810f218c27d87b7009a06d408d813f0012021c75f91d110d60f7c00284fb10c61edc02681b5023604fc047804b2689023e43184fb0f6e01340da811b027e3ada043c13f09f642648bf93e31d6d0136004804d037e023c43583df000a041c0cf800927c6016c02681bf011e08441ef8863213213ec89790cd003602340438ebf22fe3b5c5b185d0820f00241f3801b0016041c06080bb02bf12cc8f941078012067a047c86b07be001443184fb10c21ea43db878b0012002c09f811f02360bf41f4819709b6041c0af821f04460094061808f00ba02ec07b8db2832f016c43187b709f604fc08f82fd023621ac1ef800510c242fc3d4878b0036002400583e909b6041c9a8819705c60674043821f04424fe4862822304c6009404781fb0345067609f88610f52041c43187b709f6047c43583df000a046c0af839305fa42640ce917f07ea026c23385f0833b1e2c0ce800b0186023c05d80f71c6d06fe431909925fd068e86e829507a638f20cfce1b009201042eb8eb6833b445c012408780160a5c060404d90c64264970886b07be001427d88630f6e1164026804500961064208804908be021c758813f023e046c1c981c90fc64604883813f10c21ea4004800b07d20f9c26d810726a24f04195836b033e068c2ec8823033a02ec725419d827e21843d488651112218c3c5801b018606fc012833b055a08b415986431f09021e431909900120fcc06883e905fe0c0c26d934510c21ea4431908f0f6e1e2c09f810726a24f0408d836b03921f8c8c0910703461764411822904260aa4012404d809a116443583df000a13ec43087a910c61edc84c8009010e0fcc1ff83e909b603441818281033a04fc083811b0b72057c1e84281a11e1edc04d809d0236008c109419da19a006c2ea81dd0bb5034684787b7023e008c10a408790d60f7c00284fb1d62218c3db878b027e047c08d85b90136021c23783ff0942009a043c39310c21ea4004885f05d607240af913f020d013622c886b07be0014431909909f644bc43087a9117a1edc00d800922fe11a4233845d25ae10041f484db033a)) (q (ReplayFast.packedGroup 6 0x7b425f852d1d8e04fc012811b018606d41f184ab017512fe1ee83db204a1e9c81544478b7a307a1f2c24901be007c0bb84ed07120d2e1ee83db088e3c42124c17707ba0f6c1a540df82ee0f741ed824901be0d2e28c8fd88493004c2d640df803e050c06f8177230613a40be81ed0a26092206fc01301be00da124c3dd07b60d2c6f98013049214ac1f28f99100223b21a5c01f16aa050e0bb85490696050c0ad82370a2a19720a1c34b0a92056c0bb82370a360f741ed81431be60f948c141438a3208da095d0bf250d007e0bb84bf0a0e14642d2817d046e007c9ec84af07f1007e25f81770a0e16940be8519046e13b42748737028604ac1ee80e70b06165c3cf87e1003e198409f87df242614944a286f120c61ca482e401f9292007c50347e18f561f7e8a4861523991eae1ee8d9d1b2e1ca46cd92130f5636523cfc3dd123223ec330813f1b3a1ca46cb46619e3a1ca4791458387ba39d46cc8e010b06031447d459787ba3b5c76d8dc71a8e387c1ffc72907fd0526347935b0b42165c0a445a5897e05dc1f1850707f2077460f45839e42366409f8ed88a4b416c829872920ad138e1ee8949149e24645038a47003e181c6ca44bf897e460c25f83dd07b604ac6f98e61204a40ac0bb8d8901ce0314486852512321ca4813868f0d7e1ae476386eb11f60fa41f180ff09c623f2292c90d07ba0f6c2d288fd1d8e040c07f890711f60d148f244bf87ba0f6c0958df31cc24094815814302ee13b427490270e6e1ca41f28d8901ce0ffe062891887cb004c1ee83db204a40ac0bb84ed204e1ca476385fb0b3a0f9c129843f1f3209940f8c2e92555050e0bb83dd07b6145c289851b0a1207c481590251cc2050c27684e9088e409c0f6873700261ca41f383ff0966288448c8095012e12fc4c14143a3060f741ed812b02ee145c6f98e6103e2146c6c480e7018a1e7c763412b82ee0f741ed812b0a2e144c28d850903e21ee40a1844707ca1f6a25fc5251399111e1ed83dd1b12409481590270e5213a406e87370cc23b1a0a1c3dd07b605dc28b90252056144c28487b9204e1ca40f8851b00b6006c8fd84c309d207b439b8ec7046e12642298a3d1292285450381430b06101c4298446825705dc1ee83db097e04ac00787df01c63e6412485150a1619763ed845321c909261ed83dd1e2205dc8d983db07ba40a4111859d204e09247e28ec7060e0ba490e40e38a0e1464288865d03da038c11b93d88fbf12fc095825302ee3274903854509da130c26384c508a606242ce412b82ee0f741ed812b1b111f6e32e81ec8b3b0f6c1ee9023205240948159213204e1ca43788a4f0e6e16742d083e28f571bc452744bf82ee0f741ed84bf2056409400b865d02520fa428a8ec7046e13b4788813f0e6e409c39489488f4f1cdc8138ec70e52198609f89488cbb13a485044bf825605da23cc8c50f7a4e1a0bbc3dd07be0f6c828902102ee0db46c98479209612fc82793910e82197433086c7802e0492330c79b01ce246a32eca0906da0d6c85a83f9124611ec48d857f003e1bac4a644bf88f20f7c1ee83db204205dc1b68d9320924144290851d1e3204a46fe8ed3046e04fc25f83f9024a4dd423d8019209a15fc7d0872905d21c1c132894900a20bec49744bf87ba0f6c1ef90210a3a04a4290836d097e364a23cc3df07ba0f6c810836d1b264d043f08478897f1e6c07387de88f30f741ef83db20420fe41ee83db07be40840bb934106da11e444286150cf6413c6c9904904461714456865d0cc20dbc09487db12363e846fe87df122a1b1c132921f19623f2223cc3df07ba0f6c810817726820db490186170dd60d348a18ed30fd21714456847907921f943ed81ed07c623ec48685a301fe23f20bbc4bf07ba0f7c1ed90210f5605dc3f485c50f4e149c3f3847b0bce151461c47e987be0f741ed83f920411e9e1ef83dd1b260f6c81085c50fce1f943ed87de82ef088c1ee83df208e12fc3d5904f20920f6c81090510a3e0fe43f38459002e00646fe89231f42099494387ef114e05dc825848d0f4d05de2fd867502ed1eae1ef83dd07b6408400991830a8a1eac28f87e68f570f7c1ee83db0702408225fc3dd07b60f7c810851d097e0f741ed83df2042148478c90472092364c3f493411da608dc8258633027e1eaa3f4c3df07ba364c1ed90210fc314743f287e10fb61f9e1b185d28fcb039c162801706c603b23f0c3dd07b60f7c81085210fbf0f741ef8f191da61e7e11b879e8fb7005c009879a89e717a42f784f30115182e3ed8a43140a182c4cc47db8fb6263430389948fb718343048a008eb306dc3ac47d9836e25f447f809712e91f5e1a491428fab4a7425583f88f9f414c7d182651bfd143628e850c8f9b41bc83a867520d11f1e918830723a51ed61ed8fd883631ed47ae416988a60f9a0b1c16902c6268c0d889528f8b014439d47c387b60f747ec47b989da47ea045c08b07f11ed60d682750332254a3d6c52f01de47cc1df91dc8f5719d44a043d5889e0f523d3c2750f36240a202c3db08091e968c5945902ad1e861ee83df1fd11e7e09f88fa80bf1e7c02f806113511e7e4ad806312a51e6e1ee83df1bfa364c0628e6e8c330f6c30c4797a27e195a15dc2bb08d248d23cad38721b2463a3c9c4c121b24e1a3c6ce530eee3d3211dc20b148a) (q (ReplayFast.packedGroup 6 0x1f5c161861e81bf0f6c13a89d9136225c44de89bf02c61c5c7b240cf887e0f741ef83db193a2a2c03580cf07d2005c61183f9253237cc76385a30b4240847cc902b204a099408194290e52409a067c0df00d606c42338547151616f419b86d5099e15c4228844f031e050c64e843f00be06b407f876126b6033a07fc3db13b20f6c4d58989135a26944dc892712a6127419c860d004603fc3be41b19516135c30089430879063e54583e9000e063c233841b0223180426b40df80d62a2c64e805f01be0fa400383f90222151c30e411187b60f7c7cd902f08a237d41328ec9089e0f542c785c9066206c206fc45100d6327421f805f07be0f6c06f83d50b1e169c13a83f91a2e34547cd902d13b226ac4c489b1135a26941178581093a14e48d7840681bf017c1ef83db0a8e0fe481781f11f3501ae64e805f07be0f6c2e280df00d60f542a381111f3611fc2bf86330c163e9a088c5c507aa151c0888549089e114421f805f07be063c0f8847f0a1a143c42186332722182c8358d9f20ce41a479287411dba04fc4a641f187be0f6c2fd8df5205a09943058673262a4aa44d2860d1371063e2a3805f0c39044602f83df07b640bc23f857f0c66182c832406b81be171464e843f00be0f7400183df07b617ec7d09021209204443f39183002e308c6fe85a104ca063c0ff87f50fe21e64444806b0c821e6c33993410c36412c33a9046831f0b8c94641038bf625ac5158103255504461ee80df07be41248288c9d1f42171402f904d0e5204440f687370a8e18744cd8a07149e18348234111887e0f741ef85fb08aa37f413292ab05d23b4a06fc0df0b2a307a06fc0df18460fa206fc429031d033e1ed85fb04c64c54305903b206a3b2c81c8f9d0e5207c202fc01f019e037c02f8111031f109c21281ca8223033c06f85c502220f8c0b5c54502d5044606f84ab02220f8a0b0c3db04ea276448183891369044606f84ab240e12b4257801f08ee17a4067814307b613b439b828f07ce09d44ec8013137a26a448189b50c6a37e46c780c51cc9017e06f85c5003e033c0a183db00a6015c02c852d086210a498b81470e6e481c1f1827513b215144de89a9120607b40d6805f095a07646fc40df819e007c06f85ef0bbe151408884cf18d60f8a088ca8b09ae180421e80070ba5037e067801f06fe112c2c78123019e007c1bf83d50a2a17242e385a70896163c227814307ba0f6c39b84730ce6131411b81650572058404684bf144a261c4a6849f01be11b41d0885f13e20bac088818e897f0f6c32586490b2e271c4be89371e2e0e8408889e4857329543248a2082cb0f6c7f04161803e033c0a1837f0896163c1ea85130b8e113c39b84730ce6131415c85c908a20f6c28f84bf144a192c2cb89c7207e39b40b2863702c1147e2c19044897f007c067814307b6037c14e8165047e276425f42b987b639cc28f85210b06165c5128a3f01be1c6c15c829f073627f22cbc7170c92286a2c1d03d0e524102290c3db14aa288452786492086410437890368a3f40fc82286752075131631785b288e7007c1bf844f0e6e033c1ea85c70896163c0a184730c5e49a40038603098a0fa2239c3db275a28dc5238a4b0e2e3f9a1bfc01f06fe111e4b7843687130f6c02f85a91bf219d46fb40df8c92037a1bfc0cf09860f8a0ecc6351369050e1fc85110a0e0f5423980e782fa0f8a067c01f051e007c1ef861908fe039c0a18ff91ff6400428f8389088e4eb41b785211fee19d451b81d90e36098c52388db06fe13c40674521803e186428f844700320f7c0738f0308fe3fec11184f506b608fc2bf91870ba63edc3778e530a3a1f1c7ff451f87be039c7818ff90c3209d47c5877f024a004c11b8eb9070635ea0ecc9b5146e4f4c38d8a4682870f7c800801f07be18647fc8de5028611cc240836f1ca64c5c13a8f8b0efe240c062836d1af5050e00f83df0c3211fc7fd8ff903b209d47c5877f135612fc0a189b4897f192432689bf22f6267a0ecc01f07be186423f8ffb088e4eb40ec82bf04ee09241dd89f913e64de432489fc83b3007c30c844707120f7c0738f0308fe3fec7fc822309ea236c067844f0a1a4e447ff87410eae27f47db82cd0271033e1ef8f03086e033c02b80590d6e394c7a681d90eb1111e2259206871316f464e854507aa481a1c1c13f124d092615f8c2c81cf039c00f81af0c31039e30c801f051e007c28785210a3e0f541ef847f02860e249c88249088e382400f847f0a1e148428f83d502860e249c88249088e12fc2c190e507be41b407385a5121618e431a890312320afc581838311da09ea223c4bf07be11fc0a184470e82165a2c1c3df21ca039c2c189110e82169673f80c51b4512fe1ef847f02863a043e6828f1c16439425f8da48b2f0f7c8358675051e43942c1c3df1c1a3a0c6d384bf81ce03144884447a0de1d04838424987be11fc0a18a171496092473e90e51b420a3c0738e07018a246a1f2c01728690e262908617029e45120a1c2c70285092631c8635137e295415f838321e21cf20bbc0152869050e8ce83f881bf19344e8401f803e179c2f78545187216b400fc177003e13a454583e30d2e17aa00fc01f07ca47ea00fc3dd04920f6c0bb801f01be0f941c48f111b1240940a1822309ea37cc64e8f99250e1fbc3c587b7088e) (ReplayFast.packedGroup 6 0x18d44cd4097819e00848728096819f06bc0b1808904fa087400f83df0705025e03580890c36007c1ee83df012e411c6c980ff1329025e1ee83df208e19d4824408980be0fea035c08900be0fec1ee83db1fb2008400f80890282481c163805f019e0f7c1ed806b0696025c21d90e5095a16fc1f181a104ae0f240d8833f068a40c46c58f9b1d9204dc1748f13027e24ba044c0cf003e0f7c085808907f212041fd81430705022608583f9071e004c00b8009000e033c00f864707ba0f7c2568165077e0f1c1e682a1248e053424a81b30b9a0b0c2ef85c5019206347e48eb31bbe3bf47a0815b0a820ca404442c3803e0f741418e508543042c01087a107c6063c27483ca82cb007c323919c82170e3c00980170d62001c067801f0c8e09f41ee83db02163f141418e61017a02e425685cd0921042e1c78013002e1ac400380cf003e191c085919d003e09f41ed80bd02c9042e01082a107c60e3c00c8013002e0024067801f0c8e0f341618681021613b427484e7036207b44e5870f0afd0a8600f864700421a141f182c3071e00640098017019e0a84276810a85430e3c00b83c7058643cc1c78013002e1ac400c8007019e007c323827d00420f6c341916f021617a405e84370e7615c415082b91c390e3e01083e687073edc1418e528697015c0b2c2a11c9d042e1ef83db1f8e40bc6fa8d8b1f3609941128988819f09f4067805f0439033e13e821d00420f741ef83db0446481c1fd80cf1f3240848d490271d8e0ba492087f50f620f8c1f384db0026042c6c4813f09523c42067c01f0c8e0fec01082c700d6467404bc96f087101ae010801f0c8e481c16383dd07b64e94147919d0d0a126425a89d904ea181430a89b9120626a44d789ab134a14fc04b85b108da0e64202401f8042007c035816507c6008430c84e712de033a0b2c01f02c9051e2b3814681cf139c94e40cf8c5e10e421d847508cd01ae3e1801f819e00840c7816301ce09f403583dd07c613b4494870b003e182c82a91b702fa0fea00fc01f07f50aa6274817d0aca1d9c1fb418f89ce0f8a0b1c14307f5039e13e806b01ce11fc08bc1e30d05039e06783dd01ce3fba064c0c90275039e8db8cad0042039c1fd40cf819e1e8206ec0631bc9033e1ef80a588fe3fea035c02107be43941f183e7240e005c1fc83fb2492171402f861b043a1ac4256817d09c20f24035847f0902029483b406b87ba0f7c8258d931f423f2424682250f362402010c34b00420aa4035816307ba037402f8517019e114c25884b30c3616240c78e751c02484c08b418f89da022a08bd0571b3203140c7402181ba017c01040dd87f60aa2010c6990552058c1ee8517019e0084258861b2426182c29240218d320aa40b1851701ba033c2f484b109661f5439b8a070c36246401087aa81bb0aa428c85070a2e058c2cd817d0e6e12c4259861b0b12484c06e84e28113066408b406b86960224255806b07c2139c1c7838280d70224255806b164a0d2a1c1c1dd04b90226044834b82c61e82154c3dd02c61ed20dcc60b083502261fc83f317ae03ec0b181b9164a4fb404482a9069506e61ee83f307aa114c0b183db1be640945eb8d890bde015420380fb0d2e17ac20981f909da327476380bd01763e641d381cd030a099478887a503720e0a209c3db07ba40ac02f9025204e1cdc394841287ab01541ea43f388520f5420384290896114c2f080fb0d2e17ac0b18579024624f41f9444b8bc211ac28c852e8853101c003852d009e0fe41f9441b8a4a138a1f9c0fb0d2e17ac0b183dd07b6409c81283f300be40ac39b80390e523624209c919140e0086010899a87e7058c1f9825c880f03ec34b85eb02c612cc203804f08ad101e25983d587aa30421ffc25d164a15b44b043d581f61a5c2f58163184501de16284b300ee00bc07743c3865a076a1d0cb230f024442044c69701f62c94958808905b90e6641f885a85d719d483541b189ce119a0b1c16303620ff417543899cfe3a0c3a08e8086ff0f6c4b5895f12ae247c08083399d9a3b443948ece866f0dec13b42eb82c6186422582eb08ce0972175c4e716490ae61ed8e6d1cca36ec71a8e6903321ca44b5423789da1a3c26841f192822534325892a836306c41ef83db02c6109412e8fda8363058c1fd418f922224243038914814b0f7c8368da320e638241ff8e7e8007116400183df22de063c73d8e0520ce3f446cf8fa70506031411280a4831f096c07481f107be03a412d818f1b4239f47e981b11c0d07c61ef8da31faa382473f81b1818a08ac480418f80060f7c366867525ce26520b1c44b019d040e228805901f20cc207fc22f04563e842f68fc8819f033c2a284130b3607b407f810308a2058c0be87a082c70f741ef83db2042048c289859c820703fc067859b0a8a07b42e485c707c20e3c209805f07b6115c081816302460bfc28985150e6e0f0c06f8a450416064498a8825017e182c7318f150fb23d7a0b1c6190207033c1f0839881ff033c1f0838f07f2033c2cd854503da17241f0838f0826017c1ee83df07b603fc22890212056409409184c70a2a0d2c39b90271e2234743948e611442260c04a81b712323d6ca158073031903fe067859b0a8a07b420983df07b6115c7ed85c90b8e166c1f0805f02460bfc289873701be2914105820d04ee)))) (q (q (ReplayFast.packedGroup 6 0x34bc3548407802e44fa202c3f31e990fde07d815485031fdc9208ea4824713b409183f905020f8a0b2c0031ee61a5c07d86031d5618841f98f7d05d20be40aa87f71ac649048c1822309b6059430e43f381f61a5c27681f927da16f42bc85eb07c50f8611581b887bf1c9474e43dd89f2253a102c4ed27da07e40a4820487b70be43fb92411d510f5e001893a82ab000c17c87f7044a1c7c1b1408b811605521eac4f907974e140f443a789b621ea1cfc39307f50e661138256872713d491440b3800602ca1c7c78106c20ef417d43898c5a3d621c1c3831e990dfe2a8837e870f31847a74383a37a3b921bfc4f504b90dee18381b886df089c0dc4363844a06e21acc6810c2d04de099910d026d0cfe201893e856b0ad490340b5816a2182121c6ff0d1a0c7c03392e3094a24b42bf41bf8dfe1a341fd833f239a178c28e8243067a0f240df434b80260d1627c8796868311e41a9433f87f20874a0e861a867b154c1c381ea86731a5418f8414864b1a44a0f82dd08ba0d443938720862b153ca0f42eb800606ec394843f22a61aa2161c151091d0ae6001822505f206e43fb82fd07260b8c22042b780120fec1b1851d0ba5069634686ff05da0ddc30e83bd067e0694373892d0ea50a9e10186ff0e01095e00182568543137c17492410cbe48743f986c9222509ee27e8307270e30bc8f0425783720be417e87f725fa496a11bc469050617ca10cc003134e173a0f8c61d06b2185a0f2c18f10c506e600185f48363000c1128247059e423c85f821508e20f5a0d6c23f05ee0604a0b88e5002a326c8e541a184ba2c942ab85c12411007e12e8b25003e504a0c7d08f24ee08520b2c6ef02c3000c1534157827e24920aac237235232b40ee83fc8117145c288850709da052404581ec82231a5c253410b995e0d0447240ffa2fe11845f640fd8006199a076c4590eb9037e001862705a10376693894e81b7153401b40d5962a00da043c5bd010d027e183809e812f4e9c7f3409580062cc2044c5ef02ad020e2e5874c80c7468c0f4405f9c66118c7a540519c4a3bfc2318f00807b1a4c26b841d0a81008e2019273141500860018710803f2364904400380060f743da801f12520fe40118021003e063c001808921ca00f40aa83dd03b20fec288873703da12bc256861b0e1606e201ed1bd003d008e00f84e900a1007e3d08003807a0f6c1ef8fdb035e078c011800301da0b14041400380060fe200ec261077a47fa001c3fb0046007401081e307be11fc01e801f00be0a3c1b7821f0006186c2bf941d23ae1bac4e189050942267c0318d3680470fec02f80830b11007614780890042439401e801d03c611fc1ef8da71d063834062907120ee007c07489052402186c1758910803b007423f803d012e078c14786ed01d2008c10c85ed07f6480430d80d526f6025206ac3df01aa244448d89010f9a1d04833822f1f5102561ef80951b3e2674525860914a503561ef80db018a39ec1c480d51c81036e1ef8e0b1c1238146eb874101ab08bc4ce409788fe0a74011c3fb003a0f7c23f803d003e017c3b18acf1316274449580950046270204acda30e82369200ec3df08fe00f400f8095012e02242c483fb159e0a744c58905125600746bd40978112020e14781e308fe00f49fe8afd0c361f24041409588fe0c9404a80892872087204ac28f064a11fc01e8095011200841ef821d131e240414f82b701ba262204ac28f062a11fc01e82230bda08740bc84cd0c36020e13a83df1ff63fe47c58ff70efe303201ec163007901860888b80807b00f4028c02107c500f601083db09d213b439b803d0ae206c404a9283086212b42578083035a09d44ec80511352254c48180611bf1020e00b8082812b00f40d885710042025402b8097002e036c0414097807a06c404a808d0932130c2b884e909da1cdc0d6802107ba0f6c903827513b226944d48953135626bc4de853301aa16340f285b10eb6217204ac03d099202542198602812b00f404a80190996003204ac03d036215c42b584ed09d200848d68737003e0f6c0d6827513b2267c4d589bd23fa0ce44b882b9012a240c25a80511fbd00f601084470042139c2748097029a097401e805f0b8a05ac25684af240e037c1ae83e7051e186c00981b302c1037e01084e709d2025c0a6803d04ba171407e920702d612bc2768737221e49443c280de81fb0e7c3a940cf81f24a245c0403d89da007c01083db11ca2c8c12e833d1012238c02f85c502d612b425792070c16187c01e82fb1b1a05e425040978c5e10d423a866880d70de45764051804203fc02886370c76283a028c021142a18e4523401f812e007c1ed8fde803f00841f38097019e095c00f84e90e6e005c085806b07b609d44ec80fe803f004c12b8051012e033c0b2806b003e09f41ed81470e6e06844728caf164a307c02f8763159e238c678837f03e2187c30580fd1d95095e067802103b313b41f1405185c6005c085809700d60f6c0ec89d901fe014439c41d986f60bec1e6827a834300844e989db0c6a18e43e289de82cb025c3e1414d88ee1aba085c021240d03fe01089bd03b226a2067c619012f01ac044861b04fa087401083dd019e025c0c790e5240e0f9c1f18017125213a4276870b0c163f2c82990571daa36547d187cf044a0ba43e28995131e) (ReplayFast.packedGroup 6 0xe2401583830a1213e413488692452138a284d43d0b163b9a267c50309810e7e8f881e887070c741108f491eb21b949cd8e33052e3d4a1b4c0a3006e3d5c348802b0c061d547a583890706105c27e83691ec90e0e77383d51de10da6281922881473d5c01b802b1e9a12a407d80a28607140415bd1a503d1038e1748368815714041cf40a39e960e241818021216a4e4a01bcf571e9600dc79780ab1eb23d447aa85590e52028c74f40ab9e960e2434886030c624d04267403780563d2c7a684a901f60fec01b811107063a7c27a8d5705fa0adc1cf9341259d00de07d811107f632b40098c1123160fe401b803b058a02ac0718b0a8a07433416844e1851a464a265c04901bb037435e43938c5a0e4a1dcc3b904d10e4e03f826908b221a41c983fc883b15642c544138ab21c0a205c6ff05f50e9e17e84a086cf0124010432b86a222dc47243039e923b940f4805f10722d1a180d1b722b632b407d83fb0df61d1a15bcf5308ea3d62101cca1048d079620581e8834302cc3fa419b88c201fa0c1c2e9089500ae0158f3e82cb00fc01041159106091a015c1a1030605947a5811500560e2479784e10d2a29dc0e9830106e6066a015c115005605940d081e51e9643fc31084e100261a5453b81d3064242ac17a803f04061ad41f5843f06ce3d6212bc4cb1dc9079687f8621096e3cc4799832b219a130427a84fb1dc629dc0e9830305ea066a08ac36d005705940d081831e9607947978f4f00560e2416790bf083a0b4486682cf217e089c15c836301e6138c2099229082e045475092ed1ec100ae11390ff0c4200ac6ac8257082e03cc6a4402ba1fe188415b802b08062a2c1d38f64856f43fc31082b883cb3d2c7978f4f07120adc16790bf03ca107215bc389056e0e62015c699044e1b0c123826900421e2c44185d1008a00ac01486110c262d0c3d18730880b1fdc17c43dfa4821fdc41942a7a132091a0d0cf2f080a3d340c181651e960e247a782270342099e17e81b8834303ec34a81a10f0214243c341e5856e0ae20c1c26702ca3d2c87f862103ca0f7c16890cd03060a9c27185592452140c27d8f610e4a3a82281ceed0e4a3a5a271cf651d563bc49898f7c830743fc310869506b60db40c181551ac50f7e25b8f331e7243fc31083de83cb3d2c0b2826721fe1bfc26882a703ca43fc31084e19e924cc477244dd88c209c2265cf591e924e7c7a941e58d2a3d2c79e8f311dc6132c27d892d24520bf40f244d186da0692267d2cf0041099e0b28f2f1e9a1a5400f84cf05fa0c447a5838901f6099c0aa81b91aae088c42141d18d2a074417042a78d2a29dc0e9832106e60a9a267c0fb195e2c8c3c082a6899b012425144cb8d2a3cf479b84c7273e3b8a264d0cd0645131e0e9832103a1131605987fe897f0994225400380061c520acc00302b112ee001878c8963000c36c41bd800606f2257c003185112ae00186c48537000c14d44a7800614da252c0030ba9078600181e08943000c48e43b580060ed21a7c003069d0cbe001832e893f000c44b424580060912224c0030891126600189fe891b000c4b444798006223a0b7c00302dd11d6001888a88e7000c40d447180064c12236c003266d11ae001881088bf000c401445b80061dda225c0030ee9111e00185028377000c0dd444380061b6a21ac00316c510ce00186a08863000c34d442d8006194a214c0032449106600186448803000c2fe43db8006164a1dcc00316c10e7e0018442870f000c216436580060d92191c00306450be600182f885a3000c16842cf80060b3a145c003051509a60018268848f000c1234005800600121b4c0030fd90c0653b83210e560c0a00fc51b003d060e001839e82cb3cfc0018f4b02ca3dfc3168f3b06023dec0c18f75044e0f6a0c1cf4b0c5a0e1c7b883690006156431682250bf24dcc17c82d106c61fdc46f82fd03fa0b8c16c835103061c8a1c3c0031d520ba41c38d612306136c17c81610fee1bbc93b81fc870f03ec34b815486033d2c7bf83f31ee20c041b4cd612306136c5f743018d2218b41808f6302aa105c77743018d2218b41ad81548503000c31685b6840b0d9c8ab887a82cb05947978f4b040a10a414083010c5a156418284311abd0c161d3918286033d2c6b18f7d1eca460c27c84db1d560e1c374841921dd0a060018429044a0a04316871505a20d8c59887f7219a0c04182918903fa0da415283b905d248a427c8f60877315643168ea71916322475083b9188213e449f845b08be12ec20084dd0f0510a61b684291abe358c316855908631c946a1442980060a041cfc62d05a243341cf4281844a3df41508eaa840b000c0b28f2f1e961a441c4820505a24334140838710f648a426d84f9230635621c3cd6306963d92140c003048e423c112815523c200241a29356840b000c348838906da0d6c1688155219a0e7c6b1416580063cbc0b282051e960e1c7b98f6d1ede1c541138280870f000c7a58389048e423c1c380fb0d2e0bf4657838f164510766ad8d5f25ea350a209ceeb1dda4bd474b42059e5e059434886030c4208147b6822703720c1c7748256840b03ec10241659e9605942028f4d000618b434b80fb0e2a0b440aa87f71126104c8c184db000618b416888931ea23d5474f841b8e5249ba209cd5f1a86357498c82e90e52)) (q (ReplayFast.packedGroup 6 0xe2636c8ff4868f0c1c23a430184ca3e02154c2f90ef60c1c8f083ab0405020e9c8808307f9058e1c48f888287092c3a241199e0a3c3478781bd1e0d0446021802080e7058c039408b80823742039c6c900e646f40888f0080e7044436a86c300e6022c00c91b30d2e13ac0a14073811603ec00c91bd0d2e0fa4085834700e60bcc2f684db05c646cc08885f702323f340ac8fca82330c1c6bc82f904d23adc3df877b016604fc08c809922f9048e02080208117058c36481630d5e058c18081111252022c34b812301f61a5c8319059044e1ac482f905d0c4a05541548d9a811724a434b81230602044404591bd09423c8c78d8f211e3a089c31282f925d23a6a250c3070bee16a40dc430182c6044418086d48247050c09184ea86031a9c3618301195a1a5c08884b707da12842b286490b3e00aa250c11101160fec11a82fd09ea24cc25086d988ea3fba36ac9291fe5072e2b880590395128682d84a120c11b360aa8d788d93044472846c5807e02ca35bc47f1fe91ac6141862901291abe0888f888d4f04447da46a18c521a6e22d82f88533011c728401da7f2007410f419183220a643e442a9a30646dc65682a88bdb10542f6831704710e3e1c782dc884303ac1e682c523b2210a088c2b50221107e106841f041d01ce87293d9001a12cc039920c87bf3c1c75e84a51afd0e661069401041d044649484211c7a108472e86a108421a6c35391bd07be344c08880fb0732389a1efd1bd0222389c7148e2b044e0f7c70a46a78d42108434d8d1302220c1c96681b88d43050c34dc69b02471a5c091469ba37a1084088869b0d42391c7228e491c46390c316830723821282350c42102221a6c3508e911d2a3a1c316822718260be2350c4210d3646f42068bf9048e423c712811123c20db469e469b8d2e13aa34cc1551a751a36315862d2031196e2fb80208a2318b480f4507860e3c2a210c697084113ae06686030cb60fe224ac40d0bed048e34d812288430e2c1b343898c5a3e5a0a1c14307f5000e3a1800282231a5c088840d0cc109ce02280491b7104461c48495022203ec4948697082a0fec2839211061a0c5c13982f511ca0de422e427393c207ac35c8c2509d609ca088c697071203ec20a8929061a0c5c1fd85110a0e46f408890af03d60bcc3b288da82230e2420685f702221a84015868d259e0fec8de8699081a17dc28380fb0d2e00148db8851031205f42a8858f084211141f580171b991a661c4869701f6105417e83fb0a0e13d4494859f236e06240be85510b1e0014428842107d6111400b8dc1094236fa346c69701f6105417e83fb09ea46f4494868d0b3e1a62350c6970d370fec2838565a36e159234ccf2b09423ca2346ce8d09423a2a341c30d062e42bc1e081eb05e60b7a2e5c5cb0d491a0600a80008b3f0fec11a84f505fa11ca0ecc68d26c5050e0a181d889a317742cf44c78d2a131a0a4c4ed02910f4634a83d0837f06fc268417d89ce05f2081c571020505ee2ef817a86ab03ec1aa467380964e4a00fc2ad003d033e2b880ce8acb03e42b246698dde10620ecc92903b1199e066857f233a0f343874111892a3ee434b80fb081a12a41fd811109ea141c17e86670cd200ac8db85648cd339542398f048ccf03ec08882fd07f624a427a900b200a11d48044495892a0e2672583891f85125620689290603125449483fb0d2e0c04333459f81f615a42cf8c1e8ccf0fe48a4865b0c0515962b285690311198631886028cbb03e432e459f8b3e0aaa32ec5692851194e05983b4892b0fec0ecc3f90a2226ec24a84ad03b2033223dc47b07f1035e00480d68c9701142584025827e00921b2c78906c919267f48fd9237a3c02322c4fd23c21fe44584641801217fa31dc55b0bff1bcc8ab85fe8b6713ec2d986568c7301146f34637808a176231acde7214a35f21b8c0cb22ae0dc21cfc4f9073d18ce02a90e081af035c922461f809614c230cc4610ab6012c35e461589f616cc353461186b64f1a305c225054118264f3859f00f1181e02285fda16a37922fdc0451b9917d66a690a51b9917ce85a8dc4820f004c08345eba16a37ba2eac0491fd1174e0208de28b9b01046f945cb91020b3a2e3c2a70e7d00d623080348b6f03cc71240e588c203922d9c4db1515131626291e089ab23cc26a40a3814609a22d8c6e91d6d16b60aa8d7c8343068494345a9844e3faa2d3d19106c9019613280650b9d01f612c807d13cd169607890e08b473e1c23f8f908b43010c0238db48b3b010c235459783d2164e434883909f22ff206bc0d701b5163613e80bc8b1321a42b5429b88d20a6a2c1d3191d7515ae89f93aa8acf0c1c98545538086011c6dc45378c460be2299c4c50429071e0e38fe4814b02947ed452f844e100c38991d51885149602286bc8803098c21f840089bb18ac26e452199ea4abc9ff451f880a490228ec52d21c1146620883868a2f004c8d9450f85062e1a286c62d082d142619c8009091d017e346805e89c70fe41c085c50bde12521e5c26104350e263168366869301244f142578e1e46e41a482dc8147213c46b405f8dfe4ec201bc4fb079500ae7a5802b006e028c77283831e923d6418f82011e9a095c27d90dd259e017c4e2438386b60ce21b4c0f30671028e0158037021e4c6c19c4037806e028c1b48f571e96) (q (ReplayFast.packedGroup 6 0x11400b8dd481d70a6c38080eb081a1c2438580f706721c0c7cb8e3d1f2a3bcc024846509fa2712384c0eb081a0a6c38087090e172dc4015470981d60a6c07b833900623e5c779841d1f290ff6a0683fc806325e407b86c9063a0734018821e81d71c2414d87010e1603cc7cb8f2f1de60e0c2ae80ea8e171c242d2829b06721c0c7cb8f951e5e3bcc2ae858a8e13169414d80f71c7a328c06d4703863a32c48ff9257288e0b62344c31d003a32c22d2c5a50e010346240836d051e03422d2c1af1f110d4e99d8352858f03dc8b041a383460b1c344417b8afe05ec1c04331816e0cc22a6d0d10fa62fc2264cf970ab21322075c58b1f29036e0918dd481ab01640f180130b4a0a3c0068a8b0282036c06a80eb091e0b142a688428ccf078c1fc814f0cee30d43334701809a3e1a2b0c561170915b628080a68a83005c07c83e909ce18ac2a0856d02d21f6a315c51302511826024870d16321af201ec0f90ae200f22d0c02109af16844908dce868f14041a344b38ed21262047c08f048d01f6023815080c3461c03e8060881f0bd492a43ef8a02103a0d4cc1f21d209720a6c60909ad018602b8571039a0cc4304806080fb15c4876807d0352033c3ee850b02990f0e2a7925a84630734016415188d208c2016c13302760544016872d0a4500c601881328767001c1d983c30181077625981dd18f101367c8804d1f12118431583ef01f64b6c07b8f8b09f6332401543ef809a3e241f785d88dfb328c0a246fb8d261af458c82308d930c740e68bd91a46479a1f7c049008a38f485a8dd48187116436880bd036a030c08d83ef004d1a962498dd48afb01146ea44c98e0638f2263c4c9249912862f787090afd125e27c8352871701642d2414b88821a940e8404d87da125c026814b0d2a0c7c1c5860304864ec41dac7050a110e3e1c782e0871701340a5869507160ed20a5c4a1009a03dc14d83b502961a5418f82290bc6017c56a43ab81ee468418e806703e208849fc8179053e0bec1af82d883e303dc8d0831d039a479c5ec414b87da013414d80f700b2438424b8f911d5a3e547c58f971aca1d0427c85db1f261a4403385291de60d0409f82fd05ba0b84489835f0e9e2bd2026c497081a0eac26383ed0046041c0e98f2f1f1607c47cb8ef31aca1574026814a898f0eac250c4971e5e3e547c584f91f2e49648668323051e37521d5c40d092e03dc0f883aa820f004c87281070b721c1424741f187da008c0e9869505363ab47c58ef309f6176c7c986ff0942041c0f841d3898e29dc0e987070dfe2b0a1d5cf91092e3e5414d80f71f023ab47cb8f8b0e8213e42ed8f930b3238f44b18d650afa0eac779457d8afa0bf436988c5118e20e43bd86fd07e915f60e6869101ee15f45ec813305e247922ccc4690506103a24bc4970d2e0e2a24bc3ed092e0a3c3648f2e8a1f11a428744ad9f2e3cbc2468498892f0a3c07d840d00b215c42a284d1183e09740fc8599004613a417f835d036610dc0c685c5092e27bc25684d922911bb623491e88c9b13e405343b59f2e19341da86ed1f161bd4797464d8dda3e5419c864d1f150ed6376805901ee438437d8f95076a3ebc7d5833f1ad51bee07b8338876b3e3437680f71f223e2c27c83b5070a20e471e912f12c63592376c4d11f2e3e3c1008f2f01f63e447c68f950cea1d041458c070ca211a471e90b50d91134607d80590ae2151414784a9183e09742cc84d105fe0d740d984370b8a0aaa011c6c500451b6e435856a8dab157402183dc8647010c19146c59f2e18947c7429b9f2e18a47c8402380460a6c3628f988d4b0b8c37786a48d8b191c2d1429b80460a6c7c4448982ca4382076c40301d90a6e244829a8d5f1574392448985a2224c1348f971d5a1b14434862f0b263e3c7ca82ed1f26137c98987291de6122435444a18622128214dcf8d1f020a6c7c58f2f01f61abc6b289630d3638f2357c62f0cdb100c13482cf05f220e443f877b01db03b460e429b8c5e072c7c5402380463e22031c46904e1008e7c68f911f0e3e04011829b00c6258c326c5b325b5163621c843f037515868f98c7885373594201822b08623e3a031ce3d05363e3a011cf8900463e2c7c380590ae2097427a8c1f05fe10dc22c80628a8b15c460f825d0a8a016427482ff0ac1008e7c48f871f163e047c88f8d0b1a193471884690506008c6a9801327ba3042326c0fb07ca1b222c6c0fb00ae258c85a864d1f5a3cdc6b48dd9080608ac02192b90b4e043422c80c30b1919367c680fb00ae00344b190b50db619346a98ee3080608ac36a464d8c9a13643578d310cda376a326cd4b1b96010c32646db8db6354c74e82470f164cd236dd32500411b6611586b08dab2ebc12346c99baa1abe24681e88cdb1044123464d8456100c5ad92b9021a227c326866c8ac3053421b451b880624c226cc0fb0d2e146c2b084d88d4f100c15d464989fa0aa2050c1b501410d262ac834888db111423645ed809622522d7c0451a69163e9bf8020884342fc19340db81b62c5a06ac01309de035425984208313004c03983fb03120fe223dc04500fd06262e283810bde15242f385ae82fb18b45b8407381f601cc34b83fb195a11ec0c4817d0b1e0f8a2d4c2fd0829167e7f980451bdd15960228ddc89d74dc419144a185e20b721d5c3070681) (ReplayFast.packedGroup 6 0x15743928ff10d22105417e831d01ba3c02018c02d035e0ce49a08031016e3b0c75b8ec51d321a3420e40b7805a00c419c9341016e1a3407f81a70ab200c419c90b507fa11640da84fd035627140228dea836b14942f541ab8ab213f49c489c50e4a0bf402289811bd9069e85a83fd1b9a116423d40ffa03242d431b8df0816f00c402a8339010606bc7808fef1fe63fd427e8741216a18cc1fe867d1af2122c09f834115ea0bf429382210bce492405b85730ded03a675b80c38d1a2dc203bc0d51f2100b619c80771fb600b403b93a31fce3ad47ec8fe50ab2030c015857b009603a486e831d13c63bfa074cfe70ab23f9475a8fe10e821c947f190b50d2237840cc854d06a2507c17082f5062e06ac3a78b44818715647f28f8701d23bfc27e922910c621a43db880d1fc20a5c86e8cc525aa0bf418b8223270e17e46bb8fe3157610f203bc33900ee00b4061937f0056126c7f440c380ee00b401580c321ba03fc0498733063a3c3207fcff31fea17dc37a40c381863fcc7fa937d0de9030e34680930c32405a049c55b00960f7203bc05521c20ce407f90dd05fa0a5c02a8077005a1b240498fe91ffe3c0c30381a68127437418b82fd052e4b546628055012607c40da8559018606320dac4fb062e0bf4762901f1b0e1e5429a901d036a402a0f8c4fb062e0bf47f98eb71af21e5429a8ff11fd606d6270843c8127437418b86c9198a088c14b92d500aa3c047868f0f1d3213e4620865f08b23c2c37e80bd087a0e9404940ff867200b43648529036a4e047f48fff1ff63ae48008d7b1e0614043a083411a5a03fa0dac1b503e208c42ac939f1366011485a8dea8463406423089eb008a42d46f841f1836a13ec7f78ff31fea3adc6bc8741068204fc17e867d0442105457a8293280506d67808f0d1e1e4e6c78441a78a0222e48bb84ea818706d436880b9124603640614153880615d2074c0550d920c74118897881870c341e081eb034e064c0c58551036a063203bcf8b009a331414b8055005a3e5c7c480771f1a42d43198dd525ee359402282c507e2116405e40778ab23ab486e82fd052e340c6b2807703e23bca03bc4fb0f2500b619c802d00ee3f6c8c383531fc2461c1a993a11fce3d2475a8fe50e82157424f858b0e4a0d4477f8fe3063a511203bd18706a601dc9c0802d216a02ee7a681111bc901de03b918706a6013405d90b504ea258c01680c30a520cc205dc02d00ee42d44b180bb0187258c85a831d082a088410f93f90c02098407480b7062501de03b8fdb00ee054c8c38353216a1c044ec8fdf1fca3f848c3835327423bfc221858b09fa42fc2a881fb0446030a03bc02d02a614a48c38353009a01dc9c090b5072a09e47ff43958efe3fe213cc2cf217e091c45e81fb0446087c17e83d91e0501de8c38353216a258c02682750662313413c80771e1909e685a918706a6013427c8077059e0b4485f90cd09821544061822303f60ccc37a8f0e82a74684270802d216a258c18e8221082a0a4c30081eb01d2121405b82788187087c10e82fd087250748c68202805b461c1a980c30e024e8419c802d0a5242d43198eff1fb63f9427e827513b20b3c43a90bf1d6a07fc0fd810104462b9410f830d02a5046691e8395062e0c3421e40c3a30e0d4c08c8ffb005a461c1a9804d018618cc08c8f0306724e041e48eb905a209a417c87bb0f1e1fdc237842f05fa087c11192411ff911be8348d091b4910be280842e823318cc061918706a600b408c80d31e12360427d918706a609a432b8839225e0f2427b41198c6642d4061802d0177313419c82d1219a1eec02b811909f611dc13884c10c0211642a8841501760bf40da86e08233313416888c31e1e046417e846e8233088413e811888ef13ec1688271219a2fea1e4c69100ae10543018317061a10f4146821d058a02f42428477084e0f241f1402d8672015c8c3831d039a00b436443d98a024f12061c33907b214a4061443d87820c52217d38708ea369a069d36b201901de27d918706a6015c134827110d211642608551087a10dc300807722e2034c20a40c387b2461c1a9804d067242d4319827501863fec198c67d1d7e405c8068d811e1213e436b813f15c9030e1988eb90c660f6462690b504ea461c1a9804d0672015c7ff8f031af640047fc81e90e82140409f877f10721e3c3de83f5178e030c149874e86633134134886907b20ce41988551085e1302198d0b507b20ce402b9187099210541108601087a0cc421d44c9989a091c45e82fd087211641388f0f08df125c786443986a6015c21b807722e2034a1ecc31d24e21b221a9c057090e0a5c03b89e8853b13bc1f1429b9e5a09a20cac5ef0e0a15fa074c057087a10e42ca85770b8603a20c6c4fb279d01de05e80770439057e0ca83d9031903ae07485768177015c06080bb02be10da074c0570bc212148fa40c98bba179c29180c881ab035403986470e01035632380d481bb13f41a9925881ab3e2c14d80dd01aa38f434d8f2e81ab037426480eb1f023e5c7c480dd1c7a0a7438080d51aca03a436c8f8c81d335940f18e3d050615fc14786eb1baa03a423c846f272d037614d87010b4a1674206802b1e66012c06e459d8b4a3e24797828f1baa16747c744818902015c1b6828f0f591696380829b12f216947cb855901ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4bec8bc8007227d018e00e808300c634ec0bc83691c4a13ec1c681531ca9018e0bc838d06d2018c7838f051a9a1a9c784406389f60484031900501223602090c15103e1020e00e80830242397480b81e11fe504860908e591ca24e6c72f412189f224cc09041899fe21b9480e4121856e09a441c84f68107020c72e812100420a3c0bdc0411bdd048680880ff8c46405a041c0831d1e048417c87f701fe3892090ce8f003a02dc30080210b660d1400b812082df3a3c20280fe824316d42a985a9024103fe07983e50b6a03fc0fd40b782ca11da041c01d01a609a41a280211072005c020843080ff132400280070dc5007603f8e4f00fe007423f80831ca209cc2c292ce810711fc5fc83b8803b0e0c00e817b034500761c1807f028202dc0418e53016e389400e82fd1d1e00fc1c1816f051e005c318800d05ae180a0b7c5b50aa63974090c4fd059e091c1688657042e080c85f87b7219a14ec0ff8121023e130434f9263020216043f1886d09c905067478020810706241fd828f09c501fe0418fdb010601fc0a0869502de065e30182430d2a180c18f82210cca0ed4373416f8d2a0c7c19c82870442087c07b8a2721fe0a5401590330cca1b9c1a681eb216619ac1a8816f278d0506041807f02820c74033821f0446065c7f38fd91fc615640f34197843e088c1478fe71bc23f7c9d38421250d05060a08fe71fca3f641a48efe828318bc147923d1fca3bfc7f18de109fa01040cb84df1d69020e03f808308fe17542c7408381060d0403f847f0cb6011c2e985850055020e03f86b7009211fc32d407f80fe3f6c03f81bd0106050418f805f032a14220a0c07f1fb601fc9d081fd02823bfa0fec0f3063a08849fc821f053e088c1cd82d902ff0b8c21081fc82830d4c86a84db02fd020e03f8279010601fc9d0835308a2050419c42799fb606f67f38fe108263f62041c07f1fca3f9c9d08247114e00847f089d71fba3f7c3a08651013a06f203fc07f02f2020c0d1c3f907f609e42e289bb053a019c293407f8706020c03f893301fb1754010407f81fa24cc03f81a3004101fe49980b704d20db400e82fd067a3c04024846500fe3c3a19ec4fd0ba20e2207ec33d0816421407e905e8817194c0f09062867b011c024804100563dac6518e028347011c024802b0ba63da4651408382f6020a0bcc695063e178c143822123fe05e492b833d08160b6a0bdc1e307f20e0c333817a816f03cc38140838706020c0d1828f016e40047fd82751fee3fe47ff83950e8219d45e940b787060a3c06980b709060db4344448381a637340c48f051e0e0c9c13290871a9902de0878189003a0bf401080411be237ac05b8dee856303cc18e82b0889f1a6c7a443dd9f2e0f747c442ab9f1201247c48f9709463e2a0d9c62f01f201642b888871702120c081844f0556077c1dd81b28a4713ec92c44f79fde3fcc3768fe889df37a43128df089d7011c024804100562f2c6f144cb808e3d32264c0050db50ff6134877107f912fe2f68268893f154c719448b8aa6022a242c091004111ee231860888df01040a8443d85da407a21ccff304d221a400b856a812309a441c878f012110c66f586ed1bdd10be80f8625202102461178403005300a40488c1c885713d4053441d9cae1ca472f4415808212fa1fec769051e022a04dc09b02350fc6201822f08610f762318b3e8563088409b865902b6177c2a482b087b3111416443c986ce3f621d2c0b30ba217321a9c1231bc10d062ac862d09950b5602082d48663189470743138c4a188c6d742d5818a169a13cc07307f60fe427993e6803b0074110426183c23f82118c0171bc504b60208de4818704b406140d3989a034a06cc42b07c5020606c8080842f1b4c45e824683e3401428d8d8083cf17e475a41ab8ac6432c8f5418d88c2233a06ec045117d00b606e802d031a4d040d78f8b1ff63fa4986804b0c85063606e802d01ee0634015937f1fb6187c7f4418d805a03dc06e812d1e9a05140bec043051e37920a2d381004103760168145035e4d04499818d01e603dc015838302fa157406e418d805a05140d793411266002407b802b06e23fd20b3c0d51f61051601680f7028a059c015818d20664e8c0d5418d828a3f640b3c1e702ce18b42ac802d01ee05140d5802a82cf079c0a2802d01ee15ec0798f4b0aba07c486e82fd05aa0c7c2948f0109f606344d9816717fd07c60a28933005a16cc01681452665079e01681451fea03dc00481b58056012c2ad85f70bfd06ae0258640834f15642ff4145851e05120bfc8751fc905160a2817f005a04b4380827513b203dc09681a7269215746f093c71d6a162c0cc82171fca3f8c9dd8287063e43fc34a82430a9e1a144eb82db26aa2c4a0a2c02d025a05fc14781a70e0203cc0d5855d028a0c7c10f8223036a37a40f38f06836b16cc193812b1b9905160d381ab01e61bd40a241ab8b664c6a0bfc02d025a03cc0bf41a78c52034a0bfcfe720323c3c62685b2828b3f9480b8f0d0c5216ca096c29721ba0704243862f181605fc669812c81ff088c9f540e99fca0f6c7f040dd9e02162c7f940c386a6461a05bc4fd08e900c62df8144805b00b49a080311ff606bc7f48607035e17647f44031805a4d040d78031005603a401681af006200ac9a080c306724df47f78ff31fea) (ReplayFast.packedGroup 6 0x8047c384a91de6017c7ca85011f12058c15b406380c6007471e4063803a3e2c031801d1f29018e03b801d00c601fc0b185c71f1101fe00e8f8680fb1564392406380c601dc03e801d0d8a18bc02c801d0b2e3e1a03ec07f00fa02a403b801d0562424477189391df101fe03b801d066a01fc0158f330982219442583dd1f0d01fe0318077003a18bc14784d700fe3e1a03ec07700c6007403e809b0026026407e80f3063a508c54182210786046a04cc013003a05e4081809901e60c74110811b858604da081c01d0d89026e03b807d013503f677a8ef90dca3bda04dc01d0d8a0ac404ccef51dc61bd477c407d80ee01f4009801d1f0e1b141a2407d80ee043c294801d066a018c03e802b1e6615ec0db8b6d03ae0ef41df8317013101f600e86c5051e168203bc063003a11fc0b180fd003a3e5400e806300ee03dc651847f02c6036a03bc06306da00741588ef308fe00ac0238f3313c5018e03b801d80fa018c01a801d09523892031c035003a03ec039806301362f5472781e90206328c139410380e61da4727409b80c6103401a801d00e6393c9678bf90a61018e01a8e5100c600d400e81031a26026c13488391cba1acc72c4103806a394400e8035051e134424f8035003a3a3c298809b80e6393a04cc295079500d600e8201003a00d425481450d2e03ec4db809903e211ec7804099806a007434b89b7028a03ec04c809b09ea1404592825d1fe6407c2a8804908c6108c423888109b64fb4808901b08363b0a04dc099006a007434b89b7028a0adc7f9824704d2141484c87b7168e040c7f580a91af23adc3b4813f0135040e2018d790a2e08d41d38ff0813300d400e8697136e17da031c01d00bf1a5c4db4035803a051402f8099023600d4499810309ea0adc0314103863a2c8c12e818517d100d602f8f0900be051400e809902363c7c08184f504ba154478080490069046e2b8825d09523c2427a817310720a6a081c2a702e5026600e910f00be026427a8be91e12017c00e910f013213d45f48ee50d423c3a04cc01d028a017c04c84a91e11026634b80fb02e620c441c90bf05360c741d0852080fb080400e405f803a08040a2801d0d2e03ec02f807d1fe624cc23d407d80be051400e807d0ae2097480b842b202101f600e807d09ea09742a8805f1eae0a3c6f784491d8501f60a2805f202e01f47ab405f828a017c280868d056d017e0bf805f028a140400e8fef1fea3adc23486c107de20dc45c87bb013213ac08d813f1af1017e0a2810f003a01cc081850100be0e14806405fa0fa017c22d8f7682ff05140bf856d1fdd05fe0a28501021e00740c4817f008e010414780a71ba50626039810282ff051400e828f0a0205fc25980a71ef105fe280817f06621cd20bfc4150e3a11ca0a2c145003a103403993a300e610341e44145803a051434b8073136e3f620a2c145003a01cc130416f80e6071c77f4145828a007403984a91dfd05160a2801d00e608047f24145803a01cc7ec86c3021e01cc0a281038ae201640d489f7086e2364081414580e64e842274121a6ba02ca031cff5070a3fba02fc83b0d81007600e806300be394c009812126fe0242090c013058e1d7c25d82f88123028c7f4405f80c6007402f80911ca60fb40cb875f1af612147fb409180c6394c00e8063012204843af8d7b1fd23fe423680a3002e37920a0c75f004104863af8f0326420be418e87f707ca087c1ca8d288123007403180910ebe3ffc1818fe881230074031805f0c5e05e43af90011ffe3ff47fc81e905f220e425d8b47051e016422c83950b19020e2af81f480bf018c729801d00c6020c02f8f030756024202fc0f702420c7c11481d105c61bbc7fd8469063e4e046bd8ff90282017c75c87911fed05067fe87730b9504867fd8fff0ada3fe2048c09108d23fea048d3811af614f47fb408380c6132c0a24063803a018c09080a901061a5418f8287236a088410f8603052a09043108665282242cc27a866b0a9e0de42c84083810605bc5fc8091028105be04185f702dd020e009828f0c5e0b1c0418bd50311020e3178013058e0a3c2458083034504860318013015200740908695063e0a1c8da8221053e0ea41cd86e721660b6c35a83e8824305fc72e817f0242493c1a5417f824224cc0b7c2f90ede050601580f7091104860908695063e0e341438221043e0a7c111839b02fe0b6a090c1211d1e004c0b7826910d2050401f90e10ad616cc716418984d214c401f85530b2638e2090c0d300260b1c1fe4091897e39dc37a8e7880c700741f68063024206241b48197012234ec7288e251cbe3954201855925e1065e34a8196812317dc1b483671af23c047f584fb0122146a0c4c01d00c604840c48bf91ca239741ea8e5e8313007403181210bee062434886030eaa07847878f0d0dca3c020f0c4fb0e1a008421c85d2831317dc0c48ff3099a407a0c4c1890b8e0d140f0823083e34e2c78041e189f21c340f041e78a223fca0f0c0410b610486513817902422f5472e8e5b09f2176c70d412182420a3c31780b7034600fc2cb817a834701fc78681a31bdd0486317828f024213bc0a881a3863a087c11181a2837b3af43128ec4834701043b4807f0fea4a1c80841798d2226da0a8cf0f0c4a3c1a090c62f09f6020c020884909dd020e27d800510d6)) (q (ReplayFast.packedGroup 6 0xdc40f082bf1c35021601b800b0bee0064042833d041a156426687251cb5021601b85f7082e3c2c08d8f0e806f002c0288fe90bee016c00c80911ca617f424d930c8017014400c8037000212f493f8223001607cc26481e70a61002e0f9800b26fe3ae46f290011fd23d349908199064604342af8449010a1f4413e8e5308b245d40b6403780a200dc7f48ff51d6e3fc426f80b503e6131c7a540b5806e03dc05a8d790c6607c42fb81c8816b00dc7f88ff5016a02cc24c8fec816b03dc75b80511fd200640f882591e0213ec05a879505c60c1c1e8859e806f014400c8037017604a474f82b106e104a62fb81f50ab21c946f6900f0be23d5205dd37f017500de00c815d025204ec76282b1006e0afc2668e1a827704a42fb84931bda01f46f8412980a23794800804509663fe205ac4df016a4c4a087c8db04923f3a040c01907320df4040408f85a60d7446d91df1f9d020687990f707d5014600c83e90302042c17184db00a201cc0478fe280a3020400c83e900a20bfc1f340518d2e014433040df81be3fc2028c5f70032042c171869701f60fa426d8181010201445eb810f1fe2028c72d410f8bee0b4444986a9083a11ec06fcff501063fb2034c10f1bd9014607d869700320fa4273818101be095c2fb810b05de02040948051042201a416b87c9044609340f5835f04cd01a634b801907d2139c274810b025205ac03481ed077e056433f875104b206445ae866e81bf17dc00c810b05c60fa426d81810102014403982ad02760d540a181d701be37b47608f0b1b06011425240df821e01140b780df07bd05be7628d87094a3c3a0acc0730a5605620b5c80107cd05661df92bd030e09720a1c6970252006408582ef04da0a140f5413b8d2e04a400c810b05de09b40f58137849a0af2055c307015504a617992b4821f37c40418de8811f3f9c0418fde8103020400c810b05c60fa426d81811eaa3d640418f508103020400c81811d82020400c83e90302042c17184db00a2043a040c08f00320fa426d810b05c6020c75e801907d2136c08582e3010601440408de881071ca43128082821f02046f6408f8032042c17183e909b6023c0288df0811f0204762408387620b3a040c2ab064501ee31681c880d309dc8e4820a80a30054613801502160bbc17980fb07d201448528143221e01a407d8319027614540b54069851e01cc02885f7002a042c17982ef028603ec85282e30d2e0fa426d818100f601a40408fe3026e3f92040c5f70102020c15382470f6e426418385010372080c54085670c1a3952041cff3203e40440418e5c80a3005408582e301f60a3c0c08051021e42d4094869701f60fa426d80730bee023c7f1816f026f05647ee4129802a042c17782f30252067a047c5f7026e0206719847b1e9501460288073002a042c17183e909b60a3c0c085f70102023c7ec8eb51e923bfc02584a4811f17dc040808f03920be43d9935125d63c02047cec31d320c1c280808e8103360c6c38d7f27c20b3a028c01502160b8c1f484db051e01cc04080511fb23ad46bb8eff259e1292028c01502160b8c34b80fb07d2136c14785f70102304401f807306920cdc2528050866f35e40518d3a8103005408582ef05e60a3c19b80808697361c24c8d7e826f04dc01043499d6e0b8623d8e1a840f0d841e2836105e6081a136c0fb0d2e0c6c1704081809e0054136808103d50cb674a81591d11099e1338b2282530cb407d83190276145409443418cf6186a034c31b00d2144c0b5d0e508a605aa0a1c1eb04da050a0b0ce6b02c10cde87f83370c61037e39492c101bd0cf602790aa866f18ac18d874b0aad0b861af82e080a33c0402886fa80730044129916b148a209401c433583e645340f8412fa30e034409793c8865f08ac201832e866337c40208e5e86074f546f642eb890e27a40e0817f0ac10b762fd8f00857f0afc74c40f181e2458216bcb3507460cda161c2ed085d079e31082ed03cd0afe12c8e9e856f3ad423f8ebe85633b143168eb685571ebc86142a988f2395a103c3c706ea081a153cf0108f6389214fc08b00410a76787924d1dc90a6e71783071d290a66801862520150a566c386251afd0a1e80e8625201d097e15f827727a60f14933825e84f309b410542738c7e183c39386ef0d7509866f084791c9d090e22284610d3909060258f8880cb1114032423185ba50c416f422983c23c02106c0a31cbd07f62668e5483eb0dc47ac41f3824e19cc7a541f184e6174c72841e183c20b420e3c2fd0456100c89780ed038e184a0f4c26705b1078686680b083bb17249e441d7848e220c84790991fd63f646bc822b07c2100c89780ed0c260bf40e3c4f50c022f820dbc4330d62224c111820d04160b8c13182ea836701140f941a9851e06ca0d1c1e309010536078814c832f01cc279418980e60e02045c08b093d05fe2f781dc82f301cc0d4417381e21b220b1c5651f69051603989f680c303c4030403d80b200f2045c047011504de0258298806b07dc01a401d83ee0072016c02d00c5046e26f887a820738f406dc0db02c600840248f8881fb15448a986f281b70a3c36280da813718bc91f40998a020aa203fc62d08f501de31781ca80c7007471e801d00ee018c1c1870100ee018c1c1801d1f0e289c1554077803a01cc3808073003a) (q (ReplayFast.packedGroup 6 0x3ec98690011ff2379409383d8815b1a540568695022202cc11287f51afe351469a931901f2360a042c0d7010a048434a800b0026032c094812d881a04b2094d0a5004201240918e548197002c009840d01961222090c121081a1a540058017025204b607b80f30056012c0d38fe70c2a3c3a094c5ad02470c9c85f810e824313fc20686950016046c00480cb81ee19cc01581a70196404c2228df082370444056c1550b5d021606b808502421a5408d8fdb20023fdc1138123261a012c2af82c908be201c21f82630159048e852935d0221046e07d8517214a048c7ee8eb5044e046a091c0fb05c2046c113847b1ca9046e08880491cae046c72d41218d2a04846bb83f71fb5048600b81211fee35ec75c806926ba0cf47818d090f1e1e243ff889d1062071c630412189fe1a5407d87b902aa35146bf8d83023749043fb85d6810b035c042840d02363fdc6f28ff9044e01140d0411b80260cd4010408581ae002c0428de11aee27643254085881a046c07d930d26423ae47fb8d7b024e021208dc4ff0d2a044431c82b90b5d035e34a800b1422046c091800b02060484094800f801e013c8709183067a035a094c00b1f2e156400582111d5a1c940d28f928247046c090800b1f1a3e1c0918f970016359420181030ab24bc496d90b48247002c081800f216a078496d4121801637547cb85bb1f1d046e08d800b0d2a284208dc00b02363e2c206800b0a8200ac12080208237002c35241138016059a088c53323aa12ba087c2270e3e0dba048c559012100c6319814d039a00c42b484d50986142c0f6817f07c50436174808281f3002c10881a481630b8c05840e1852219fc07082ca81cb188416140d181ea1b7a05dd00b03fa3fda05ac0e5109a433489f8c668053100c41c878f005102c626d8082815703e42b882ff09a502161b2933480d308ac5ad83870a6620ec44f908f038d005600a827880a311140d540378bde123a005c06900a200dc00884bd0016021414780819bc23f9c7a493a70221014603482f70d2200dc008927f0002002c0288081006e01a4008927f0496088c00080f305ee083c25e800b051e09dc9e982490cd64a3c17e84db042a1ffc43480b105390206008820f04c6088c9e68ff90ebe3fdc986828f136e37947fd848d0cea22744528272806f002c147806904220bdc3488fcf021e236c01b825f04a22c248ef83bb13e901a6005828f00d2006400580811d823b1415b8eb51d7a06dc0688e1a810301a400c8081001602d405580bb1fce4064068833108d502d603480190102002c7f1900f202a0344181846a815702ac03480190102034c00584df01761c940418499016a1574171886901ee4d2498d810d23c63d5a05dc0d31bd23f7c06881231cad02d604182e3017501a600c808101a602ac0f0811300d2404c80c80b51e1d044e80790151e1602d61db846a80d3020406980b504d221a4055801903c2002c26f924d2636461c08982e300d2020c15440b58032020406980ab00163b047628ebd1d7e06dc0f08e1b016a3a62089c3ed00323f3c08783d104460b648c382fd025a4d1a055c00b051e0144800800b00a237947fc8499091a3d34052c019058d020600589510016191c02880810012289c052812100a2002c04080a508fe02ac7f18fe726924e9c35740ab8102002c5138051014a03dc055828709de10bc98180430dd102ae07980510226029651380090c8e3ae40528de5261a4c847ff804306461314280830701561eec111811f264635ea040c00b0102046c0948ec51d7a191c15b80110c4a126443480b1144e3a64761838b0dea3a7a094c11b0022002c8c3808108fe289c096812904d104b6096858904c104b66f784791cb9046e040800b0c8e0064513811b02433b1415b8ebd1d8618941a2411b801611fc51380190102046c8c38121025310bc14384ef17aa01043748096824300641db80208237002c5138081022610bc1438151060e137c27e91e30f2a21a41a54113944e006408982c7053d044e31781c1090e154411d82230e4a06e4283901a8103002c028808112c6394c047c12d02810206028800b144e3ffc00c8647014a37947fe9001042235ec7fc875f01021264197848d1fee3d3404780991e050346097918712f2068c0ee80d0821b00641ad83d081d718bc17581c113d207542ca840901d502ee7e78223021e07a205ac0572155023e07b918700b226dc3178a27011e481c0c9818b084a15bc0e7823b049a19c2056cc6f1ca502462ae8f4a80fb0bbc127400b80a20064005807d000202147ed93a31fb20dc49a4408580320d6c000407d80fa002c15a8fd880fb01f40288019193a4924247407d810a002c9d18eb51fce01f47f1408580a240049bf80191ff2014424c82f9010a044c7a6408592f2048201bc2f7003212f420f83bd16b2081c584400b8032002c2fb8037010a00040798229003249fc17b869111b64d841a68223000203cc25e8211015a107c04881d925be4d143228ec2815b006493f82f70d22236c9b0834d04de02b400080f3097a094c1cb831b16120e6c1ce81e11e1e13342db4091869a088c00c8211083e07641f483e709b610fc87d8d571dca09ec7ab4085806e17dc00c80851fea3adc7f88fed09be176c3928083111a13ec2ae82e31fe64cbc1e84085806e17dc00c80850146) (ReplayFast.packedGroup 6 0x1ac72d80150076025c725800b00e6393c72e8e5f038a0dac0dd802b0b6a30fc04c8e2481371a5c04d8e51136e396204dc01b002a00ec04b8e4b00e6091c84c908f0136394406880a11cda3a5414d8e2f211214045a3864f042d028601d809b002a025c7258e5101a201cc7278e5d068e389204dc03b002a439421f809700d6396c725800b1cae397c2da81ba812f2c9c031403b812e00ec7254097802a12e40314053a2861cbc387403b80361a5c07d800b0d32040a00ac01b002a392c005810300d6395470d80531cb5005610080630032042c17982e307d2136c0358e5b058201cc0508097063a0c5c11c80150076026a050c01b02c1025e00d80630032042c1f48c0f012d026e00d80630032042c1f48097a562136c171806b1cb60cb404182cf1d0a006c44087a9222a34fc710815326a213d40ce8e2c80d7006c0358e4b0016040c07d851d036234ea035c0fb0d1e018c0d682f7055e507c35d806b116900ee160823d007618f2044c01b06a2239459182e305fa476c38c84aa80d3136c086403d8036126a010c01b0041009e06180628037009c2fb808901c6002c14786c509de089400d8bd5008203c200dc5f701a626dc34b80d30bee07042a8802701c6022400586c5044a06f4147801b0ebe03ac2fc8151050e09ec07240278bee034c0618063019a009a014c4b90059009e01385f701a611fc04b40278bee022431080d30532100c01380e3001608ac36281bd00d203fc9818029085e1f04208931b0fde072c920875f050e13e4348852e805317dc069802701c606f403480ff2606022400586c50456188401e82ed0ebe0a1c2fc92410aa21fd40e0802917a901a6044802701c6034c0348519085d009e01381510bee034c06180630c4203e43af915b050e2f540448403013610bc28083ad16ae03ec0bb84ee8137034c04d85f6804f03e43af85f701a6030c0318bd50112100c07a817709de01040628b570a360b543c5879d09ea088c013821d027a09f4050813481f3022420185f701a6030c031895109de2f54020876b02a2146c16a84f904464bcc21740e782f6397204fc501013d02262fb80e701120a54005862101a611fc362875f01f206f407e8059071605440828625274e13ec4bb865f0ef6403c8f082c2820b11fc3108fe709f625dc32f877b203a478421e40fd81a64c0c07e80ff808e010c5ea867909dd03f6310923d01f2034c07e8bd501e20a3c27740fd83822e9c8c140f980161b1406980130446089c14c89b7230618742a586ad091d03c623c87f500161b143109287095e3af417489930c05039e06985f7011203e43128d7f0c4a002c310915b01ce3af47c7900f1bd203c498187cb088d03c600980f117ae06a207cc089001618847cb8d8722b63b1414382e901ce13bc80984a7082a3d645eb8bd481cf113422883af01ce119a044c0e30bee034c0618063045a0a5201dc7fb0076022457e40e39f8618947dd40df80aa02f2066c951003208fc9c18a45026e09da036c02d1f0101960058f9680bb0174147836d0226361c6f882192025017624a86b701a50096012805d00da01941b6835b1b5a189c134884f0ba235041fc90b508b2233c69c406580ca00941b68073019a369c6ce8dad08fe053c18986491aa10336012805d00db037c012835b036101960058025037e037c1b690811b620194831847f051e03fc10c8e1280cb037c1b6800b004a06fc6d8908106b6189c0d8405d8c4248f2012cec5004a0db46c3402580ca19dc06f802520fe01742e78e1100da0a3c830405da0fe1fd485f80b300ba110c841405da68211fc749804920c1009606f8225004a470432f402580e60db406f8edf20f2369c79382e9044a04fc1eb92410fde1fd43c587b1004a4d4408284db00ba0fa400b8e0c80cb065c06f836d00e6031c23f806520a23b7c83890791b4e175c11292e880cb065c03280c7819a15fc34383cd018d019606f836d08fe019476d90631b3a182c830406581be4d041b686c71be2361c80980651cbd037e00581132682040a036c00b1f2e0db40368d871d8a407472f822505d20124257406da1fe10349a086308097012c313806c81af1564022894e815b13e43168152810b4d8446d407b80923ed2028c04504ca0142029c2270a3d00de01b80d700f602b40428695002e037c317805308a203f421d40df839200fc0f08f0101e6438436640ad810a289c6f18fed0392086401f81f31af203dc870407b806e035c03d8695144e3fa475b80fb0f723fc4174815501be1f2c6bc407b806e01ec042ca271fb101ee01b80d7010a289c0ae8fe91bc63adc7f6826507e601ea042ca270d2a3fa46f18eb71fda3d9c132807b0a2e03e49f68d791fd613d4297407b81c63fc201bc08501ae01ec01b80ad001e0c141b38e5e815b00dc00b800b025a1a5400b80ad0092055485a8d3a815b069c08882251b0d00de20684b7006e002c0568009025900de00990e5230620042cd8109006e115a056c695015a089408d40ad9b0e35fc2dd8d3480f702b406b807b001e439422a8021002e05a49ae92cf0c560ffa03dc01700f603ec98690010197012c0e182c880f701ec206800b009600ac2a090b526b901ee34a8111044a361c03d8d76815b021406b80cb0d2a1034056801321ca460c400859b0212115c01b8341066a088c08840cb881a)))) (q (q (ReplayFast.packedGroup 6 0x4cc69a93191a89010e0fb806300ce405480781bb1bda01447f8813307e203ca004c04300121a5c00d40438382010c0d88e4b1f7619d40e18fc30e52025c15d88a11102183494f81108387039475841b1844e06c472f8997202611a432a41b18d6206c20e0cfbd044e039475f4043823e06a40e08fbb00a23ed409980428383089c095c0e5012e04ac75e41a99bba089c0728dc480870fc46b64035a00a00d4021804d012e42fc08f8067200e400c2c18de68087400c00c8979023e04840f98de704863faa01ad0051caa00d40268019200601a405380a309ea3fac055828f00863d3a01ace5508d2019c8039003006a3ee41418ebb201610b41749009010606a405341a3830e395200ec01d1c9505260d18148837b3f8c0728eb481d301cc0748fe68377047c03141b991b22eb40bc41b780e635dc75a8fe3044a0392035c06b0019000e17d80028363039470d41ad80923fca0d5c03f001906a627a84db0d262aba0d3c28d052607aa0d2c0110241058e0b18e24834701cc2aa8144834323640ed419f878a0dcc1bc9267000506763948110833300fc0b4401b81fa1fdc00d410d86221c1c0b0409181220432006c0190019038e0cc823f0c36038c8eb4199939e31b2000c0190001065e04c8c868007000c1184031800600c200dc0030035064e001838e8247000c09140c98006032203fc00300fd05ae001816a82bf000c0af419180060c520a5c0030295062e0018632830f000c31a418580061a0a0bec0030be505a600190e082c7000c2fa4161800607420aac00302a9054600181508283000c0a0415b80061e020a9c00324b5052600187668267000c4b141318006507a000c003000104a600190a28243000c8c3411f800642d2006c0030019047600182de80bb11fc02e411980163ed201ac08d006904060168fb281f7040408f40f78206070438040f380ce360a072c973012d02ce6408096810b19d411391970c1e14fc37c4071805a3eda021d395016500260338fbe8007002407d8003005a01c402180f3010a05a474c8f0d1e1600ee27c803a810b0bdc04240098c22000c07d802d00e200241e782c1072e010c1ad8fe51d6a13f401d81211fc6136c151400380060d6c7d9804301e63bec07b8f3f02323f0a021c0fb261a010c0948fe880e3039418f8070808703ec08e400381f6010c98681311fd2000c800404b80963fe2098c04301f64c34094c17d0041010e09880f301ee04a40218dd11dca3d440a181691aae0db47a44043825203dc004804303e604cc0b280051d6e3fd46f1886b0aba112492c852313c6394427a8fd91fe631cc31890fe8267010c079800902ca3c02021c129026203cc0218dcd0b0e3c1c13280f909624f1c1b68d4c808704a407b80210086022c0b481af1bc104a600580f7051e00ac1478009025205947fa41298aba101c0944131801603dc07d80090206035496d8f8b1e5e3e447cb855d026219e40b28f88826303540048dd502ca010c7c489b30b45047601e930c823313ec2ae8160821f4ee401040e189f6048206cc17b1c95021e183815280cf019c27680fb02320bd4592868f010e0ce49ad81490e79021e03380fb023a145c12d84ed183e1ee408c82f524a60b8c592852d0d1e01cc4f082750d724d6c30180d907e618c432e82b3010e153c070810303e200dc988844a80cf046427682f50d1e019c59285470d7213c41f1406780ce058c08c82f109da307c59285bd01f6145c039852b02b6043c0988b23026606141f94131823213b4592806702c6307c2de80730a56043c07d87b905ea494c29682cd0262062c1f9411989da307c34786bf04262392033c0fb023a13b460f8b2500e60ce403184e100ce0464087855482c7047428b81a481b303ec8ad84ed01b207e2087c4ed01b2456a023c0470041033e0418fbe803f1364513801e8083016c0208fb502c60fec1fc84f508b227147e14041856a033c7df80411d61033e23f86671df6078c1b68fbd034a3f0c7e0857f09fa19a2020c0731f6e137c09084f527920102055c0ab019d006e00d810e8247006c09141818036124a0bfc01b0cd905c600d817082f7006c0f24177803618ea05bc01b016d05be00d833e82db006c2cb40a38036028a0b5c01b08f505a600d85b282cf006c1cf416580360dc20b0c01b099d056600d837a82ab006c192415380360d8a0a8c01b0361050e00d82188283006c0aa413f80360d1209ec01b0de904ee00d8326826f006c138413580364eca097c01b08e104b600d87248253006c379412780361af2090c01b0cad046e00d8428822b006c168411380360a2a088c01b0c7d043600d87228213006c39041058036194207fc01b03c103f600d82f8807700ec8c740419c96010401040b18032042c05883e881f3006c0e440f5803606e204ac01b012903c600d8366806f006c01b40e585821a5418f8441043e0b6c004897f041d0216066869105820e5c04240e38bde1c3c6364071941a0bdc19d80710441034e16085e50439034611e93ea819b0bdc11f9367239608243408c9b283d031600d811523ed030e00d82468143006c446409b89be043204cd0bf012f006c167406b80360592034c01b04d100ee00d8502802b00540358e5a802b395c00d80150402392c00581030d2e03ec72f81551a76460c0348e1a802b006c72b809b081a) (ReplayFast.packedGroup 6 0xac2af804a800f007c003811f008635dc6c38d7909f215642d7894e8087002c0218fd91fea378c0c586d50055010e005818b002606d2003c00b003e36140b48007007e01547f98177005500f6001802d1f81007e001801f0c0a015c01781691aee314c6bd8033006301a427c883910d2473c1fa93ab098214e424e85ab0b0246c2017c1331b09007e00f802f006204cc6c2840d004635b41138d77000635ec034883902b213e404a83f504fa11646c38d4d027a2e146ab4031834a000c0058d6f1aea35c400c813e805f000c02b800d0059007e0998d7c802b000c00a802d00323adc75c81651d3d005600a803d1d6d005679f800b0055002675c800380ce1a5c00189b7002a00c434b802f02d6002475b81971fe1002600f802f002a00240fb8043025e00aa021c697003e0054004802f03ee0504097833317ea355a013cbf51a89007e0108015001200bc0018049004e010c61f869700ee007a021c015009200c4004800300e601dc01b8f01013e06b2013c027000601dc0f84015804e0052018c0731fce0024018802f00ce3f8c75a82e901061f2c0db403180e63f7c0138e570012000c0788fed01fa01dc4748f508013002400180731f6600c402f8fb48063002401380d8805f009c08180090111009e08f80430016013c0138dd5005e1514256402f8086002c08f80271baa06047c440278086009c07c8050804f047c01381f30086022c02840278086002c08f800300e615140c5869700a6009c0228037006200ba029c1411a69009e021818b00ce013c01382650962360a013c04f04ca010c0c586970306009a028c11f00e6010c00589d900ce3f8c0cb8eb4809f010c0058f8f008601cc7ef811f1bd2019c807812b044a03e40cc8d7e8087047c00480431f024c44033804d80de3efa021c019021600641f480670012136c7dd80091f860b8c067402f9fe63e246bc80871e01009e0a08d448013000c34b8235001206140018009046a0c341008063198a0a5c02a8979004e2ca402180bd0cde00bc25a811f2899010e0048003040212a411a830d00c6331414b8979004e23640bc81750aa20c5c0dc88e503de0b8c111805500ee116405792970166010c2be8f888087049c7c4402780aa1b4405c847d005e0b14a2683c100e9002611a8317000612a410086970342010c0138063198a0a5c02680bf058a00240278d030d1619bc3b187510b82204a026c6970291010e11a830d062e010c11988e4808708d418b8003061a0bcc85781ea801317a42f0857902f1000e0018b23195e04e4004863122b90026033804300a2002c026869700b20024029901f0282361c09980430186229c80985370ef600544cb80a721921b2c0b840538016025a004c00b0d2e000c0ad8caf001201fc029804300b2002c026800316460d4434b901b0282030c1a383db1b06229c78585510a1e2fd400a814d0325014e021805900161a5c00180530186229c04b9011068e143c783801500c2064a04bc0030d2e056c657800900ff043417d4059a01a406480a8053800632bc1718b2306a21a5c041834f09b6154460d4051851e3eec7e180431bba019c7df80b106023ac40cb804c803f05046bc400380ce02a40288697000601fc02c801f01860c3c02982fd015501660338043015201340288697000601fc060923f0c620a3c02c808b80ce1a5c04b814101f242fc01f808b02d2360c0798d7e8183019c05480510d2e000c03f82fd06520d0c06180ab831e0022001c3bb077a0c6418d800280ff01447e180430152013403380511f7e01fc91f8631051e4c44037c099190e3ac202cc1470012065491f831100de030402c80ab0ae207b40ef86dd06b2057a03fc07f0012014419486cf0686187203fc06700a23efc02180a9009a1a5c75881972622005c147833d1f6a01fc00a40a980a2022600580671f7e3eec0588fc280a3019c100830d00a60024028806309c20c5c254869700e602a4301811f0c3a0f4c04480ef0182068498f804f00ae05142df8490818315143184089801217840bc85b90c2e0f9c8ce84b501be0eca027c0bf0182013ca264051801208fc06680e30f91010e0218201046a0bf40398fe71fbe010c004831700a203340588fe280a31a5c0398fe51fce3f847ef804300123e1c031843509c211d446f84f510261544074830906a21ca40c88fe2808701cc7ef8fe11fce3ecc0058f8700863f9422190bf0d2e05046bb805105fa11d412284f51c9e204c007855113b20cac0744051808601cc7d98fe71fca3f8408d91011fbe1d04591835102121ca40338fe2808701cc7d9800b00121a4c26c810d00861bfc0b0831b24ba0ddc3558255033e0642021c69300e63ecc0058f871fce3f847ef8fe308661ca404b80c30282224c85f908f1aee052c17e90c91c9e003c6f093191d690026039800900ce275c7ef8fe11fba3f8c0218fb30016110c7c38eb5217e4bd2021c06700e63f8c7ef82011fca110c06290bf0446010c03181bb1f0e37844ec822f0a8603cc7ec40438f92100490340098012013401ac06903561da2004c035001207dc0dd8043012e42fc028900d1bd64c6475f405183ee06ec1008063012e2204028901120261bc4044841906fe0f6a028c113180e025c45090bf0cea0fc407980511be2378c6f7874108c20412028c67500a209940ce8ff481e7)) (q (ReplayFast.packedGroup 6 0x9c009800303ee00b400e8011000a1814004901f09f211bc8098e5f0286003a013c011002600240088017004e460c099804b09b602840734027800600240fb802d003a00440028605002e00ac017822502861d248088e570daa09ec7a88f07039a03241508079004e264c2a888a306a2103c08e402f802200240278d851afe193469d402b802e00ac6a24027800607dc016801d201e050c6c1401b9e1a3c2c95d8e988027000c00281f7005a0074004869503a6041c0098115028243346c18d4526263532009c00303ee00b40028107021a0dda002c003001207dc016801d000a3aec08a90cd00261a543489009200e4aec07280110cc613fa009c003000a07dc016801d002e379c03484791caa05046be8133004d001600280030d2a004a002c00303ee00b400e8227002e03f43fb80051b8a4a1c75e4005800607dc016801d002e089c05982e302264404034800905d2001480f8def203611e4348815102a604c422e8e5d1b0a0d44393818b005e0242002c00303ee00b400e8017044e02cc17482e301fa1fdc004803b0022006c0028ded250e403a002c00303ee00b400e805d02264404002836d02a205543a08d808037000c00b81f7005a0074004803b0022089c05982e900360084348804d008a3fc201dc00300d207dc016801d07da03e40b7801b007e001c300859303e1001600181f7005a00740048017000a004401b803b003603e4300803f02fe001c0f8816d01cd00ee00181f7005a00740048005006e004400b8de71d764024028803b200d014634886030c5e009a021c0450725001607e847f002e010c002404d8006005c0fb802d003a379c0d48ded06da054469a4027800600240fb802d003a048c01080451fd5006e001801383ee00b400d801c8013000c004804d1ca640040138d7b0026062c0998f4d01963fa2026c003002e023a013c00303ee00b400e822502a2014200bc003002e07dc016801d023e394c09785851e99005e013800303ee00b400e804d044a1b1c00880170146008401f828f02d235e2026c6c70022005c019804d004e028c02c828f1d6d009e00181f7005a00743638011002e009c09f80ff00b600dc02a405b823e397202ac00303ee00b400e805b0d2a074c0a08162809b000c0fb802d003a1b1c0088017004e04fc80f803701fe00f2013c0030d8e00440fb802d003a00cc0138055009a016402f8f0f02b213ec80f8237006e406202fc017076e008202cc00303ee00b400e81130186025407a8021016604bc8809099072209fc04e82e705ca04dc8f4830b102e205440e882306ae04d2026c00300aa0234363801103ee00b400e822709fe2fd402640558006016c0fb802d003a0154113822503450156001802703ee00b400e805b0276039405990bf10fe0b9c17281fb00aa39548038151030d015600181f7005a00743638011012a0a9407a839100d2005c02d8033265a31ec3bc88d51016203c13582890b120212013c0030d8e00440fb802d003a016c7628ebb044e009c0be8e1a804f030c84c80fd0ef604ec43f84cd0d623adc75f862f01da009a028c0e51ff9013600180bb1fd5012e00181f7005a03e400e40498d2207dc0df8049029e26dc25081888093000c3488603009207dc016801d06da012c0a88d788097000c0fb802d003a21ec0124049800607dc016801d004a136c1f483e3002e0fe41fd8459084e13d43188039138a010e9a081f080830b740cd8f08807b07dc78781d3203d00e626d8eb709be3fc400181f7005a00740a891831af100ae00181f7005a00746e281431d79007600e8fba803f000c0c5811f0ac217a42f0857300f1007601c8fb500563ef400f801100d205ec427801d031a047c6ee4039851e000c0158fbd003e00447db931100723f0c758809900d204540ff87bd11860b8c0a982fd092e3f041908efb01c213ec07d4039a6220132015c00300563efc7db8eb101363f0a015c003003e00447db8fc300d200ac7da93a90c5e3f0409e93d70b2500ae0018fb7003e00440bd801d023e16ec6ee401f800600ac23f8fb51f6e007c6ee85bb1f8500ae0018fb7003e37740208fb903ee09d49888fbd0cea0db46b6825b045e25945bd81171f69007e00b81291c9601a414785d11f690046001801f005a3ecc015810f002100ae001802b007200f47ed8fe71d6a15640968fe3008600fc0b481511aed010e0018fdb00563f9c00b8204807b007c7c340398006007c080402b8006007c01680111f65007e00f8fd90056047c0788e4e8057000c00f8fd91fb6006403481651e9225e41d28e4e803f02947a4895102ba0202008c0111aee002c7c3822502a206f2008cfd900d200440998e4e80232fd423c8de0801f013c025804f0056004400780490086007c7da8565031600e40bb8f448057000c021802d1f66000c027801f008600b47da8049031600ac2ad81670079013e021804f000600b46b6404f8092010c00f804f1f6a003408f80551a6635542ad81b31ae5013e024801f1aee013c02884b91b52437418e8d4f0a1a36aa027cd8500a24e740278173063a28346ad405189723652027c4dd1a9901260018043009235ea025c003005a004402540498006004c0248fb7009701f411e80d121be1fec0d380d30435012600180708087000c00f800b000e35ec7c58fe9001e40046f2818b002a) (q (ReplayFast.packedGroup 4 0x4b47c9400d8006002c00c80011c963efc0068979007e015c7a186a3002900260018028800b000c00481f7005a0074002800f06da004c0f1847f035e012406380690d2a009c23c81411a75004e001800903ee00b400e8005001e00941b68013008635e40a18fec8027000c0fb802d003a001400780250012005c6e28de30ab204b40248dec801f000c00281f7005a007400480170022003c009803703a6006c6f88de31bd64e7c6e6401b800607dc016801d0012004c01b800503a6003c008801b005600e40708f008057002400b850d0081006e00181f7005a00740048013006e1b0c0078011000a00f47fa901909f60372009c00f0022002400b801309f2006c6f882811bc5006e0048011002613e400b801b2026035c7f6401b800600440fb802d003a050c07c800703e1004e0048017203e37bc80885bb1fe5003e00181f7005a00740088009002e003c513862f247a045407c80b7219a00fc00d816d02d203ac073400f8006004400281f7005a007400b800f1bd6004c80b900d020e050c6c04013800600240fb802d003a33f400b8deb000a1814019900d028600c2007c00303ee00b400e8011000a18140048017002637146f880271bde13e42cc8de91b72026c00781511bd9009e001801703ee00b400e80050d2a041c02940138022) (ReplayFast.packedGroup 3 0xc000800500d63e2a000c0010012004401a8003001200443028005005a01b4081870100463e5c01b8f95015a001a004c003000a0fb4035806d0206003c2d1811f1f1215f41c9806480030004002806b1f1900060048001000a036c005800d00f60082006c001000a036c0058019008e0b1c79f4001801a003c00580190002392c7df812500223ac426f801302420462009c00f0032002c23080b50eda3cfc12c8efa801f001406a400d80060014006806d02063e449a08ead00223e5c01b8f95000e13e40078f8924523104049886308b23cbc3db801f02ae3bca007c0051d5a03dc317923d0aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35660 : (runProg 6 (evenMask 217) (s35660,get4 s35660 0) p35660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h85 h89 h98 h100 h114 h115 h118 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35660 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R (R (R Z7672 u21 21) u85 85) u125 125),(R u1 Z13 1)⟩,⟨Z920,(R Z4575 u100 100),Z920,Z920⟩,⟨Z1827,Z5743,Z1827,Z1827⟩,⟨(R u113 Z2515 113),Z7013,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z294,Z3760,(R (R Z7848 u118 118) u125 125),Z294⟩,⟨Z1155,Z4763,Z1155,Z1155⟩,⟨Z2016,(R (R Z6124 u21 21) u85 85),Z2016,Z2016⟩,⟨Z2885,Z7156,Z2885,Z2885⟩⟩,⟨⟨Z475,Z3987,Z475,Z475⟩,⟨Z1369,Z5061,Z1369,Z1369⟩,⟨Z2209,(R (R Z6481 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3081,(R (R Z7335 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z658,Z4241,Z658,Z658⟩,⟨(R u96 Z1559 96),(R Z5373 u100 100),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R Z7489 u21 21) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3613,Z7769,Z160⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4643,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1896,Z5809,Z1896,Z1896⟩,⟨Z2681,(R Z7051 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R Z321 u3 3),Z3810,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1200 u85 85),Z4808,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6224 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,(R Z7193 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4053,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1402 89),Z5132,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2235,Z6620,Z2235,Z2235⟩,⟨(R Z3127 u57 57),Z7374,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z694,Z4319,Z694,Z694⟩,⟨(R u96 Z1603 96),Z5439,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z6864 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,Z7539,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3656,Z7791,(R u1 Z195 1)⟩,⟨Z1021,Z4709,Z1021,Z1021⟩,⟨Z1927,Z5870,Z1927,Z1927⟩,⟨(R Z2757 u50 50),Z7088,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z352 u67 67),Z3854,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1241 96),Z4909,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6316,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2998 u114 114),(R (R (R Z7235 u21 21) u74 74) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z568,Z4107,Z568,Z568⟩,⟨(R u96 Z1445 96),Z5184,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z6747 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,Z7415,Z3222,Z3222⟩⟩,⟨⟨Z742,(R Z4383 u100 100),Z742,Z742⟩,⟨(R u96 Z1646 96),Z5483,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6899,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,(R (R Z7576 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z262,Z3697,(R Z7816 u125 125),Z262⟩,⟨Z1041,(R Z4741 u100 100),Z1041,Z1041⟩,⟨Z1989,Z6044,Z1989,Z1989⟩,⟨Z2823,Z7137,Z2823,Z2823⟩⟩,⟨⟨Z389,Z3871,Z389,Z389⟩,⟨(R u89 (R Z1306 u81 81) 89),Z4957,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R Z2157 u34 34),(R (R Z6460 u21 21) u85 85),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3038,(R Z7279 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z621,Z4165,Z621,Z621⟩,⟨(R (R Z1516 u85 85) u125 125),Z5264,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2317,Z6791,Z2317,Z2317⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7458,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z4465,Z777,Z777⟩,⟨(R u98 Z1756 98),Z5582,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2474 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R (R Z7656 u21 21) u85 85),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R Z7676 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R (R Z931 u81 81) u114 114),(R Z4587 u100 100),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1843,Z5749,Z1843,Z1843⟩,⟨Z2646,Z7018,Z2646,Z2646⟩⟩,⟨⟨Z298,Z3764,Z298,Z298⟩,⟨(R Z1172 u21 21),Z4775,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2020,(R Z6173 u74 74),Z2020,Z2020⟩,⟨Z2891,(R Z7162 u125 125),Z2891,Z2891⟩⟩,⟨⟨(R Z482 u9 9),(R Z4011 u100 100),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1382 u25 25),Z5067,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2218,(R (R Z6488 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3092,(R (R Z7339 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z664,Z4255,Z664,Z664⟩,⟨(R u32 Z1573 32),Z5415,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z6848,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,(R (R Z7504 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3617,Z7774,(R (R Z164 u2 2) u3 3)⟩,⟨Z995,Z4661,Z995,Z995⟩,⟨Z1901,Z5816,Z1901,Z1901⟩,⟨(R u49 Z2692 49),Z7064,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z329,Z3821,Z329,Z329⟩,⟨(R u32 Z1209 32),(R Z4816 u100 100),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7200 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4065,Z545,Z545⟩,⟨Z1411,Z5143,Z1411,Z1411⟩,⟨Z2239,(R Z6680 u118 118),Z2239,Z2239⟩,⟨Z3163,(R Z7389 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z706,Z4335,Z706,Z706⟩,⟨(R u96 Z1607 96),Z5459,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z6870,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3412,Z7548,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3663,(R Z7798 u118 118),(R u1 Z207 1)⟩,⟨Z1025,Z4717,Z1025,Z1025⟩,⟨(R Z1950 u34 34),Z5956,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2795,(R Z7094 u125 125),Z2795,Z2795⟩⟩,⟨⟨Z357,Z3858,Z357,Z357⟩,⟨(R u96 Z1247 96),Z4913,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2115,Z6344,Z2115,Z2115⟩,⟨Z3009,(R Z7258 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z587,Z4115,Z587,Z587⟩,⟨(R u96 Z1452 96),Z5208,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z6764,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R (R Z7425 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z748,Z4405,Z748,Z748⟩,⟨(R u96 Z1650 96),Z5499,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z6915 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,Z7605,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3704,Z7821,(R Z269 u2 2)⟩,⟨(R Z1117 u21 21),Z4746,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1996,Z6066,Z1996,Z1996⟩,⟨(R Z2834 u115 115),Z7142,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z401,Z3877,Z401,Z401⟩,⟨Z1327,(R Z4969 u100 100),Z1327,Z1327⟩,⟨(R u98 Z2167 98),(R (R Z6465 u21 21) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3049 u115 115),Z7300,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z634,Z4181,Z634,Z634⟩,⟨(R u32 Z1530 32),Z5277,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,Z6802,Z2328,Z2328⟩,⟨Z3317,Z7464,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4493,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),Z5624,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114)⟩,⟨(R u112 Z2478 112),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3465,(R (R Z7660 u21 21) u85 85),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3542,(R (R (R Z7680 u21 21) u85 85) u118 118),(R u65 Z64 65)⟩,⟨Z936,Z4609,Z936,Z936⟩,⟨Z1875,(R Z5760 u100 100),Z1875,Z1875⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7035 u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z304,Z3771,Z304,Z304⟩,⟨Z1184,Z4799,Z1184,Z1184⟩,⟨Z2024,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2024,Z2024⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7170,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z518,Z4035,Z518,Z518⟩,⟨(R u89 Z1390 89),Z5094,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2226,Z6570,Z2226,Z2226⟩,⟨Z3103,Z7362,Z3103,Z3103⟩⟩,⟨⟨Z668,Z4289,Z668,Z668⟩,⟨(R u32 Z1577 32),Z5431,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6852,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3359,(R (R Z7508 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z181,Z3642,Z7779,Z181⟩,⟨Z1010,Z4685,Z1010,Z1010⟩,⟨Z1912,Z5849,Z1912,Z1912⟩,⟨(R (R (R Z2731 u85 85) u118 118) u125 125),Z7068,(R (R (R Z2731 u85 85) u118 118) u125 125),(R (R (R Z2731 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,⟨(R u32 Z1218 32),Z4868,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6284,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2982,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z557,Z4073,Z557,Z557⟩,⟨(R u32 Z1420 32),Z5147,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z6717,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,Z7402,Z3181,Z3181⟩⟩,⟨⟨Z721,Z4351,Z721,Z721⟩,⟨(R u32 Z1631 32),(R Z5464 u100 100),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),(R Z6883 u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3418,(R Z7563 u125 125),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3670,(R Z7802 u125 125),(R u65 Z225 65)⟩,⟨Z1030,Z4725,Z1030,Z1030⟩,⟨(R u98 Z1957 98),(R (R Z5982 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2808 u51 51),(R (R Z7110 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z377,Z3862,Z377,Z377⟩,⟨(R u89 Z1284 89),Z4920,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2130 u97 97),(R (R Z6355 u21 21) u85 85),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7264 u74 74) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z600,Z4123,Z600,Z600⟩,⟨Z1466,Z5214,Z1466,Z1466⟩,⟨Z2295,(R Z6778 u125 125),Z2295,Z2295⟩,⟨(R Z3260 u125 125),(R (R (R Z7429 u21 21) u85 85) u118 118),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z763,Z4419,Z763,Z763⟩,⟨(R u96 Z1654 96),Z5503,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3446,Z7612,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z276,Z3716,(R (R Z7826 u118 118) u125 125),Z276⟩,⟨(R Z1142 u85 85),Z4754,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2002,(R Z6082 u118 118),Z2002,Z2002⟩,⟨(R Z2839 u115 115),Z7146,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1337 89),Z5031,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u98 Z2179 98),(R (R Z6472 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3054,(R Z7306 u125 125),Z3054,Z3054⟩⟩,⟨⟨(R Z644 u9 9),Z4195,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1535 32),Z5304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,Z6811,Z2339,Z2339⟩,⟨Z3322,Z7472,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4511,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z5671 u100 100),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2482 112),(R (R (R Z6981 u21 21) u85 85) u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3491,(R (R Z7664 u21 21) u85 85),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3575,(R (R (R Z7684 u21 21) u85 85) u125 125),(R u98 (R u65 Z71 65) 98)⟩,⟨Z967,Z4625,Z967,Z967⟩,⟨Z1887,(R Z5784 u100 100),Z1887,Z1887⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7040 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z314,Z3794,Z314,Z314⟩,⟨(R Z1195 u85 85),(R Z4803 u100 100),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2030,(R Z6207 u74 74),Z2030,Z2030⟩,⟨Z2946,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4043,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1398 89),Z5104,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2230,Z6586,Z2230,Z2230⟩,⟨Z3109,Z7370,Z3109,Z3109⟩⟩,⟨⟨Z676,Z4303,Z676,Z676⟩,⟨(R u96 Z1599 96),Z5435,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z6860,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,Z7531,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3649,Z7784,(R (R Z190 u67 67) u100 100)⟩,⟨Z1016,Z4697,Z1016,Z1016⟩,⟨(R Z1920 u97 97),Z5863,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2750,Z7080,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u67 67),Z3847,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1232 96),Z4889,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R (R Z6302 u21 21) u85 85),Z2084,Z2084⟩,⟨(R Z2993 u114 114),(R (R (R Z7231 u21 21) u74 74) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4093,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1431 32),Z5178,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z6730 u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3206 u118 118) u125 125),Z7408,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z736,Z4359,Z736,Z736⟩,⟨(R u32 Z1642 32),(R Z5470 u100 100),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3425,(R (R Z7572 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3680,Z7806,(R u65 Z238 65)⟩,⟨Z1037,Z4734,Z1037,Z1037⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨Z2815,(R (R Z7114 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z382,Z3867,Z382,Z382⟩,⟨(R u89 (R Z1301 u81 81) 89),Z4938,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2135 u97 97),(R (R Z6403 u21 21) u85 85),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3031,(R Z7269 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z616,Z4141,Z616,Z616⟩,⟨(R (R Z1488 u21 21) u25 25),Z5253,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2312,Z6784,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7433 u21 21) u85 85) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z772,Z4449,Z772,Z772⟩,⟨(R u96 Z1658 96),Z5508,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),Z6955,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3454,(R (R Z7652 u21 21) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z288,Z3735,(R Z7831 u125 125),Z288⟩,⟨(R (R Z1146 u85 85) u118 118),(R Z4758 u100 100),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2009,(R Z6104 u74 74),Z2009,Z2009⟩,⟨Z2865,(R Z7151 u125 125),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z450 65),Z3973,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1348,Z5048,Z1348,Z1348⟩,⟨Z2203,(R (R Z6477 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3075,(R Z7319 u125 125),Z3075,Z3075⟩⟩,⟨⟨Z651,Z4205,Z651,Z651⟩,⟨(R u96 Z1549 96),Z5314,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2345 u125 125),(R (R Z6821 u21 21) u85 85),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3327,(R Z7485 u125 125),Z3327,Z3327⟩⟩,⟨⟨Z894,Z4539,Z894,Z894⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R Z5712 u100 100),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R u112 Z2487 112),(R Z7004 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,(R (R (R Z7668 u21 21) u85 85) u118 118),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3508,(R (R (R Z7673 u21 21) u85 85) u118 118),(R u1 Z14 1)⟩,⟨Z923,(R Z4577 u100 100),Z923,Z923⟩,⟨Z1828,Z5744,Z1828,Z1828⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7014,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨Z295,Z3761,(R Z7850 u125 125),Z295⟩,⟨Z1167,Z4767,Z1167,Z1167⟩,⟨Z2017,Z6134,Z2017,Z2017⟩,⟨(R Z2887 u118 118),(R Z7157 u125 125),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z478,Z3991,Z478,Z478⟩,⟨Z1377,Z5062,Z1377,Z1377⟩,⟨Z2212,(R (R Z6484 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3082,(R (R Z7336 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z659,Z4247,Z659,Z659⟩,⟨(R u96 Z1560 96),(R Z5381 u100 100),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7493,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3614,Z7770,Z161⟩,⟨Z989,Z4645,Z989,Z989⟩,⟨Z1897,Z5811,Z1897,Z1897⟩,⟨(R u49 Z2682 49),Z7054,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3813,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1201,Z4809,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z6236,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7194 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z539,Z4057,Z539,Z539⟩,⟨Z1403,Z5133,Z1403,Z1403⟩,⟨Z2236,(R Z6636 u118 118),Z2236,Z2236⟩,⟨(R Z3130 u57 57),(R Z7376 u125 125),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z695,Z4327,Z695,Z695⟩,⟨(R u96 Z1604 96),Z5440,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z6865,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,Z7540,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3658,Z7792,(R u1 Z199 1)⟩,⟨Z1022,Z4711,Z1022,Z1022⟩,⟨Z1932,Z5871,Z1932,Z1932⟩,⟨Z2758,Z7089,Z2758,Z2758⟩⟩,⟨⟨Z353,Z3855,Z353,Z353⟩,⟨(R u96 Z1242 96),Z4910,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z6320,Z2110,Z2110⟩,⟨Z2999,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z569,Z4109,Z569,Z569⟩,⟨(R u96 Z1446 96),Z5185,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z6749 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3229,Z7416,Z3229,Z3229⟩⟩,⟨⟨Z745,Z4387,Z745,Z745⟩,⟨(R u96 Z1647 96),Z5490,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z6904 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R (R (R Z7577 u21 21) u85 85) u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z263,Z3699,(R Z7817 u125 125),Z263⟩,⟨Z1095,Z4742,Z1095,Z1095⟩,⟨Z1990,(R (R Z6053 u21 21) u85 85),Z1990,Z1990⟩,⟨Z2827,Z7139,Z2827,Z2827⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨Z1307,Z4959,Z1307,Z1307⟩,⟨(R Z2158 u34 34),(R (R Z6461 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3044,Z7293,Z3044,Z3044⟩⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,⟨Z1519,Z5265,Z1519,Z1519⟩,⟨Z2318,(R Z6792 u125 125),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7459,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4469,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),Z5583,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114)⟩,⟨(R u112 Z2475 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,(R (R Z7657 u21 21) u85 85),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R (R (R Z7677 u21 21) u85 85) u125 125),(R u65 Z28 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4601,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1844 u34 34),(R Z5757 u100 100),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2647,Z7020,Z2647,Z2647⟩⟩,⟨⟨Z299,Z3765,Z299,Z299⟩,⟨(R Z1174 u21 21),Z4779,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2021,(R Z6175 u74 74),Z2021,Z2021⟩,⟨(R Z2892 u118 118),(R Z7164 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4015,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1383 u25 25),Z5071,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2219,(R (R (R Z6489 u21 21) u85 85) u125 125),Z2219,Z2219⟩,⟨Z3099,(R (R Z7340 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨Z665,Z4259,Z665,Z665⟩,⟨(R u32 Z1574 32),Z5418,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z6849,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,(R (R Z7505 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3618,(R Z7775 u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z999,Z4667,Z999,Z999⟩,⟨Z1905,Z5833,Z1905,Z1905⟩,⟨(R u49 Z2693 49),Z7065,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨(R u32 Z1210 32),Z4817,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),Z6272,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,(R (R Z7201 u74 74) u125 125),Z2973,Z2973⟩⟩,⟨⟨Z548,Z4067,Z548,Z548⟩,⟨(R u32 Z1414 32),Z5144,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2240,(R Z6698 u125 125),Z2240,Z2240⟩,⟨Z3165,(R Z7390 u118 118),Z3165,Z3165⟩⟩,⟨⟨(R Z718 u74 74),Z4339,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1608 96),Z5460,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z6873 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3413,(R Z7551 u125 125),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3665,Z7799,(R u1 Z212 1)⟩,⟨Z1027,Z4719,Z1027,Z1027⟩,⟨(R u98 Z1951 98),(R Z5963 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2796,(R (R Z7095 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z366,Z3859,Z366,Z366⟩,⟨Z1250,Z4915,Z1250,Z1250⟩,⟨Z2116,(R Z6348 u125 125),Z2116,Z2116⟩,⟨Z3018,(R Z7259 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z588,Z4117,Z588,Z588⟩,⟨(R u96 Z1456 96),Z5209,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z6765,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3255,(R (R Z7426 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨Z749,Z4409,Z749,Z749⟩,⟨(R u96 Z1651 96),Z5500,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6918,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3441,Z7606,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3706,(R Z7822 u125 125),(R Z270 u2 2)⟩,⟨(R Z1119 u21 21),Z4750,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1998,Z6074,Z1998,Z1998⟩,⟨(R Z2835 u115 115),Z7143,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z403,Z3880,Z403,Z403⟩,⟨(R Z1329 u25 25),Z4974,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2168,(R (R Z6466 u21 21) u85 85),Z2168,Z2168⟩,⟨(R Z3050 u115 115),Z7301,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z639 u9 9),Z4183,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1531 32),Z5287,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,(R Z6805 u125 125),Z2332,Z2332⟩,⟨Z3319,Z7466,Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4497,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5638,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3467,(R (R Z7661 u21 21) u85 85),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3564,(R (R (R (R Z7681 u21 21) u85 85) u118 118) u125 125),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z959 u3 3) u51 51),Z4613,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1879,(R Z5764 u100 100),Z1879,Z1879⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7036 u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3773,Z308,Z308⟩,⟨Z1191,Z4800,Z1191,Z1191⟩,⟨Z2025,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2025,Z2025⟩,⟨(R u113 Z2933 113),(R Z7171 u125 125),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨Z2227,Z6572,Z2227,Z2227⟩,⟨Z3104,Z7363,Z3104,Z3104⟩⟩,⟨⟨Z669,Z4297,Z669,Z669⟩,⟨(R u32 Z1578 32),Z5432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z6856,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3363,(R (R Z7509 u21 21) u85 85),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z184,Z3644,(R Z7781 u125 125),Z184⟩,⟨Z1011,Z4689,Z1011,Z1011⟩,⟨Z1917,Z5853,Z1917,Z1917⟩,⟨Z2737,(R (R Z7070 u21 21) u85 85),Z2737,Z2737⟩⟩,⟨⟨Z340,Z3831,Z340,Z340⟩,⟨(R u32 Z1219 32),Z4870,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6286,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R Z7219 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R Z559 u67 67),Z4077,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1425 32),Z5157,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z6718,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3184,Z7403,Z3184,Z3184⟩⟩,⟨⟨(R Z723 u74 74),Z4353,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1636 32),(R Z5467 u100 100),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),Z6886,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3420,(R (R Z7569 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3674,(R Z7803 u118 118),(R u65 Z227 65)⟩,⟨Z1031,Z4727,Z1031,Z1031⟩,⟨(R u98 Z1963 98),(R (R Z5983 u21 21) u85 85),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2809 u51 51),(R (R Z7111 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z378,Z3863,Z378,Z378⟩,⟨(R u89 Z1287 89),Z4922,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2131 u97 97),(R (R Z6356 u21 21) u85 85),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7265 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4131,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1476,Z5217,Z1476,Z1476⟩,⟨Z2305,Z6779,Z2305,Z2305⟩,⟨(R Z3261 u125 125),(R (R Z7430 u21 21) u85 85),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z765,Z4435,Z765,Z765⟩,⟨(R u96 Z1655 96),Z5505,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6942,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3447,(R Z7613 u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z277,Z3719,Z7827,Z277⟩,⟨(R (R Z1143 u85 85) u118 118),Z4755,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2004,(R Z6084 u118 118),Z2004,Z2004⟩,⟨Z2840,(R Z7147 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3884,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1338 89),Z5042,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2185 u74 74),(R (R (R Z6473 u21 21) u85 85) u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3056,(R (R Z7308 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z647,Z4197,Z647,Z647⟩,⟨(R u96 Z1546 96),Z5305,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u125 125),(R Z6813 u118 118),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,(R Z7473 u125 125),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4523,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5693,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),Z7001,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3493,(R (R Z7665 u21 21) u85 85),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3589,(R (R Z7685 u21 21) u85 85),Z141⟩,⟨(R (R Z984 u81 81) u115 115),Z4631,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1892,(R Z5785 u100 100),Z1892,Z1892⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z315,Z3797,Z315,Z315⟩,⟨(R Z1196 u85 85),Z4804,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6208 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,(R Z7180 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4047,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1399 89),Z5106,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2231,Z6602,Z2231,Z2231⟩,⟨Z3115,Z7371,Z3115,Z3115⟩⟩,⟨⟨Z678,Z4307,Z678,Z678⟩,⟨(R u96 Z1600 96),Z5436,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z6861,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3380,Z7532,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3651,(R Z7786 u125 125),(R (R Z191 u67 67) u100 100)⟩,⟨Z1017,Z4701,Z1017,Z1017⟩,⟨(R Z1922 u97 97),Z5865,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2754,Z7082,Z2754,Z2754⟩⟩,⟨⟨(R Z348 u67 67),Z3848,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1235 96),Z4900,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2105 u9 9),(R (R Z6304 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2994 u114 114),(R (R (R Z7232 u21 21) u74 74) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z564 u67 67),Z4097,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1432 32),Z5181,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3207 u125 125),Z7409,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z737,Z4361,Z737,Z737⟩,⟨(R u96 Z1643 96),Z5473,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6892,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3427,(R (R (R Z7573 u21 21) u85 85) u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3683,(R Z7807 u125 125),Z247⟩,⟨Z1038,Z4736,Z1038,Z1038⟩,⟨Z1978,Z6008,Z1978,Z1978⟩,⟨Z2816,(R (R Z7115 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨Z383,Z3868,Z383,Z383⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4947,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2136,(R (R Z6404 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3032,(R (R Z7271 u74 74) u125 125),Z3032,Z3032⟩⟩,⟨⟨(R Z617 u74 74),Z4155,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1489 u25 25),Z5260,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2313,Z6787,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7453,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z773,Z4455,Z773,Z773⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2471 48),Z6957,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R (R Z7653 u21 21) u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z289,Z3756,Z7837,Z289⟩,⟨(R Z1147 u118 118),Z4759,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2010,Z6112,Z2010,Z2010⟩,⟨Z2872,Z7152,Z2872,Z2872⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3975,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R Z1359 u74 74),Z5050,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,(R (R Z6478 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3077,(R (R Z7320 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z652,Z4219,Z652,Z652⟩,⟨(R u96 Z1556 96),Z5323,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u125 125),(R (R Z6822 u21 21) u85 85),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3328,Z7486,Z3328,Z3328⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4541,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z5727,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R u49 Z2500 49),Z7005,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3501,(R (R Z7669 u21 21) u85 85),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3510,(R (R Z7674 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z926,(R Z4579 u100 100),Z926,Z926⟩,⟨(R Z1839 u34 34),Z5745,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2628,Z7016,Z2628,Z2628⟩⟩,⟨⟨Z296,Z3762,(R Z7851 u125 125),Z296⟩,⟨(R Z1169 u21 21),Z4769,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2018,Z6142,Z2018,Z2018⟩,⟨(R Z2888 u118 118),(R Z7158 u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3995,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1378,Z5064,Z1378,Z1378⟩,⟨Z2214,(R (R Z6485 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3086,(R (R Z7337 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z660,Z4249,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5413,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R Z7496 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3615,(R Z7771 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨Z992,Z4647,Z992,Z992⟩,⟨Z1899,Z5813,Z1899,Z1899⟩,⟨(R u49 Z2686 49),(R (R Z7056 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z323 u3 3),Z3816,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1203 32),Z4810,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7195 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z4061,Z541,Z541⟩,⟨Z1404,Z5140,Z1404,Z1404⟩,⟨Z2237,Z6648,Z2237,Z2237⟩,⟨(R Z3131 u57 57),Z7377,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z697,(R Z4331 u100 100),Z697,Z697⟩,⟨(R u96 Z1605 96),Z5442,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),Z6867,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,(R Z7545 u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3660,(R Z7793 u125 125),(R u1 Z201 1)⟩,⟨Z1023,Z4713,Z1023,Z1023⟩,⟨Z1934,Z5872,Z1934,Z1934⟩,⟨(R Z2759 u50 50),Z7092,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z354,Z3856,Z354,Z354⟩,⟨(R u96 Z1244 96),(R Z4911 u100 100),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2112,Z6328,Z2112,Z2112⟩,⟨Z3005,(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),Z3005,Z3005⟩⟩,⟨⟨Z573,Z4111,Z573,Z573⟩,⟨(R u96 Z1450 96),Z5186,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,Z7417,Z3234,Z3234⟩⟩,⟨⟨Z746,Z4389,Z746,Z746⟩,⟨(R u96 Z1648 96),Z5494,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,Z7597,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z267,Z3701,(R Z7818 u118 118),Z267⟩,⟨Z1114,Z4743,Z1114,Z1114⟩,⟨Z1993,(R (R Z6054 u21 21) u85 85),Z1993,Z1993⟩,⟨Z2828,(R Z7140 u118 118),Z2828,Z2828⟩⟩,⟨⟨Z398,Z3874,Z398,Z398⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨(R Z2162 u34 34),(R (R Z6462 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3046 u115 115),(R (R Z7295 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z628,Z4169,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5266,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R (R Z6794 u21 21) u85 85),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7460 u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4483,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z5603,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨(R u112 Z2476 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3463,(R (R Z7658 u21 21) u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3536,(R (R (R Z7678 u21 21) u85 85) u118 118),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z933 u81 81) u114 114),Z4605,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1871,(R Z5758 u100 100),Z1871,Z1871⟩,⟨Z2648,(R Z7021 u125 125),Z2648,Z2648⟩⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,⟨Z1180,Z4785,Z1180,Z1180⟩,⟨Z2022,(R Z6176 u74 74),Z2022,Z2022⟩,⟨(R u113 Z2921 113),(R Z7165 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4023,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1388 89),Z5072,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2223,(R (R (R Z6490 u21 21) u85 85) u125 125),Z2223,Z2223⟩,⟨Z3100,(R (R Z7341 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z666,(R Z4275 u100 100),Z666,Z666⟩,⟨(R u32 Z1575 32),Z5422,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6850,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3355,(R (R Z7506 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z178,Z3619,Z7776,Z178⟩,⟨Z1001,Z4673,Z1001,Z1001⟩,⟨Z1906,Z5834,Z1906,Z1906⟩,⟨(R u49 Z2698 49),Z7066,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z334,Z3826,Z334,Z334⟩,⟨(R u32 Z1212 32),Z4840,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),(R Z6274 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2975,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2975,Z2975⟩⟩,⟨⟨Z550,Z4069,Z550,Z550⟩,⟨(R u32 Z1418 32),Z5145,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2241,Z6704,Z2241,Z2241⟩,⟨Z3166,(R Z7394 u125 125),Z3166,Z3166⟩⟩,⟨⟨(R Z719 u74 74),Z4343,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1628 32),Z5462,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R (R Z6877 u118 118) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3415,Z7553,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3666,Z7800,(R Z218 u21 21)⟩,⟨Z1028,Z4721,Z1028,Z1028⟩,⟨Z1954,(R Z5964 u74 74),Z1954,Z1954⟩,⟨Z2797,Z7099,Z2797,Z2797⟩⟩,⟨⟨Z372,Z3860,Z372,Z372⟩,⟨(R u89 Z1281 89),Z4916,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2119,(R (R Z6353 u21 21) u85 85),Z2119,Z2119⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7260 u74 74) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4119,Z590,Z590⟩,⟨(R u96 Z1457 96),Z5211,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3258 u125 125),(R (R Z7427 u21 21) u85 85),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z761,Z4415,Z761,Z761⟩,⟨(R u96 Z1652 96),Z5501,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3443,Z7609,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3708,(R Z7823 u118 118),(R Z272 u2 2)⟩,⟨Z1133,Z4751,Z1133,Z1133⟩,⟨Z1999,Z6076,Z1999,Z1999⟩,⟨(R Z2836 u115 115),(R Z7144 u125 125),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z404,Z3881,Z404,Z404⟩,⟨(R Z1330 u25 25),Z5007,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u98 Z2170 98),(R (R Z6468 u21 21) u85 85),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3051 u115 115),Z7304,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z640 u9 9),Z4185,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),Z5298,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,(R (R Z6806 u21 21) u85 85),Z2334,Z2334⟩,⟨Z3320,Z7468,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4501,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3488,(R (R (R Z7662 u21 21) u85 85) u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3572,(R (R Z7682 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4615,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1881,(R Z5781 u100 100),Z1881,Z1881⟩,⟨Z2672,(R Z7037 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z309,Z3774,Z309,Z309⟩,⟨Z1192,Z4801,Z1192,Z1192⟩,⟨Z2027,(R Z6198 u74 74),Z2027,Z2027⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7172 u125 125),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,⟨Z1395,Z5101,Z1395,Z1395⟩,⟨Z2228,Z6573,Z2228,Z2228⟩,⟨Z3107,Z7364,Z3107,Z3107⟩⟩,⟨⟨Z670,Z4299,Z670,Z670⟩,⟨(R u32 Z1580 32),(R Z5433 u100 100),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z6857,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3372,(R (R Z7510 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3645,(R Z7782 u118 118),(R Z188 u67 67)⟩,⟨Z1012,Z4693,Z1012,Z1012⟩,⟨(R Z1918 u97 97),Z5858,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2748,Z7073,Z2748,Z2748⟩⟩,⟨⟨Z341,Z3832,Z341,Z341⟩,⟨(R u32 Z1221 32),Z4873,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z6288,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R (R Z7229 u21 21) u74 74) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R Z560 u67 67),(R Z4081 u100 100),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1426 32),Z5164,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3203,Z7404,Z3203,Z3203⟩⟩,⟨⟨Z724,Z4355,Z724,Z724⟩,⟨(R u32 Z1638 32),(R Z5468 u100 100),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),Z6887,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3422,(R (R Z7570 u21 21) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3675,Z7804,(R u65 Z231 65)⟩,⟨Z1034,Z4731,Z1034,Z1034⟩,⟨(R u98 Z1968 98),(R (R Z5984 u21 21) u85 85),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2810 u51 51),(R (R Z7112 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z379,Z3864,Z379,Z379⟩,⟨(R u89 Z1292 89),Z4926,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R Z2133 u97 97),(R (R Z6401 u21 21) u85 85),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3026,(R Z7266 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R Z613 u74 74),Z4137,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1482,Z5230,Z1482,Z1482⟩,⟨Z2306,Z6780,Z2306,Z2306⟩,⟨Z3262,(R (R Z7431 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z768,Z4441,Z768,Z768⟩,⟨(R u96 Z1656 96),Z5506,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2459 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3451,Z7614,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z284,Z3724,Z7828,Z284⟩,⟨(R (R Z1144 u85 85) u118 118),Z4756,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2006,Z6092,Z2006,Z2006⟩,⟨Z2841,Z7149,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1340 89),Z5046,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2189,(R (R (R Z6474 u21 21) u85 85) u118 118),Z2189,Z2189⟩,⟨Z3061,Z7311,Z3061,Z3061⟩⟩,⟨⟨Z648,Z4199,Z648,Z648⟩,⟨(R u96 Z1547 96),Z5306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,Z6816,Z2343,Z2343⟩,⟨Z3325,Z7477,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4529,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5704,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2484 112),Z7002,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3495,(R (R (R Z7666 u21 21) u85 85) u125 125),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3591,(R (R (R Z7686 u21 21) u85 85) u125 125),Z158⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4633,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1893,(R Z5788 u100 100),Z1893,Z1893⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z7044 u74 74),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z316,Z3799,Z316,Z316⟩,⟨(R Z1197 u85 85),Z4805,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6212 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,(R Z7188 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R Z535 u9 9),Z4049,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u89 Z1400 89),Z5107,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2232,Z6604,Z2232,Z2232⟩,⟨Z3121,(R Z7372 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z689,Z4311,Z689,Z689⟩,⟨(R u96 Z1601 96),Z5437,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z6862 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,Z7533,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3653,(R Z7787 u118 118),(R (R Z192 u67 67) u100 100)⟩,⟨Z1018,Z4703,Z1018,Z1018⟩,⟨(R Z1923 u97 97),Z5866,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2755 u50 50),(R (R Z7083 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z349 u67 67),Z3852,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1236 96),Z4904,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6314,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2996 u114 114),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,⟨(R u96 Z1440 96),Z5182,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z6742,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7410 u125 125),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z738,Z4363,Z738,Z738⟩,⟨(R u96 Z1644 96),Z5476,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6895,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3428,(R (R Z7574 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z249,Z3684,(R Z7810 u118 118),Z249⟩,⟨Z1039,Z4737,Z1039,Z1039⟩,⟨Z1983,(R Z6034 u74 74),Z1983,Z1983⟩,⟨Z2821,(R (R Z7116 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z385,Z3869,Z385,Z385⟩,⟨(R u89 (R Z1304 u81 81) 89),Z4953,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2142,(R (R Z6457 u21 21) u85 85),Z2142,Z2142⟩,⟨Z3035,(R Z7272 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,⟨(R u89 Z1498 89),Z5262,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2314,(R Z6788 u118 118),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7454,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z4457,Z774,Z774⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2472 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,(R (R Z7654 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z291,Z3758,(R (R Z7845 u118 118) u125 125),Z291⟩,⟨Z1148,Z4760,Z1148,Z1148⟩,⟨Z2013,(R (R Z6121 u21 21) u85 85),Z2013,Z2013⟩,⟨Z2873,(R Z7153 u118 118),Z2873,Z2873⟩⟩,⟨⟨Z471,Z3979,Z471,Z471⟩,⟨Z1360,Z5053,Z1360,Z1360⟩,⟨Z2205,(R (R Z6479 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3078,Z7324,Z3078,Z3078⟩⟩,⟨⟨Z654,Z4223,Z654,Z654⟩,⟨(R u96 Z1557 96),(R Z5330 u100 100),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u125 125),(R (R Z6823 u21 21) u85 85),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3331,(R Z7487 u125 125),Z3331,Z3331⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4551,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5733,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2501 49),Z7009,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3503,(R (R Z7670 u21 21) u85 85),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R (R Z7675 u21 21) u85 85),(R u65 Z20 65)⟩,⟨(R Z930 u81 81),(R Z4583 u100 100),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1840 u34 34),Z5746,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2645,(R Z7017 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z297,Z3763,Z297,Z297⟩,⟨(R Z1170 u21 21),Z4773,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2019,(R Z6168 u125 125),Z2019,Z2019⟩,⟨(R Z2890 u118 118),Z7161,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3999,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1380,Z5065,Z1380,Z1380⟩,⟨Z2217,(R (R Z6486 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3087,(R (R (R Z7338 u21 21) u85 85) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z663,Z4251,Z663,Z663⟩,⟨Z1572,Z5414,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R (R (R Z6828 u21 21) u85 85) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R (R Z7503 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3616,Z7773,(R (R Z163 u2 2) u3 3)⟩,⟨Z993,Z4649,Z993,Z993⟩,⟨Z1900,Z5815,Z1900,Z1900⟩,⟨(R u49 Z2687 49),Z7062,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z325 u3 3),Z3820,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u32 Z1206 32),Z4812,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7199 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨Z2238,(R Z6656 u118 118),Z2238,Z2238⟩,⟨Z3158,(R Z7382 u125 125),Z3158,Z3158⟩⟩,⟨⟨Z705,Z4333,Z705,Z705⟩,⟨(R u96 Z1606 96),(R Z5454 u100 100),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R Z6868 u125 125),Z2401,Z2401⟩,⟨Z3399,Z7546,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3661,Z7797,(R u1 Z205 1)⟩,⟨Z1024,Z4715,Z1024,Z1024⟩,⟨(R Z1946 u34 34),Z5955,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2787,Z7093,Z2787,Z2787⟩⟩,⟨⟨Z356,Z3857,Z356,Z356⟩,⟨(R u96 Z1245 96),Z4912,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,Z6340,Z2113,Z2113⟩,⟨Z3006,(R Z7257 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z581,Z4113,Z581,Z581⟩,⟨(R u96 Z1451 96),Z5189,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z6756 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R Z7422 u125 125),Z3235,Z3235⟩⟩,⟨⟨Z747,Z4391,Z747,Z747⟩,⟨(R u96 Z1649 96),Z5498,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z6909 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,Z7598,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3703,Z7819,(R Z268 u2 2)⟩,⟨(R Z1116 u21 21),Z4744,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1994,(R (R Z6056 u21 21) u85 85),Z1994,Z1994⟩,⟨Z2833,Z7141,Z2833,Z2833⟩⟩,⟨⟨Z400,Z3875,Z400,Z400⟩,⟨Z1324,Z4965,Z1324,Z1324⟩,⟨(R u98 Z2164 98),(R (R Z6464 u21 21) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3047 u115 115),Z7298,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z632,Z4177,Z632,Z632⟩,⟨(R u32 Z1522 32),Z5267,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z6799,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7461,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4489,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),(R Z5608 u100 100),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3464,(R (R (R Z7659 u21 21) u85 85) u125 125),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3540,(R (R (R Z7679 u21 21) u85 85) u118 118),(R u65 Z62 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4607,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1873,(R Z5759 u100 100),Z1873,Z1873⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7033 u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z302,Z3769,Z302,Z302⟩,⟨Z1181,Z4790,Z1181,Z1181⟩,⟨Z2023,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2023,Z2023⟩,⟨(R u113 Z2927 113),(R (R Z7166 u118 118) u125 125),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,⟨(R u89 Z1389 89),Z5089,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2224,(R (R (R Z6492 u21 21) u85 85) u125 125),Z2224,Z2224⟩,⟨Z3101,(R (R (R Z7342 u21 21) u85 85) u125 125),Z3101,Z3101⟩⟩,⟨⟨Z667,Z4279,Z667,Z667⟩,⟨(R u32 Z1576 32),Z5423,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z6851 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3357,(R (R (R Z7507 u21 21) u85 85) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z179,Z3620,(R Z7777 u118 118),Z179⟩,⟨Z1005,Z4681,Z1005,Z1005⟩,⟨Z1911,Z5837,Z1911,Z1911⟩,⟨(R u113 Z2719 113),(R Z7067 u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨(R u32 Z1215 32),Z4854,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6282,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,(R Z7207 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z551,Z4071,Z551,Z551⟩,⟨(R u32 Z1419 32),Z5146,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3167,(R (R Z7399 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R Z720 u74 74),Z4347,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1629 32),Z5463,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z6880 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3417,(R Z7556 u125 125),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3668,Z7801,(R u65 Z221 65)⟩,⟨Z1029,Z4723,Z1029,Z1029⟩,⟨(R u98 Z1955 98),(R (R Z5981 u21 21) u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2807,(R (R Z7109 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z375,Z3861,Z375,Z375⟩,⟨(R u89 Z1283 89),Z4919,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2121,(R (R Z6354 u21 21) u85 85),Z2121,Z2121⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7262 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z4121,Z591,Z591⟩,⟨(R u96 Z1458 96),Z5213,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6773,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3259 u125 125),(R (R Z7428 u21 21) u85 85),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z762,Z4417,Z762,Z762⟩,⟨(R u96 Z1653 96),Z5502,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6932,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3445,(R Z7611 u125 125),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3710,(R Z7825 u118 118),(R Z273 u2 2)⟩,⟨Z1138,Z4753,Z1138,Z1138⟩,⟨Z2001,Z6080,Z2001,Z2001⟩,⟨(R Z2838 u115 115),Z7145,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z405,Z3882,Z405,Z405⟩,⟨(R u89 Z1335 89),(R Z5016 u100 100),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u98 Z2176 98),(R (R Z6469 u21 21) u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3052,Z7305,Z3052,Z3052⟩⟩,⟨⟨(R Z643 u9 9),Z4189,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5303,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,Z6809,Z2336,Z2336⟩,⟨Z3321,Z7471,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4509,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z5658,Z1770,Z1770⟩,⟨(R u112 Z2481 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3489,(R (R Z7663 u21 21) u85 85),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3574,(R (R Z7683 u21 21) u85 85),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z962 u3 3) u51 51),Z4619,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1886,(R Z5782 u100 100),Z1886,Z1886⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7038 u74 74),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z310,Z3793,Z310,Z310⟩,⟨Z1193,Z4802,Z1193,Z1193⟩,⟨Z2028,(R Z6202 u74 74),Z2028,Z2028⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7173 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,⟨(R u89 Z1397 89),Z5103,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2229,Z6575,Z2229,Z2229⟩,⟨Z3108,(R Z7369 u125 125),Z3108,Z3108⟩⟩,⟨⟨Z671,Z4301,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5434,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R Z6858 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,(R (R (R Z7511 u21 21) u85 85) u125 125),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3647,Z7783,(R (R Z189 u67 67) u100 100)⟩,⟨Z1013,Z4695,Z1013,Z1013⟩,⟨(R Z1919 u97 97),Z5859,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2749,Z7078,Z2749,Z2749⟩⟩,⟨⟨Z346,Z3842,Z346,Z346⟩,⟨(R u96 Z1229 96),Z4875,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R (R Z6301 u21 21) u85 85),Z2083,Z2083⟩,⟨Z2991,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R Z562 u67 67),Z4091,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1430 32),Z5167,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6724,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3205 u118 118) u125 125),Z7407,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z735,Z4357,Z735,Z735⟩,⟨(R u32 Z1640 32),(R Z5469 u100 100),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6888,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,(R (R Z7571 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3679,Z7805,(R u65 Z233 65)⟩,⟨Z1036,Z4733,Z1036,Z1036⟩,⟨(R Z1974 u118 118),Z5994,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2813 u51 51),(R (R (R Z7113 u21 21) u85 85) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨(R u89 Z1296 89),Z4932,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2134 u97 97),(R (R Z6402 u21 21) u85 85),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3028,(R (R Z7267 u74 74) u118 118),Z3028,Z3028⟩⟩,⟨⟨(R Z614 u74 74),Z4139,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5247,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2311,(R (R Z6781 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3264,(R (R Z7432 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z771,Z4445,Z771,Z771⟩,⟨(R u96 Z1657 96),Z5507,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6952,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3452,(R Z7617 u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z286,Z3733,(R Z7829 u125 125),Z286⟩,⟨(R (R Z1145 u85 85) u118 118),Z4757,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2007,(R Z6098 u125 125),Z2007,Z2007⟩,⟨Z2864,Z7150,Z2864,Z2864⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3886,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1342 89),Z5047,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2201,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2201,Z2201⟩,⟨Z3073,Z7312,Z3073,Z3073⟩⟩,⟨⟨Z650,Z4201,Z650,Z650⟩,⟨(R u96 Z1548 96),Z5309,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2344 u125 125),(R (R Z6820 u21 21) u85 85),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,(R (R Z7482 u118 118) u125 125),Z3326,Z3326⟩⟩,⟨⟨Z883,Z4537,Z883,Z883⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z5706,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨(R u112 Z2485 112),Z7003,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3496,(R (R Z7667 u21 21) u85 85),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3596,(R (R (R Z7687 u21 21) u85 85) u125 125),Z159⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4637,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1894,Z5807,Z1894,Z1894⟩,⟨(R (R Z2679 u100 100) u115 115),(R Z7045 u74 74),(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩⟩,⟨⟨Z320,Z3800,Z320,Z320⟩,⟨(R Z1198 u85 85),Z4807,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4051,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1401 89),Z5127,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2233,Z6614,Z2233,Z2233⟩,⟨(R Z3126 u57 57),Z7373,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z692,Z4315,Z692,Z692⟩,⟨(R u96 Z1602 96),Z5438,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),Z6863,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3385,Z7537,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z194,Z3654,(R (R Z7790 u118 118) u125 125),Z194⟩,⟨Z1019,Z4707,Z1019,Z1019⟩,⟨Z1924,Z5869,Z1924,Z1924⟩,⟨(R Z2756 u50 50),Z7087,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z351 u67 67),Z3853,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1238 96),Z4906,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6315,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2997 u114 114),(R (R (R Z7234 u21 21) u74 74) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z567,Z4105,Z567,Z567⟩,⟨(R u96 Z1444 96),Z5183,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z6746,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R (R Z7411 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z741,Z4367,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5480,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6898,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3430,(R (R Z7575 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z261,Z3688,Z7813,Z261⟩,⟨Z1040,Z4738,Z1040,Z1040⟩,⟨Z1988,(R Z6036 u74 74),Z1988,Z1988⟩,⟨Z2822,(R (R (R Z7117 u21 21) u85 85) u125 125),Z2822,Z2822⟩⟩,⟨⟨Z386,Z3870,Z386,Z386⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z4956 u100 100),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2146,(R (R Z6458 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3037,(R (R Z7277 u74 74) u125 125),Z3037,Z3037⟩⟩,⟨⟨Z620,Z4163,Z620,Z620⟩,⟨(R u89 Z1504 89),Z5263,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2315,Z6790,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7455,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z775,Z4463,Z775,Z775⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5541,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2473 112),Z6963,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,(R (R (R Z7655 u21 21) u85 85) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z293,Z3759,(R (R Z7847 u118 118) u125 125),Z293⟩,⟨Z1154,Z4762,Z1154,Z1154⟩,⟨Z2015,(R (R Z6122 u21 21) u85 85),Z2015,Z2015⟩,⟨Z2876,Z7154,Z2876,Z2876⟩⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,⟨Z1368,Z5058,Z1368,Z1368⟩,⟨Z2206,(R (R Z6480 u21 21) u85 85),Z2206,Z2206⟩,⟨Z3080,(R (R Z7334 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z657,Z4229,Z657,Z657⟩,⟨(R u96 Z1558 96),Z5368,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,(R (R (R Z6824 u21 21) u85 85) u118 118),Z2348,Z2348⟩,⟨Z3333,(R Z7488 u125 125),Z3333,Z3333⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z4565 u100 100),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7010,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3505,(R (R Z7671 u21 21) u85 85),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35660 ok35660)
