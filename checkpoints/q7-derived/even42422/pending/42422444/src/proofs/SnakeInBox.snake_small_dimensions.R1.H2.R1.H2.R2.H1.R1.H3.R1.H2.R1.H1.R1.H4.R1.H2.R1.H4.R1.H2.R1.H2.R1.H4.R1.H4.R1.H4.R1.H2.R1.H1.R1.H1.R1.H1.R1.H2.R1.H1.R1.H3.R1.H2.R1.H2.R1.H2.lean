import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31504 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3506477) (lf 9395404812) (lf 286731)) (node (lf 1319065) (lf 6641530511643681980440) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 9297969753449839362088) (lf 178126521434181) (lf 178126521434181)) (node (lf 1056857) (lf 1080981566769725526) (lf 1056857) (lf 1056857))) (node (node (lf 42334217707533) (lf 3178857) (lf 135249460641806) (lf 42334217707533)) (node (lf 1351112876580175884) (lf 7600878297068635340824) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 5436448781) (lf 7896026213243641315372) (lf 5436448781) (lf 5436448781)) (node (lf 15503843503) (lf 1107974028415385612) (lf 15503843503) (lf 15503843503))) (node (node (lf 14161207443) (lf 878288798956634136) (lf 115458787917846) (lf 14161207443)) (node (lf 1098981675520925860) (lf 7822203199355556839452) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762089264516544363790356) (lf 819754096684089396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641107641) (lf 10335035418) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87421711769747) (lf 981901280086278228) (lf 7748515307749944885286) (lf 87421711769747)) (node (lf 8389107741) (lf 6715425577628246376478) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 1080963974583681078) (lf 67626206978075) (lf 67626206978075)) (node (lf 3514795) (lf 1098986072023400516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 91268860657676) (lf 9597689991)) (node (lf 1026915284316102788) (lf 8855148807692109463576) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468220762757857351) (lf 7527172394363048755240) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 137449759055994) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453732493) (lf 3277175) (lf 1098962979258581012) (lf 918828892453732493)) (node (lf 26941189316623) (lf 7896134288639582126104) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972615) (lf 8043699245025388494892) (lf 14966972615) (lf 14966972615)) (node (lf 1126035163149394130) (lf 891801246435426318) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1252030385236410391) (lf 954870333855924252) (lf 7231871359099246788634) (lf 1252030385236410391)) (node (lf 135802505322647) (lf 7896026204447548293148) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 7896125296833490157620) (lf 65426781003847) (lf 65426781003847)) (node (lf 67627146502203) (lf 882795691481792545) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 33537051025429) (lf 7600743184681767469072) (lf 134153572876356) (lf 33537051025429)) (node (lf 8523341879) (lf 7896044219945569435678) (lf 8523341879) (lf 8523341879)) (node (lf 1126020867820241050) (lf 9298122885732774887482) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3457297) (lf 1108000967859552338) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728896521) (lf 3195211) (lf 9529622542) (lf 1188989886728896521)) (node (lf 1035927981128999046) (lf 6420241640352802766872) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 40136939708425) (lf 7896161319033439420456) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 17248092168) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431687) (lf 3539325) (lf 1125991174495322132) (lf 113809185431687)) (node (lf 12819226767) (lf 6862900449926877265948) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 7527082325669036064814) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 107762944606228) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6715326495144419672198) (lf 981891932425502760) (lf 7231871364596804927524) (lf 6715326495144419672198)) (node (lf 8120639529) (lf 8043699236229295472668) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 1080962875072053300) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599029) (lf 882796790993436705) (lf 16980599029) (lf 16980599029))) (node (node (lf 990895282853224588) (lf 7379409277394614468624) (lf 9002956971651933814852) (lf 990895282853224588)) (node (lf 499761) (lf 981871588641816606) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 927851482857455688) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 747672307484491784) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3424597) (lf 6125057700878335901710) (lf 110512261243017)) (node (lf 101716168319113) (lf 7600842268271616311320) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107553869) (lf 7379481350381815316524) (lf 6107553869) (lf 6107553869)) (node (lf 1007723) (lf 1157507577001721868) (lf 1007723) (lf 1007723))) (node (node (lf 44531361882121) (lf 810727101253836816) (lf 6125012669280108625942) (lf 44531361882121)) (node (lf 16174686381) (lf 7895963154052764991516) (lf 16174686381) (lf 16174686381)) (node (lf 120410819158163) (lf 7822347324439237607470) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775440055) (lf 725164212468531222) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 972878685320454294) (lf 963877534855512118) (lf 9224254832549881741348) (lf 972878685320454294)) (node (lf 12685107355) (lf 1134992876461064220) (lf 12685107355) (lf 12685107355)) (node (lf 8120901717) (lf 900819989488533558) (lf 8120901717) (lf 8120901717)) (node (lf 2105593) (lf 17248600134) (lf 2105593) (lf 2105593))) (node (node (lf 105014032031887) (lf 7896044212248988041232) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105533) (lf 7379481348182792060968) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 8043744298613848326220) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 7231871349203642138632) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 82472767504396) (lf 1597573)) (node (lf 1351717) (lf 7822122132363240767512) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 7527091329569755938856) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 9298239996915272777818) (lf 1827037) (lf 1827037))) (node (node (lf 9887797121271134789642) (lf 3342697) (lf 9002902898769591320590) (lf 9887797121271134789642)) (node (lf 1450157) (lf 9150404799263056248856) (lf 1450157) (lf 1450157)) (node (lf 114912724033677) (lf 7896044227642150830124) (lf 114912724033677) (lf 114912724033677)) (node (lf 16107815086) (lf 141296773791758) (lf 16107815086) (lf 16107815086))) (node (node (lf 46731190542357) (lf 918841536568459288) (lf 9076680872263355498518) (lf 46731190542357)) (node (lf 1098981675520925860) (lf 7379508363183486566428) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785989) (lf 7896044232040197341236) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315055288) (lf 882794047985975322) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120407060603027) (lf 1080981565829988387) (lf 7748524314949199642662) (lf 120407060603027)) (node (lf 16980091067) (lf 7822230222052832739358) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 8043681238323460374586) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211529) (lf 1157560357318737988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 9002758782482003574796) (lf 10134610055)) (node (lf 30239724216359) (lf 6346436649659320827928) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 8043681228427855724584) (lf 179226167328839) (lf 179226167328839)) (node (lf 23757406242) (lf 1157503178686709768) (lf 23757406242) (lf 23757406242))) (node (node (lf 17043571204107) (lf 3424633) (lf 882795691481792532) (lf 17043571204107)) (node (lf 11879702671) (lf 8043744270026546003992) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 8043735273822407524396) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 1107974028549603342) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87421443301523) (lf 918841536971112478) (lf 9076545766473557393434) (lf 87421443301523)) (node (lf 1107989974287310998) (lf 7379535384781250838556) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907479) (lf 7896134304032744914996) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067032763) (lf 891802890870751265) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 51131384569877) (lf 8855121781696298680336) (lf 134153707094086) (lf 51131384569877)) (node (lf 12819325111) (lf 9297996769550045495326) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 9298140900131284402234) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 1126034055449444385) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 1107963581577723918) (lf 110510650499207)) (node (lf 2751782949) (lf 7379472332187444281368) (lf 2751782949) (lf 2751782949)) (node (lf 4899512329) (lf 8855401018067335692328) (lf 4899512329) (lf 4899512329)) (node (lf 1892519) (lf 1157533965012746248) (lf 1892519) (lf 1892519))) (node (node (lf 96217938911367) (lf 3441023) (lf 16375513108) (lf 96217938911367)) (node (lf 7583703087) (lf 7895918118056491204636) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 7600878309163263246382) (lf 16174948553) (lf 16174948553)) (node (lf 9150688575524852891828) (lf 141300532297748) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7896026205551489900678) (lf 918841537910636588) (lf 9076545771971115532324) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 7896161312436369653788) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 7379535399074901999670) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549821) (lf 1157540564095877158) (lf 16980549821) (lf 16980549821))) (node (node (lf 52228882915351) (lf 8043492064049366286352) (lf 9224480030123436720196) (lf 52228882915351)) (node (lf 1056825) (lf 1134993975972691998) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 8855401035659521736776) (lf 16980353229) (lf 16980353229)) (node (lf 3326235) (lf 6051225685288554807304) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379454317793297612932) (lf 3408225) (lf 9002749776382260445198) (lf 7379454317793297612932)) (node (lf 828759099802157192) (lf 6715425574329711493144) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6107537419) (lf 783720901618548780) (lf 6107537419) (lf 6107537419)) (node (lf 16980517037) (lf 747686058225090572) (lf 16980517037) (lf 16980517037))) (node (node (lf 82209907429036952849055752) (lf 918813493921341456) (lf 7231862349700968775702) (lf 82209907429036952849055752)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 8855401021365870575662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117028513516142806) (lf 1157516373765963798) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 17044376608779) (lf 954873085252239432) (lf 9224263839749136498724) (lf 17044376608779)) (node (lf 16845856923) (lf 7527028273677414498334) (lf 16845856923) (lf 16845856923)) (node (lf 8120901657) (lf 918834387998048310) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 17248977012) (lf 3195139) (lf 3195139))) (node (node (lf 7010483411371519295630) (lf 7822320286348798918672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1450145) (lf 7895990182247599030312) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1117004866230616140) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 9076545756577952743432) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 106662426886276) (lf 3391803) (lf 9224065668171392303116) (lf 106662426886276)) (node (lf 1315079681447600162) (lf 6198817661073102192664) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 117111747289221) (lf 9150404808059149271080) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826977) (lf 1135026961321525338) (lf 1826977) (lf 1826977))) (node (node (lf 112711552868493) (lf 3506545) (lf 9224480000436622770190) (lf 112711552868493)) (node (lf 12684992653) (lf 7527172385566955733016) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 7600959372857044434988) (lf 13758931085) (lf 13758931085)) (node (lf 1974481) (lf 738668406630522894) (lf 1974481) (lf 1974481))) (node (node (lf 1243039678521868309) (lf 981891931351760920) (lf 90170288537626) (lf 1243039678521868309)) (node (lf 65425170161687) (lf 7896017197248293535772) (lf 65425170161687) (lf 65425170161687)) (node (lf 134705007206597) (lf 7600959377255090946100) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827377979483) (lf 1107974029354909722) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073868947) (lf 138551552360572) (lf 9002956955159259398182) (lf 120409073868947)) (node (lf 16980091053) (lf 7600878300367170224158) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 900822188511789114) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244301) (lf 1157540566243360838) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 108861046964236) (lf 13355901063)) (node (lf 100617059377319) (lf 7379454317788934766616) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 7822338313941447966760) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 1157507576733286408) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 3219847) (lf 1107975676205760532) (lf 43433863553039)) (node (lf 11745419407) (lf 9298239960631389061144) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 8855419034664868462636) (lf 7583965261) (lf 7583965261)) (node (lf 1675405039931916340) (lf 88521021014036) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118208171548823) (lf 981891931754414110) (lf 115459056353306) (lf 118208171548823)) (node (lf 1515577) (lf 8855274910680699322396) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 9150539922645040398388) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045111048782010) (lf 1098968479837356068) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 85837127663781805736280076) (lf 6862891436130552741904) (lf 135254024044626) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 7896134291938117009438) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 1080966173606936634) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 6124949611188743929864) (lf 3277079) (lf 3277079)))) (node (node (node (lf 84122371432581) (lf 3457359) (lf 7305586271203111387150) (lf 84122371432581)) (node (lf 2751766537) (lf 7895981166252251250712) (lf 2751766537) (lf 2751766537)) (node (lf 110514274869385) (lf 9298140890235679752232) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121098313) (lf 1157559253780561928) (lf 8121098313) (lf 8121098313))) (node (node (lf 927837190414786694) (lf 107212047671312) (lf 945863679390810132) (lf 927837190414786694)) (node (lf 7583703081) (lf 9297870667660967264284) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 8043618181331607306286) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 141301337702420) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210772) (lf 963865983540641827) (lf 115459727441956) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 963856090620674076) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 9297996782744185028662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093889002893577273406) (lf 1157560355305472038) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 34636696838159) (lf 7379472327789397770256) (lf 9224471030620763357266) (lf 34636696838159)) (node (lf 1564861) (lf 7527046293573482151976) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 9298239987019668127816) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 6125057697579801018376) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 7748380186566983991310) (lf 1812045835)) (node (lf 1425580) (lf 7600869289869380583448) (lf 1425580) (lf 1425580)) (node (lf 7181295627) (lf 7527082324569524437036) (lf 7181295627) (lf 7181295627)) (node (lf 138554573095116) (lf 882794047046451212) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 97316510998665) (lf 954870333050617872) (lf 7231871356900223533078) (lf 97316510998665)) (node (lf 64325524299813) (lf 7527046286976412385308) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 1080959576537169966) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117028512710705334) (lf 882787998994300950) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738724379) (lf 109964250038344) (lf 9224471005331995918372) (lf 50031738724379)) (node (lf 4094124077) (lf 6862963501421172195358) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 954863185017077814) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 16778535034) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843072142) (lf 8043708236831480463376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 783718702595293224) (lf 1614019) (lf 1614019)) (node (lf 778329) (lf 1117005965742243918) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 115457848393736) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 11074117765) (lf 3440961) (lf 7305649320498383061004) (lf 11074117765)) (node (lf 99517413499013) (lf 7379409281792660979736) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8855274917277769089064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 1135043453995942008) (lf 1810593) (lf 1810593))) (node (node (lf 112711552966797) (lf 3342709) (lf 738675003700232212) (lf 112711552966797)) (node (lf 12684992677) (lf 8043681219631762702360) (lf 12684992677) (lf 12684992677)) (node (lf 5302181903) (lf 900814491930394668) (lf 5302181903) (lf 5302181903)) (node (lf 16443662547) (lf 10805690382) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 878294296783290396) (lf 9002749782979330211866) (lf 30238650343447)) (node (lf 135802102669479) (lf 6863008536317934354460) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070630109380) (lf 9150485879449511854132) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727731871803) (lf 11006148641) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983818403986) (lf 6346364587667236257808) (lf 9224471006431507546150) (lf 981886983818403986)) (node (lf 4228341791) (lf 7379535385880762466334) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 8043708259921224646714) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3244303) (lf 1126008769299300422) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 137448349712396) (lf 40133852274697)) (node (lf 127005875298439) (lf 7895963151853741735960) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 7896134297435675148328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007269) (lf 1157515273314795528) (lf 2007269) (lf 2007269))) (node (node (lf 9961593097067841052682) (lf 3416479) (lf 891803990382395412) (lf 9961593097067841052682)) (node (lf 1433743) (lf 6198817663272125448220) (lf 1433743) (lf 1433743)) (node (lf 7583965201) (lf 1080958477025542188) (lf 7583965201) (lf 7583965201)) (node (lf 134706483601589) (lf 141298384551956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 878301994170105896) (lf 9076680874462378754074) (lf 118208171532435)) (node (lf 3825639465) (lf 7822320292945868685340) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 8855419039062914973748) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227619388) (lf 1125990074983677985) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 846764701413228684) (lf 6198817656675055681552) (lf 137455463252086) (lf 846764701413228684)) (node (lf 516153) (lf 9150548917749667250206) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 7822338331533634011208) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 78074452492296) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111941) (lf 3277139) (lf 7231817309306648477710) (lf 110512261111941)) (node (lf 101716168335525) (lf 6715398552731947221016) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211819716) (lf 9298275998224501112872) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 197920146980936) (lf 1157503178955145228) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 9346855575561) (lf 711647908310794256) (lf 1098993765584617492) (lf 9346855575561)) (node (lf 11879702673) (lf 6862945485923151052828) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 8855337970971087274030) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923154006) (lf 135250735710228) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 119307280507017) (lf 918841538447507508) (lf 7305793448880598712356) (lf 119307280507017)) (node (lf 9150418326558640242840) (lf 981870489130188828) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 7896107283534492270646) (lf 5973401685) (lf 5973401685)) (node (lf 1056893) (lf 13154656324) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550798350) (lf 8043564121643404345360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 8043555127638289121320) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 1135017065716875336) (lf 6376054863) (lf 6376054863)) (node (lf 3440927) (lf 7748371176069194350600) (lf 3440927) (lf 3440927)))) (node (node (node (lf 221195) (lf 3228003) (lf 107761669537806) (lf 221195)) (node (lf 26941055082509) (lf 810731504266543128) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246156383649802) (lf 810742499382820908) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 138553767592108) (lf 945844441829752844) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 7674638256168252850316) (lf 79173293203472) (lf 9076545764274534137878) (lf 7674638256168252850316)) (node (lf 93091568025198314593222676) (lf 9297933718055750565916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045637) (lf 7527091336166825705524) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950812216) (lf 1157559254720086038) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404224882845128286218) (lf 112158642372643) (lf 134151559610406) (lf 10404224882845128286218)) (node (lf 4094074909) (lf 8043555122140730982430) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 963870384271835190) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 1157533969039278148) (lf 3350935) (lf 3350935))) (node (node (lf 270361) (lf 5829873772398985314328) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 7600869298665473605672) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 1135023662786642004) (lf 761937) (lf 761937)) (node (lf 3375405) (lf 7748515291257270468616) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 17314365450) (lf 3359023) (lf 882782497342128140) (lf 17314365450)) (node (lf 1319057) (lf 6862891440528599253016) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 810740300359565352) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056849) (lf 1117010363788755030) (lf 1056849) (lf 1056849))) (node (node (lf 42334217805837) (lf 3211625) (lf 137448483930126) (lf 42334217805837)) (node (lf 11068316686594672459788) (lf 7822239225953552613400) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5167947789) (lf 8043600165833586163756) (lf 5167947789) (lf 5167947789)) (node (lf 16108011726) (lf 1157560353560641548) (lf 16108011726) (lf 16108011726))) (node (node (lf 14161240211) (lf 878294296514854936) (lf 134150485868566) (lf 14161240211)) (node (lf 134153036562613) (lf 8043564128240474112028) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400632852) (lf 7379535397975390371892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284696) (lf 10805788698) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 102815008792731) (lf 1080980471888609364) (lf 9002893904764476096550) (lf 102815008792731)) (node (lf 12685107381) (lf 6862999530218191224862) (lf 12685107381) (lf 12685107381)) (node (lf 6376087635) (lf 1116992771602710582) (lf 6376087635) (lf 6376087635)) (node (lf 3547567) (lf 1157559257807093828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 7231871351402665394188) (lf 10134560903)) (node (lf 1026919682362613892) (lf 9150296712871999160344) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762757857351) (lf 7600959370658021179432) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 725156514947497992) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453707908) (lf 3342711) (lf 1107970178647539732) (lf 918828892453707908)) (node (lf 1360121175547961358) (lf 8043708241229526974488) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 13893165199) (lf 918828890439909420) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 945844441963970574) (lf 2007157) (lf 2007157))) (node (node (lf 1252047977422454807) (lf 981891931620196380) (lf 7305658335394219212826) (lf 1252047977422454807)) (node (lf 135801968320663) (lf 8043600157037493141532) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 8043699249423435006004) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946297033705294348346) (lf 882795697723179044) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069845) (lf 7822104113566684741648) (lf 135253084520516) (lf 51129237069845)) (node (lf 4228243487) (lf 8043618172535514284062) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967331868826) (lf 963872583295090746) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490065) (lf 1157560358258262098) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728962057) (lf 3244363) (lf 891790796242714638) (lf 1188989886728962057)) (node (lf 1035927981531652230) (lf 6641602569237720039448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416071) (lf 8043735271623384268840) (lf 5436416071) (lf 5436416071)) (node (lf 15369543845) (lf 882794046778015752) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3359103) (lf 13153894420) (lf 96217938927759)) (node (lf 3288719405) (lf 7379409283991684235292) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 7600869301964008489006) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513108) (lf 141300398063636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7895918115861830975622) (lf 107213659029544) (lf 7305658340891777351716) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 918820094346887196) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 9298276004821570879540) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245789) (lf 882796797234806822) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1302559) (lf 7526983229984559317008) (lf 9076743947946906239044) (lf 1302559)) (node (lf 499745) (lf 1080950780444147742) (lf 499745) (lf 499745)) (node (lf 14832804045) (lf 7896161336625625464904) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 9126969352) (lf 3244315) (lf 3244315)))) (node (node (node (lf 6198790635083801870468) (lf 3424599) (lf 90169483231246) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 7822203197156533583896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7181295693) (lf 7527055302971760164908) (lf 7181295693) (lf 7181295693)) (node (lf 16980517093) (lf 725164211797442572) (lf 16980517093) (lf 16980517093))) (node (node (lf 82208726765350394861289480) (lf 819734300642795536) (lf 84672461881366) (lf 82208726765350394861289480)) (node (lf 11879653521) (lf 8043537106642709839900) (lf 11879653521) (lf 11879653521)) (node (lf 133605361377491) (lf 8043708253324154880046) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775308983) (lf 738678859641421846) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161576584) (lf 981891933365026870) (lf 7748524313849688014884) (lf 7969822190145161576584)) (node (lf 16845873339) (lf 6420223629252828135454) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 7822338321638029361206) (lf 5973385241) (lf 5973385241)) (node (lf 2105585) (lf 14094180434) (lf 2105585) (lf 2105585))) (node (node (lf 122606218076303) (lf 8043618164838932889616) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515697) (lf 7527055300772736909352) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 963882478899740748) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 7305658325498614562824) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 6125012663782550487052) (lf 1204359)) (node (lf 29140078370853) (lf 8043483061248158040088) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 7822239234749645635624) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827033) (lf 1080983765792981082) (lf 1827033) (lf 1827033))) (node (node (lf 95117487743109) (lf 3285391) (lf 9076689875064563744782) (lf 95117487743109)) (node (lf 12684992677) (lf 819738703521300504) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 8043618180232095678508) (lf 14027432077) (lf 14027432077)) (node (lf 15436726446) (lf 725162012908371982) (lf 15436726446) (lf 15436726446))) (node (node (lf 46732801155093) (lf 927825091356811288) (lf 9076743922658138800150) (lf 46732801155093)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 8043618184630142189620) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410180837560) (lf 891801247240732698) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120409073885339) (lf 117660831432790) (lf 9002902911963730853926) (lf 120409073885339)) (node (lf 12685058221) (lf 7896017198347805163550) (lf 12685058221) (lf 12685058221)) (node (lf 8255135771) (lf 8855337977568157040698) (lf 8255135771) (lf 8255135771)) (node (lf 3293449) (lf 1126007669787672644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9076545758776975998988) (lf 11208351879)) (node (lf 1324083581899038754) (lf 6420223625954293252120) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 118211393167559) (lf 9150485872852442087464) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892581) (lf 88519813005320) (lf 1892581) (lf 1892581))) (node (node (lf 43431850270731) (lf 3449251) (lf 891802890870751252) (lf 43431850270731)) (node (lf 1450159) (lf 963853891597418520) (lf 1450159) (lf 1450159)) (node (lf 5436465225) (lf 954857687458938924) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 1157560353694859278) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834835) (lf 954870333990141982) (lf 9224119719063502241818) (lf 100615582834835)) (node (lf 1107986675685179542) (lf 7527109337371195686940) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426780905495) (lf 927840487741177908) (lf 65426780905495) (lf 65426780905495)) (node (lf 138555311407322) (lf 945846087204503585) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 85835946946058649289785356) (lf 9150269686876188377104) (lf 135253218738246) (lf 85835946946058649289785356)) (node (lf 12819325103) (lf 837756400565698590) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 981886981804605498) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 1157562559563251828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 1125977980355641358) (lf 92919001325703)) (node (lf 2751782921) (lf 7527046284777389129752) (lf 2751782921) (lf 2751782921)) (node (lf 99135164195684672269221896) (lf 9150548923247225389096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 945844441561317384) (lf 16577781959) (lf 16577781959))) (node (node (lf 113811198828687) (lf 3473791) (lf 16509747220) (lf 113811198828687)) (node (lf 3288703017) (lf 8043492070646436053020) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 7896026214343152943150) (lf 14027399313) (lf 14027399313)) (node (lf 9298262528114529304756) (lf 115454224113684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026205551422750854) (lf 927836086473162787) (lf 9224119724561060380708) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 8043735265026314502172) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 7527109351664846848054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 1098969576328445985) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696870927) (lf 9150296708473952649232) (lf 9076743949046417866822) (lf 34636696870927)) (node (lf 401441) (lf 6641602578033813061672) (lf 401441) (lf 401441)) (node (lf 14832738461) (lf 9150548940839411433544) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 6125012661583527231496) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767399558) (lf 3440993) (lf 9224110705267177717774) (lf 7379454317793767399558)) (node (lf 12550791341) (lf 6862999526919656341528) (lf 12550791341) (lf 12550791341)) (node (lf 7181279243) (lf 6715425585324827770924) (lf 7181279243) (lf 7181279243)) (node (lf 16174915757) (lf 9395511308) (lf 16174915757) (lf 16174915757))) (node (node (lf 79724190736521) (lf 918841536031588368) (lf 7748371183765775745046) (lf 79724190736521)) (node (lf 31339638464533) (lf 6715389547731715719196) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929206032956583854226) (lf 9150548926545760272430) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117028513516142774) (lf 10805755926) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 32437673631771) (lf 963880284506996808) (lf 9002956954059747770404) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 7895963155152276619294) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 7896134305132256542774) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 16509747233) (lf 3219847) (lf 3219847))) (node (node (lf 8191075032088930599054) (lf 7896107262643771342864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 8043564134837543878696) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 1135019264740130892) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 9224119709167897591816) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9463472261) (lf 3350935) (lf 6125057699778824273932) (lf 9463472261)) (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 819747499614322728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 9298276037806919712880) (lf 1810649) (lf 1810649))) (node (node (lf 95118293049477) (lf 3178869) (lf 747680004065902612) (lf 95118293049477)) (node (lf 1548461) (lf 7600959361861928157208) (lf 1548461) (lf 1548461)) (node (lf 14832738445) (lf 7822320301741961707564) (lf 14832738445) (lf 14832738445)) (node (lf 1974449) (lf 738678859104550926) (lf 1974449) (lf 1974449))) (node (node (lf 1243039680132481045) (lf 107212585287704) (lf 7231862351899992031258) (lf 1243039680132481045)) (node (lf 65424633159703) (lf 8043591149838238384156) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 7822320306140008218676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979451) (lf 1157560354500165658) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 837756402579759250) (lf 5756068777307456864272) (lf 9076743931454231822374) (lf 837756402579759250)) (node (lf 16980091037) (lf 7896026205547059920926) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 8043699252721969889338) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 1098987168514752545) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 115458116829196) (lf 13356032135)) (node (lf 96218610196615) (lf 7527028270378879615000) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 7896125290236420390952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 725164211529007112) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3244411) (lf 1125990074983677972) (lf 25840603750411)) (node (lf 1433767) (lf 1080947481909264408) (lf 1433767) (lf 1433767)) (node (lf 5436448785) (lf 9150566939844758159404) (lf 5436448785) (lf 5436448785)) (node (lf 1675407238955171892) (lf 90170758299668) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118207768879239) (lf 107212987940894) (lf 134150754304026) (lf 118207768879239)) (node (lf 3825655861) (lf 9150422815860589019164) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 954862085505450036) (lf 119311441748119) (lf 119311441748119)) (node (lf 138004951417018) (lf 1157559255659610148) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 85837127663781805736230924) (lf 7379400270195359711248) (lf 137453047332946) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 8043708244528061857822) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 9298276008120105762874) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 76974940848136) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110510650499205) (lf 3162451) (lf 6051225688587089690638) (lf 110510650499205)) (node (lf 3288670217) (lf 8043555118842196099096) (lf 3288670217) (lf 3288670217)) (node (lf 114912455614601) (lf 981877086199955496) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121098281) (lf 1157560353292206088) (lf 8121098281) (lf 8121098281))) (node (node (lf 927837191354318991) (lf 684626310546522128) (lf 1107993268392067092) (lf 927837191354318991)) (node (lf 7583703057) (lf 711654511487467548) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846528083) (lf 7527172397661583638574) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 134148203487252) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210760) (lf 981891932828155950) (lf 134151425392676) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 8855419025868775440412) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 837769594705231926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893308837950) (lf 1125991174495322145) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882882575) (lf 7895981161854204739600) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 7600833269868454576168) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 1080973870188331080) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 90169080578056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106507) (lf 3539297) (lf 9002758783581515202574) (lf 106507)) (node (lf 1523884) (lf 7822230218754297856024) (lf 1523884) (lf 1523884)) (node (lf 7181393931) (lf 7600869300864496861228) (lf 7181393931) (lf 7181393931)) (node (lf 138554573095084) (lf 882782501436162060) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 114908697043081) (lf 963849490866135056) (lf 7305658333195195957270) (lf 114908697043081)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 1116988373556199470) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 891795194289332246) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 32437673615371) (lf 927853678659469347) (lf 107763280150566) (lf 32437673615371)) (node (lf 4094124061) (lf 7527046288075924013086) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 8043744286519220420662) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 17249026170) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 9150548910053085855760) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 6715425583125804515368) (lf 1630403) (lf 1630403)) (node (lf 778321) (lf 1135020364251758670) (lf 778321) (lf 778321)) (node (lf 3326247) (lf 134149546344456) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 13221601413) (lf 3473729) (lf 7748371178268217606156) (lf 13221601413)) (node (lf 125906229502117) (lf 7600770210677578252312) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9150422822457658785832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 88520082333708) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479523460) (lf 3162487) (lf 747682203089190932) (lf 774704907479523460)) (node (lf 11611185293) (lf 9298059816646293913624) (lf 11611185293) (lf 11611185293)) (node (lf 12322848423588720590862) (lf 7600977387255553949740) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846348531) (lf 17248141326) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836387863) (lf 878296495806578716) (lf 9076536759274302636058) (lf 47830836387863)) (node (lf 135802102669463) (lf 7379517370382741323804) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 900818889976905780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827243630683) (lf 11007172644) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981886983952621714) (lf 6641512492847125954576) (lf 9224480013630762303526) (lf 981886983952621714)) (node (lf 8523341883) (lf 7527109338470707314718) (lf 8523341883) (lf 8523341883)) (node (lf 999920078253867162) (lf 8043735281518988918842) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375377) (lf 1157562556476244038) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 7748515293456293724172) (lf 40134926016521)) (node (lf 819750800968704134) (lf 8043537104443686584344) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466157489704943750) (lf 8855364989270316662824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 747672307484598280) (lf 1876165) (lf 1876165))) (node (node (lf 9961593105863934074890) (lf 3441021) (lf 945847186716147732) (lf 9961593105863934074890)) (node (lf 105015105872015) (lf 6346391615862070296604) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 9298276000423524368428) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 1318932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782145171) (lf 900827139132686376) (lf 9224263834251578359834) (lf 118209782145171)) (node (lf 3825639449) (lf 8043681221830785957916) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 9150566944242804670516) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672658288700) (lf 1157562554194542628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990879889489084556) (lf 6346391609265000529936) (lf 7748524331441874059332) (lf 990879889489084556)) (node (lf 516145) (lf 8855419026968287068190) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 918844283602698312) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 7305550239107557474312) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001391241) (lf 3293523) (lf 9002704740385986658318) (lf 92919001391241)) (node (lf 92919941079177) (lf 6862972505321892069400) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 1116985075021316136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 197920146980904) (lf 88520081440780) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 26939175854093) (lf 878288798419763216) (lf 1126015363751493652) (lf 26939175854093)) (node (lf 16174686383) (lf 7379454319987958022172) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 9150485876150976970798) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 141303753916436) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119309428007049) (lf 954870335466537012) (lf 7748515306650433257508) (lf 119309428007049)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 8043681236124437119030) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 13154394180) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550765582) (lf 7379517363785671557136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 9297933724652820332584) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 7896161338824648720460) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 9076536749378697986056) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3260771) (lf 108861181181966) (lf 1155085)) (node (lf 11068316686594672459788) (lf 6863008534118911098904) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246157188956170) (lf 7379517379178834346028) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16175128783) (lf 1157540562351046668) (lf 16175128783) (lf 16175128783))) (node (node (lf 7674638256168252850312) (lf 702645107102547992) (lf 9224119716864478986262) (lf 7674638256168252850312)) (node (lf 134702591025317) (lf 774704906270769180) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 7822239241346715402292) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554777) (lf 1157560354231730198) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10404368998033204142090) (lf 112163273293900) (lf 135251071254566) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 6715398556030482104350) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 9298140897932261146678) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 945863679390810145) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 6198808653873847435288) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 7822230227550390878248) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056861) (lf 9298140915524447191126) (lf 1056861) (lf 1056861)) (node (lf 3391789) (lf 5682236762817187397644) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3457327) (lf 6051207673089068548108) (lf 1106053)) (node (lf 303139) (lf 7379400274593406222360) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 6863008542915004121128) (lf 117111747322053) (lf 117111747322053)) (node (lf 663585) (lf 1135024762298269782) (lf 663585) (lf 663585))) (node (node (lf 9887797112474236461066) (lf 3260777) (lf 7748515294555805351950) (lf 9887797112474236461066)) (node (lf 11879686309) (lf 7896026202248525037592) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493409292) (lf 7527109346167288709164) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16108011694) (lf 1125988426924900364) (lf 16108011694) (lf 16108011694))) (node (node (lf 115459056910483) (lf 783709901133471768) (lf 135249997512726) (lf 115459056910483)) (node (lf 134152768102564) (lf 6715425576528734748700) (lf 134152768102564) (lf 134152768102564)) (node (lf 102762974726248130400518164) (lf 7527109350565335220276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284664) (lf 10335821850) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 116561319805012) (lf 9076680881059448520742) (lf 120407194837147)) (node (lf 12685107373) (lf 7379508364282998194206) (lf 12685107373) (lf 12685107373)) (node (lf 8255135827) (lf 1135007170112225334) (lf 8255135827) (lf 8255135827)) (node (lf 3383707) (lf 1107993268392067105) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 7305658327697637818380) (lf 11208302727)) (node (lf 1026919682631049348) (lf 9297870665461944008728) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179225630408775) (lf 7822320299542938452008) (lf 179225630408775) (lf 179225630408775)) (node (lf 9445732885817342951584) (lf 1157502079175065608) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7527046286980976582788) (lf 3375481) (lf 1125984577425457172) (lf 7527046286980976582788)) (node (lf 11142112670088899641358) (lf 927825094578389016) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972559) (lf 7822347323339725979692) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867093) (lf 1098966829294845966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033067543) (lf 878304192522305566) (lf 7748380193164053757978) (lf 1252047979033067543)) (node (lf 855785096552431766) (lf 9150404801462079504412) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003799) (lf 918833288486420532) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067229403) (lf 882795695575695396) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 33537051025421) (lf 7895891089861657165840) (lf 137452107808836) (lf 33537051025421)) (node (lf 8523341871) (lf 8855274911780210950174) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 8855419042361449857082) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 1126015366369067090) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3260747) (lf 945833992576466958) (lf 84122371432583)) (node (lf 1384489) (lf 6715389545532692463640) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 954855488435683368) (lf 5973286983) (lf 5973286983)) (node (lf 2023655) (lf 1157532865501102088) (lf 2023655) (lf 2023655))) (node (node (lf 113810124972175) (lf 3383707) (lf 13288128532) (lf 113810124972175)) (node (lf 3288719401) (lf 7526983236581629083676) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 7822230230848925761582) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513076) (lf 108856349040660) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7896026205551489900690) (lf 878300894926897196) (lf 7748380198661611896868) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 8043708243428550230044) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 1116991672091082804) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599005) (lf 1157532867514368038) (lf 16980599005) (lf 16980599005))) (node (node (lf 17044242358287) (lf 7822131135164449013776) (lf 9224317900536851087428) (lf 17044242358287)) (node (lf 466993) (lf 9298275992726942973982) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 9150539933640156676168) (lf 16980353237) (lf 16980353237)) (node (lf 3277083) (lf 6051207670890045292552) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7305649321597894688782) (lf 7379382255801213173892)) (node (lf 828759099802173604) (lf 8043564126041450856472) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5302231051) (lf 7600842279266732589100) (lf 5302231051) (lf 5302231051)) (node (lf 16175112365) (lf 738678858970333196) (lf 16175112365) (lf 16175112365))) (node (node (lf 82209907429036952849072140) (lf 900799095143424016) (lf 6125057705276382412822) (lf 82209907429036952849072140)) (node (lf 16174686377) (lf 9297915703657241051164) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056162730178) (lf 8043735274921919152174) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 135805995245751) (lf 1157515274254319638) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878685320454280) (lf 107214598553654) (lf 9002902910864219226148) (lf 972878685320454280)) (node (lf 12819325083) (lf 6715371534432717832222) (lf 12819325083) (lf 12819325083)) (node (lf 8120901705) (lf 7896125297933001785398) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 17248698450) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 7527172381168909221904) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515681) (lf 7600842277067709333544) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 981896877409255500) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 7748380183268449107976) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 84671790792716) (lf 1597575)) (node (lf 1315075283132653602) (lf 9150287705672744402968) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 117111478853765) (lf 7896026211044618059816) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 9298276025712291807322) (lf 1827025) (lf 1827025))) (node (node (lf 95118293082253) (lf 3457393) (lf 9076743918260092289038) (lf 95118293082253)) (node (lf 11611185293) (lf 7379535382582227583000) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 837764097147093036) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 725164211931660302) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 9224480004834669281302) (lf 46732801187861)) (node (lf 65424767508519) (lf 7600869292068403839004) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 837768495193604148) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 1098966830100152346) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 1135026965952036954) (lf 9076689888258703278118) (lf 102815008776339)) (node (lf 16980091061) (lf 8043591150937750011934) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 9150485882748046737466) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326217) (lf 1157562556342026308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 9224119711366920847372) (lf 13355835527)) (node (lf 1324087979945549858) (lf 6641584554839210524696) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 127007486189767) (lf 900812292907139112) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 141296371138568) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3506553) (lf 945846087204503572) (lf 25840603766799)) (node (lf 11879702695) (lf 8855419023669752184856) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 8043744281021662281772) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 88520752545812) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118207768879251) (lf 963857187447529502) (lf 107762474844186) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 7822257242551085383708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 7896161325630509187124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138555311407290) (lf 945846092506480676) (lf 138555311407290) (lf 138555311407290))) (node (node (lf 85837127537679366701088780) (lf 9297843639466133225488) (lf 137452242026566) (lf 85837127537679366701088780)) (node (lf 12819325087) (lf 8043681222930297585694) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 9150666026733141884986) (lf 6241869853) (lf 6241869853)) (node (lf 3326229) (lf 1157562559697469558) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187370119) (lf 3457357) (lf 6124994650483552600078) (lf 110511187370119)) (node (lf 26940786647049) (lf 7600833261072361553944) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 963862687690440744) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1157540562082611208) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 3506559) (lf 16778215444) (lf 783713206245908614)) (node (lf 3288702993) (lf 8855148809891132719132) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 9150404811357684154414) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040562678857908) (lf 115459526115348) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 954870334929666092) (lf 107763145932836) (lf 1253401)) (node (lf 12416622761) (lf 954848891365916700) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 7822257256844736544822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243728991) (lf 1098969579348983846) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52228882915343) (lf 6715371526736136437776) (lf 9224317901636362715206) (lf 52228882915343)) (node (lf 1056817) (lf 6715389554328785485864) (lf 1056817) (lf 1056817)) (node (lf 16980353181) (lf 9298140907827865796680) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 84671522357256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793767399556) (lf 3473761) (lf 91268994875406) (lf 7379454317793767399556)) (node (lf 12483674284) (lf 7379508360984463310872) (lf 12483674284) (lf 12483674284)) (node (lf 7181393999) (lf 6862999537914772619308) (lf 7181393999) (lf 7181393999)) (node (lf 16980418733) (lf 10805673996) (lf 16980418733) (lf 16980418733))) (node (node (lf 114908697059469) (lf 927820693310300176) (lf 9076536757075279380502) (lf 114908697059469)) (node (lf 64325255864357) (lf 6862963500321660567580) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929206034056095482002) (lf 963865986225324078) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117028513516011702) (lf 17248206870) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50029859676187) (lf 981894683016511560) (lf 9076743930354720194596) (lf 50029859676187)) (node (lf 1548349) (lf 8043537107742221467678) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 8855364996966898057270) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 16510099574) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104918) (lf 8043681215233716191248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 8855220874082240544808) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 9150666037728258162766) (lf 14966972575) (lf 14966972575)) (node (lf 3227943) (lf 107761266884616) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 11074084997) (lf 3375425) (lf 90169349013516) (lf 11074084997)) (node (lf 99517145063557) (lf 6641539518842936737816) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 7379535391378320605224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 1117024657439916144) (lf 1810641) (lf 1810641))) (node (node (lf 112710479093893) (lf 3277173) (lf 10066509844) (lf 112710479093893)) (node (lf 1417357) (lf 7822320290746845429784) (lf 1417357) (lf 1417357)) (node (lf 990906280989720716) (lf 7896107278036934131756) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577896691) (lf 747686058359308302) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039680132513813) (lf 711654505380560924) (lf 7305649328194964455450) (lf 1243039680132513813)) (node (lf 93696104730989123407757334) (lf 9150395794262824747036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990910679573217476) (lf 7896107282434980642868) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727732002907) (lf 747687700647411745) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981871590655615122) (lf 5829855753602429288464) (lf 9224317884044176670758) (lf 981871590655615122)) (node (lf 1564735) (lf 8043600158137004769310) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 918836587021303866) (lf 138003676356763) (lf 138003676356763)) (node (lf 3162383) (lf 1107994370789785670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3260743) (lf 134149814779916) (lf 1122313)) (node (lf 127005875314855) (lf 7600815246673852039192) (lf 127005875314855) (lf 127005875314855)) (node (lf 7896134315035445444742) (lf 8043699242826365239336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990851) (lf 738665108095639560) (lf 1990851) (lf 1990851))) (node (node (lf 43433863667727) (lf 3375485) (lf 11140382740) (lf 43433863667727)) (node (lf 12819226767) (lf 9298275989428408090648) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 981879285223211052) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028083) (lf 141298250317844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782161559) (lf 878296496611885096) (lf 135250265948186) (lf 118209782161559)) (node (lf 3825655833) (lf 9297996768450533867548) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 8043744285419708792884) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 1107975679092113444) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 7600761199080276983824) (lf 135256305746036) (lf 103914386186381)) (node (lf 860289795624386718) (lf 8043735266125826129950) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8389369933) (lf 1116994970625966138) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 6051171642093026263048) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325701) (lf 3195219) (lf 6125012664882062114830) (lf 92919001325701)) (node (lf 89462576903014139050622984) (lf 774702707247513624) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502125705) (lf 9298239969427482083368) (lf 119310502125705) (lf 119310502125705)) (node (lf 7583899689) (lf 1125988426656464904) (lf 7583899689) (lf 7583899689))) (node (node (lf 927837191354310790) (lf 878285499884830736) (lf 1126007667169984532) (lf 927837191354310790)) (node (lf 11879702701) (lf 6346436651858344083484) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 7600959373956556062766) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440148023) (lf 134151224066068) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107194376) (lf 878301994975412276) (lf 135250937036836) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 9150566931048665137180) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 7600959378354602573878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105473) (lf 1157562554328760358) (lf 2105473) (lf 2105473))) (node (node (lf 86441664234464075638292494) (lf 6715398548333900709904) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564849) (lf 7822194198753371848744) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 9298276015816687157320) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 7231862342004387381256) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812062219) (lf 3162467) (lf 9076545759876487626766) (lf 1812062219)) (node (lf 1523886) (lf 7896017195049270280216) (lf 1523886) (lf 1523886)) (node (lf 1486246157188972620) (lf 7822230229749414133804) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 131956697825452) (lf 1157532865769537548) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 114910844559497) (lf 981863889644052496) (lf 7748380190965030502422) (lf 114910844559497)) (node (lf 11363464596172608667668) (lf 7895981168451274506268) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 64327135158293) (lf 6863008549512073887796) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1157533965952270358) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659787) (lf 954875284275494988) (lf 108862791794726) (lf 50029859659787)) (node (lf 8389107771) (lf 7600833264370896437278) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 8855401025763917086774) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 891820483057057825) (lf 3318163) (lf 3318163))) (node (node (lf 270367) (lf 1080943083862753296) (lf 270367) (lf 270367)) (node (lf 1728707) (lf 7379508369780556333096) (lf 1728707) (lf 1728707)) (node (lf 778273) (lf 1080980467258097748) (lf 778273) (lf 778273)) (node (lf 3424553) (lf 135249057988616) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13221798021) (lf 3506497) (lf 9076536751577721241612) (lf 13221798021)) (node (lf 125906229436549) (lf 7895918115857467949080) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 9297996775047603634216) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 10805583892) (lf 2105561) (lf 2105561))) (node (node (lf 918820095555379332) (lf 3211639) (lf 10334978068) (lf 918820095555379332)) (node (lf 12684992653) (lf 900803496814116888) (lf 12684992653) (lf 12684992653)) (node (lf 14027448519) (lf 7822338316140471222316) (lf 14027448519) (lf 14027448519)) (node (lf 16577880275) (lf 882794047180668942) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447000599) (lf 878300893853155356) (lf 9224110711864247484442) (lf 47832447000599)) (node (lf 105015642742935) (lf 7527091322972686172188) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716100) (lf 7600977391653600460852) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243630651) (lf 11006910500) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1286173) (lf 7379382255796850196496) (lf 108864805060676) (lf 1286173)) (node (lf 4228309039) (lf 7600896314765679738910) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675162) (lf 954865384040333370) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408145) (lf 1098993765584617505) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 738668406630416398) (lf 40134926082057)) (node (lf 1035927981531660455) (lf 9297915701458217795608) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 9150512894450206359592) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 747686057956655112) (lf 1876133) (lf 1876133))) (node (node (lf 9961593105864873598986) (lf 3473789) (lf 1098969576328445972) (lf 9961593105864873598986)) (node (lf 12819226791) (lf 6641539521041959993372) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 1135001672554086444) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 2105364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118208171532423) (lf 918841537642201128) (lf 9224480007033692536858) (lf 118208171532423)) (node (lf 8120639541) (lf 7822338307344378200092) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 981883683269722164) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227422780) (lf 11141390374) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 990895282853224602) (lf 6715326490739862650896) (lf 9002902928456405270596) (lf 990895282853224602)) (node (lf 516129) (lf 9150566932148176764958) (lf 516129) (lf 516129)) (node (lf 14832853197) (lf 8855365006862502707272) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 693629111150739464) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3342675) (lf 9076491716680959082510) (lf 110511187435657)) (node (lf 97318121824393) (lf 7379481339386699038744) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211819656) (lf 1134999473530830888) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 197919609782312) (lf 141296639574028) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 26939175854089) (lf 756683904920084496) (lf 1108019656671526932) (lf 26939175854089)) (node (lf 11879686313) (lf 7527028272577902870556) (lf 11879686313) (lf 11879686313)) (node (lf 118211795902611) (lf 900815591442022446) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775538391) (lf 137449758998548) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 828750302635278472) (lf 981891933230809140) (lf 9002893903664964468772) (lf 828750302635278472)) (node (lf 11585104751533025091610) (lf 1080949680932519964) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401625) (lf 8855337975369133785142) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 17248583748) (lf 1056881) (lf 1056881))) (node (node (lf 87421577519247) (lf 7896026197850478526480) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 774711503340535848) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 8043735291414593568844) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 9224110701968642834440) (lf 3522847) (lf 3522847)))) (node (node (node (lf 24740957921293) (lf 3309923) (lf 115458251046926) (lf 24740957921293)) (node (lf 1351112876781576228) (lf 7379517368183718068248) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1486246157188972554) (lf 7527091331768779194412) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16175128751) (lf 1098966829160628236) (lf 16175128751) (lf 16175128751))) (node (node (lf 7674638256168252833928) (lf 878287699444989976) (lf 107762206408726) (lf 7674638256168252833928)) (node (lf 134702859460773) (lf 6641611578635998052380) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045589) (lf 7896026217641687826484) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 738678859909857306) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10404369013426366930954) (lf 963883575726948387) (lf 137450094542886) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 6862972508620426952734) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 981884782781349942) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 945863682545041476) (lf 3449251) (lf 3449251))) (node (node (lf 1319071) (lf 6346382606463792283672) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 7896017203845363302440) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761889) (lf 981902374967394390) (lf 761889) (lf 761889)) (node (lf 3440941) (lf 6124958620587021942796) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 1204357) (lf 3506479) (lf 6124994649384040972300) (lf 1204357)) (node (lf 319523) (lf 7526974227183351070744) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7379517376979811090472) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 9150666044325327929434) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9887797121270329483274) (lf 3309929) (lf 7748524301755060109326) (lf 9887797121270329483274)) (node (lf 11879686285) (lf 8043600154838469885976) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 7822257251347178405932) (lf 14027432133) (lf 14027432133)) (node (lf 131956832059566) (lf 88520215658510) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 137449020801046) (lf 29139004497941)) (node (lf 134153036538020) (lf 6862999529118679597084) (lf 134153036538020) (lf 134153036538020)) (node (lf 119311307530437) (lf 7822257255745224917044) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812229816) (lf 17248239642) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558611) (lf 981902379597906006) (lf 9224254833649393369126) (lf 102814874558611)) (node (lf 12685107357) (lf 7527082316872943042590) (lf 12685107357) (lf 12685107357)) (node (lf 6107586587) (lf 7896107285733515526202) (lf 6107586587) (lf 6107586587)) (node (lf 3178761) (lf 1107993271278157892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 7748380185467472363532) (lf 13355786375)) (node (lf 1368103) (lf 711652312464211992) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 7896107275837910876200) (lf 179226167279687) (lf 179226167279687)) (node (lf 876579) (lf 725157614459142152) (lf 876579) (lf 876579))) (node (node (lf 1171471) (lf 3408249) (lf 11006148628) (lf 1171471)) (node (lf 11879702695) (lf 954846692342661144) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378695822) (lf 7896161321232462676012) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867061) (lf 1157559254183215118) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033116695) (lf 900827138461597726) (lf 9002758790178584969242) (lf 1252047979033116695)) (node (lf 1107989974287311014) (lf 819740902544556060) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907527) (lf 7822347327737772490804) (lf 65427317907527) (lf 65427317907527)) (node (lf 139105067229371) (lf 1157532867380150308) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 51129237069837) (lf 8043465042451602014224) (lf 115462009143366) (lf 51129237069837)) (node (lf 8523341855) (lf 9150422816960100646942) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 9150566947541339553850) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 1157562557281550418) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 1098956382188765198) (lf 92918464454791)) (node (lf 22542605918217) (lf 6862963498122637312024) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 8043744278822639026216) (lf 4899528713) (lf 4899528713)) (node (lf 1892551) (lf 891801246032773128) (lf 1892551) (lf 1892551))) (node (node (lf 113811198713999) (lf 3408255) (lf 14093533204) (lf 113811198713999)) (node (lf 3288719377) (lf 7822131141761518780444) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 810743598894448686) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618382004) (lf 108862456250388) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7896026202252887867526) (lf 900827139401121836) (lf 9002758795676143108132) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 9150512887853136592924) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068439) (lf 1135006070600597556) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549853) (lf 1157533967026012198) (lf 16980549853) (lf 16980549853))) (node (node (lf 34636696870935) (lf 7895918111459421437968) (lf 9076897070334237114436) (lf 34636696870935)) (node (lf 466977) (lf 1116979577463177246) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 954873080621727816) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 82472499068936) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7748371179367729233934) (lf 7379454313395251101828)) (node (lf 828759099802173576) (lf 783709906502271000) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7181393997) (lf 7822203208151649861676) (lf 7181393997) (lf 7181393997)) (node (lf 16980517069) (lf 1157515273583230988) (lf 16980517069) (lf 16980517069))) (node (node (lf 82209907429036952849072136) (lf 900827137522073616) (lf 90170020102166) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 756690507761254428) (lf 16174686353) (lf 16174686353)) (node (lf 8043744303020015894674) (lf 954858786970566702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 135805189939383) (lf 747686058896179222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269787) (lf 981891933633462330) (lf 9076689887159191650340) (lf 1269787)) (node (lf 16845889723) (lf 7379454321087469649950) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 8043699250522946633782) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 16375881844) (lf 3187075) (lf 3187075))) (node (node (lf 122606218043535) (lf 7600959357463881646096) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105529) (lf 7822203205952626606120) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1080976069211586636) (lf 14967070879) (lf 14967070879)) (node (lf 3326245) (lf 9002758780282980319240) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 9002704739286475030540) (lf 1597587)) (node (lf 1315079681179164706) (lf 702645113209454616) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 125907571875973) (lf 8855256902879259574312) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105567) (lf 1117012562812010586) (lf 2105567) (lf 2105567))) (node (node (lf 112710479126669) (lf 3482023) (lf 9076897040647423164430) (lf 112710479126669)) (node (lf 1417381) (lf 8043618169236979400728) (lf 1417381) (lf 1417381)) (node (lf 121509793800333) (lf 7527172396562072010796) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200477232) (lf 1157509776159227918) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1243022086335823893) (lf 963877532842246168) (lf 6125057707475405668378) (lf 1243022086335823893)) (node (lf 65425170161703) (lf 7822230220953321111580) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771141) (lf 7527172400960118521908) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979499) (lf 1157559254988521498) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073901723) (lf 131954482593904) (lf 9224263840848648126502) (lf 120409073901723)) (node (lf 12684992669) (lf 6863008537417445982238) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 9298059835337991585850) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 945864784204152902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 107761535320076) (lf 11208417415)) (node (lf 1324087980348203042) (lf 6715371531134182948888) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 113812943986823) (lf 7600977385056530694184) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 725162012505718792) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3187075) (lf 1098968476816801812) (lf 43432789811215)) (node (lf 12819226791) (lf 9150566928849641881624) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 963864886713696300) (lf 5436448841) (lf 5436448841)) (node (lf 1675407239156768820) (lf 141297310679060) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615985504407) (lf 963877533244899358) (lf 108861986488346) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 8043618171436002656284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748167) (lf 8043735278220454035508) (lf 119311441748167) (lf 119311441748167)) (node (lf 138555311210682) (lf 1098968476816801825) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 85837127663781805736280084) (lf 5829873768000938803216) (lf 134154512400466) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 8043699237328807100446) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 9298239979323086733370) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 630578715964833800) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261111943) (lf 3490125) (lf 82472901722126) (lf 110512261111943)) (node (lf 3288670245) (lf 7822194189957278826520) (lf 3288670245) (lf 3288670245)) (node (lf 119310502125765) (lf 9150566937645734903848) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 1098966828892192776) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764486) (lf 3539327) (lf 891820483057057812) (lf 927828394321764486)) (node (lf 3288670225) (lf 9150296715071022415900) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 7822257252446690033710) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 115457378631700) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 981891932693938220) (lf 108862657576996) (lf 13745439023113)) (node (lf 12416622745) (lf 8043744272225569259548) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 8043618185729653817398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186634616894) (lf 1157559255793827878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431771) (lf 7379454313390888255504) (lf 9224480031222948347974) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 7379472340983537303592) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9298154428528259072156) (lf 981894678385999944) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440925) (lf 7305604282303086018568) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 7305658328797149446158) (lf 1006739467)) (node (lf 12483674284) (lf 7527082313574408159256) (lf 12483674284) (lf 12483674284)) (node (lf 6107553803) (lf 7379508371979579588652) (lf 6107553803) (lf 6107553803)) (node (lf 16980222125) (lf 9396297740) (lf 16980222125) (lf 16980222125))) (node (node (lf 97316511015049) (lf 954842291477176336) (lf 91269531746326) (lf 97316511015049)) (node (lf 33538661720085) (lf 7379472334386467536924) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 9150666020136072118318) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 882794047717539862) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029725442059) (lf 1117002666804314147) (lf 9224317882944665042980) (lf 50029725442059)) (node (lf 4094124085) (lf 6420241643651337650206) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 9150512902146787754038) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 17248993398) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104910) (lf 900799098767605776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 9297942731852075089960) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 1080977168723214414) (lf 778333) (lf 778333)) (node (lf 3260711) (lf 108860778528776) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13221568645) (lf 3408193) (lf 7231862344203410636812) (lf 13221568645)) (node (lf 125905424130181) (lf 6862900447727854010392) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412634141899923931268) (lf 8043618178033072422952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 1135039055949430896) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835717) (lf 3309941) (lf 1107967979624251412) (lf 112711552835717)) (node (lf 11879686285) (lf 7896107267041817853976) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 8043681230626878980140) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1157516373229092878) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 878288799225069596) (lf 7748371185964799000602) (lf 1237015)) (node (lf 101717107859607) (lf 810733703289798684) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854716114) (lf 8043681235024925491252) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732002875) (lf 747687708901818404) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983952629915) (lf 6198790635077291409424) (lf 9076897053841562697766) (lf 981886983952629915)) (node (lf 4228341815) (lf 9150404802561591132190) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 7896134307331279798330) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211535) (lf 1157560357452955718) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 135249326424076) (lf 22541666230281)) (node (lf 127004935774343) (lf 7822176175558769311768) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486430125394151096454) (lf 918826691416653864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 133056343867586) (lf 738678858701897736) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 9961448981879765196810) (lf 3391869) (lf 882796790993436692) (lf 9961448981879765196810)) (node (lf 1564847) (lf 1134990677437808664) (lf 1564847) (lf 1564847)) (node (lf 5436416017) (lf 9298239971626505338924) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 91270269943828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 878300894658461736) (lf 137449289236506) (lf 100615985488019)) (node (lf 8120639543) (lf 837755301054070812) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 963869284760207412) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020102025499227619420) (lf 1157560355171254308) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506572230797) (lf 8043483056850111528976) (lf 137455329034356) (lf 121506572230797)) (node (lf 516157) (lf 8043744273325080887326) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1135009369135480890) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 6124958618387998687240) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370117) (lf 3227987) (lf 84671925010446) (lf 110511187370117)) (node (lf 97318121824421) (lf 6641611576436974796824) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 1080956278002286632) (lf 114912455598217) (lf 114912455598217)) (node (lf 8120770601) (lf 725157614727577612) (lf 8120770601) (lf 8120770601))) (node (node (lf 1187857) (lf 702640709056036880) (lf 1098987168514752532) (lf 1187857)) (node (lf 11879702697) (lf 6641584557038233780252) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 7822320302841473335342) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 141303619682324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462601) (lf 900827139937992756) (lf 137449960325156) (lf 101715094462601)) (node (lf 16711622809) (lf 9298140883638609985564) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 7822320307239519846454) (lf 1777753) (lf 1777753)) (node (lf 1056895) (lf 13153894433) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798358) (lf 7379481334988652527632) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 7895981175048344272936) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 1117002667207360584) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 7305649318299359805448) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122891) (lf 3195235) (lf 9224119712466432475150) (lf 122891)) (node (lf 1417261) (lf 8043591147639215128600) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627594) (lf 7896017206044386557996) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 138554572898476) (lf 891801246301208588) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 6493974569610265067656) (lf 1116971880478433296) (lf 9002758787979561713686) (lf 6493974569610265067656)) (node (lf 11363716799950966136852) (lf 8043555121041219354652) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327403610181) (lf 7379517383576880857140) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147509) (lf 1157540563022135318) (lf 8121147509) (lf 8121147509))) (node (node (lf 50031738740763) (lf 963882483530252364) (lf 115459861659686) (lf 50031738740763)) (node (lf 4094074925) (lf 7822194193255813709854) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 9150548930943806783542) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 891820487016497220) (lf 3326211) (lf 3326211))) (node (node (lf 270365) (lf 1134986279391297552) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 7527082322370501181480) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 1117009264277127252) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 137448081276936) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 882795696314450053) (lf 3522881) (lf 9224110704167666089996) (lf 882795696314450053)) (node (lf 1026919682631073957) (lf 8043492068447412797464) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 47834058006599) (lf 837761898123837480) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 141303753916449) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648401540) (lf 3252619) (lf 891797393312530452) (lf 918828891648401540)) (node (lf 1433647) (lf 918817895323631640) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 7896125292435443646508) (lf 14027448463) (lf 14027448463)) (node (lf 16846315731) (lf 1157532865903755278) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 91269800181786) (lf 47832447049751)) (node (lf 135802505322663) (lf 7822239228152575868956) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 7822338320538517733428) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 17248321572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15944730714125) (lf 7526956208386795044880) (lf 115461874925636) (lf 15944730714125)) (node (lf 4228309023) (lf 7822257243650597011486) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051418) (lf 8043744288718243676218) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3440913) (lf 1157559258746617938) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188972293469110281) (lf 3162443) (lf 747675606019375118) (lf 1188972293469110281)) (node (lf 1035923583082487942) (lf 756688308737998872) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 927833890671411240) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 10805641224) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387271) (lf 3506557) (lf 1107976775717404692) (lf 96216999387271)) (node (lf 11745419407) (lf 6715326497336932417564) (lf 11745419407) (lf 11745419407)) (node (lf 16174948559) (lf 7379508373079091216430) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 107756703195156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782210711) (lf 954870334661230632) (lf 91270471270436) (lf 118209782210711)) (node (lf 3825541145) (lf 7896125283639350624284) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 9298239976024551850036) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498824769596) (lf 17248337958) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414157133615939724) (lf 6862900443329807499280) (lf 9076689904751377694788) (lf 8117414157133615939724)) (node (lf 499769) (lf 9298140884738121613342) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 9150512912042392404040) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 738665108095533064) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3391829) (lf 9224065669270903930894) (lf 110512261177481)) (node (lf 97318121808009) (lf 7527055291976643887128) (lf 97318121808009) (lf 97318121808009)) (node (lf 972891882211803272) (lf 6641611587432091074604) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 197920146653224) (lf 725162012774154252) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 26939175837705) (lf 878294295977984016) (lf 6051225692985136201750) (lf 26939175837705)) (node (lf 11879686289) (lf 7822176177757792567324) (lf 11879686289) (lf 11879686289)) (node (lf 133605361361107) (lf 7822338317239982850094) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775538359) (lf 141304022384660) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 972865490711134344) (lf 107214464335924) (lf 9076680879959936892964) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 9298275991627431346204) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 9150485880549023481910) (lf 5973385289) (lf 5973385289)) (node (lf 2105597) (lf 13288874054) (lf 2105597) (lf 2105597))) (node (node (lf 122606218076311) (lf 9150404794865009737744) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548449) (lf 6715398561528040243240) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 954875279644983372) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 91268592222216) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42333143965709) (lf 3342691) (lf 134149948997646) (lf 42333143965709)) (node (lf 1351112876781576204) (lf 7527091320773662916632) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1679437) (lf 7822239236948668891180) (lf 1679437) (lf 1679437)) (node (lf 16174932143) (lf 1157559254048997388) (lf 16174932143) (lf 16174932143))) (node (node (lf 10403111059) (lf 711652306357305368) (lf 108861718052886) (lf 10403111059)) (node (lf 103366442524836) (lf 7379481341585722294300) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135043605) (lf 9150404814656219037748) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 1157516374034399258) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10404369013426501148682) (lf 963886881576763476) (lf 7305793449980110340134) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 8043564129339985739806) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 9150666024534118629430) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 1098986069003108385) (lf 3482023) (lf 3482023))) (node (node (lf 1319069) (lf 6420169582758764707864) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 8043591156435308150824) (lf 178125984563269) (lf 178125984563269)) (node (lf 729169) (lf 9150666042126304673878) (lf 729169) (lf 729169)) (node (lf 3457325) (lf 78074720927756) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p31504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36161bd873e9b07229c6c0c8b9116d0fee1fd882d0fce0842609c7e51057219441549658ec2360c3b18d8112ca1d7c310861d0ca619446098d612586361431c86990ce619c436192c7080a11626c2c7611b061d7c6c287631b02194c60983e7259a19cc92a92c8a59b1d846c1875f1b0a0f9c1f0863d06024b2668092c58d4e3da2961c7631b021d846c186511ac21d7c96192c50ce619c496484050ebe36143b08d831ae21a947b452c98ec636043b08d830ca6304c1f383e125924b2e1098308a58b4b0c3b08d830ebe361430e86170c76144c6b886a51f3e4b147c147bf8f061efa964c7611b061d7c6c28d010d4e3e7c30e86170a263e0c6b892c589e63b5a961c7630ebe18e433992c525854b1e3b0875f07d60f9c31b86c50c9e084c13252c38c3a185c28a87611b061d8c6c0865318261d7c1f383e125854b163b1875f0c7219c43398d810ec2360c3288d610ca6304c1f383e1080a4b0e36692c184260bfa76dc6f71db54afe91e88a6a57b0ffc411c629104622bc43a52bb8ec61d7c31e8672a57318741f683e702c2008c0b252b78c2e0fb41f081c090b30f841ec87c106d520c634f88308ee3000c42c888b0ee14ad63228682a5671d8c3af86830c621cb2958c64725314abe0ee8194a55b188430e801b0026117a3c3c8af0f0d08be3f5822e90631d7c39585970f811fce3f98831084d4aae29f9298a55300c494c52a782060042952c2f304214a8695092a38ec61d7c33852a18ec64a7e3158682a53b0b74109826295f34a741ba837115f14a76576837f16694a6e3ad855b0ba6181a94cc3f30875354e93981b2964f1b543688b271aa605c46be529787b2183c0f74187830e004294ac1ff037921be303886f0a094a4630392910e9d4a4e30392412523230c433528f83fe0e1c1d483eea5074a0c2cd528d8d2e18da945c5730a2d39d67388e7507dd4a2620285c309294a1e2dd85bd08353ad675a8eb307dd4a1640b83cea4f712f493d8624a507139c274869f0b3d4a061f88418a4cf499c1e7527f842609a293ec6950dd549ee22784a68de30fcc21780108ddb1bb431886f0a4f318d400852778f0621ca93ac231064949ce30387cd117221a25efcc13074a2f7a280c5a70a01494692881aaa4e30f3c13d926f902e49b645c87fa8a03174c28042f5872e0bd2280c55909a2181c280886f90d2217e45c885e8f031e044378606a4d7182c253484f8b6a0a0c242880110e2213a934c3330dae0f3c9209267902a230e46288c28f5f22c43d7525d8b0e45ba17ac36f06660f3c92e82f4a4cb22e4405526384ce00cc22e526185f2497e1e7925d901622e440b47c3913e1f0a793cf271e460fba92dca250d4e288a733c2dd0716084c732ce671cca0fba92cc201249a18741f752578d3618da92ac21307160c020aec20102b907a60fe81e8a4a7101422f52518fa60f3c3c0881c9d733adc75c83eea49f07f41008a10a49b08040b1524b9086215a924c6470c6d491e32286368fdb1fb444f8798a48b1d5c2ed8752a4871914379480f918a203a219c3f3086549063ab8752a47f1d642dc83cf0366205c91ec8b90f9948ee42b88b3913e22ca91cc28d013548de320863698331fac115487790ee18a23d8c7ef0e43222c3d8471b8c420fb41f5809101f11c5e3af871b0e2e1c743908e10982b1d8c3b08c1b182a194460c471b8ebe1c6c6d587151b6d1c6e38d870f1b5120de4328836a44347fc3f44dff8ec61d846ff47798ef21fca418c77910711f06113875f0c2e183c3e0869b0c8a1cac903859a8ed71dac41884288f83089c3b1875f0c2e183c1f683e707b20c9c910862b0c5a1a0c342872b0e5a125c14f857f06b60ae40f78f071d3601d42cd92371dda07140bf80bd0f821e5e4588796a46f18843078101094e48d629f8031029548ce00a8220a46308ac41b88650fe148be3b88002a457005c0084d7f8ec61d8432a86571afd37fe32a86571bfd48867b78f070ec61d7c9108f6507ea1a7c395872d0afe01e431b86472456487c344522b9ec20fd4310860f092e129c91588410ed620c42128429087e111c2958f5d1c823bb400b8021245b0404008522b8ec61d7c23b847f0ce1488691084cf0c2e183c2cd52298a42489e214922589b2488e41888b110a948863b1875f0e5e1cac3188685243f09ac3394843913e210a90ec4030ecf208c3b387658eca000a90dc5871e0d1f9e3bc87e6a43347b442951e580e2479290bc3e707c20c0a906c7630ebe48328f3c00323ce08423d3c8af0f4d4856038819f02f9484e011801090b7219442d487b90f618a2908c62909ae21ee43d920f91162162906c28f0ce51fae31487eb116221da905c2490459482600d8010a40f1d841f383d90dd21bac2a08324a40b042c76b5203833e0452900c87b0c5147fe45787de8f1f22bc3c7476d913e1db28fec04901f547ee075802101a133ce36b8cf29be31b546f851f9a3b211f2423c865108d47de1248f26a3eb0924799476f88f6210c3b791f38eda000a8ecd1d9108547c68ed8840a3df20fc8f6c8af104547ae3b0853d0dd11dd6314887d0ee71dd43b98002a3d300a400851e78fbe22bc3b251e5833e02228f1c0210021478621491df90621dac3b4c7690005477643b91db916220c28ecc76f10f321e431451d791621faa8eac76305661a128e9c207045d) (ReplayFast.packedGroup 6 0xe042dc92f7156608cc351810103f201ec3aa860f0f9a22dc0d8873b02da1c342ce8e0a84671d7c3b18e170ec2385430e861707da0f9c1f0810101fe0c0c28b81bd1a8237d496b86a71dad038e3fd80c10ec64bdc559898f07ce0f84071801104662c9c18187630ec21d7c30e860f07ce0f643208ee5064a1b0c4b2811d1c0213742a692e70a9d2c9e3b187610ebe350459386411dca1b12593c75f0ec6385c3b092c51c2908ce3b1875f1c2e1d8470a92631a821a9c7b492f701c61d8c55982330182263c3fd801124c63ba43b08e150ebe187430b83ed07d60f9c1f083d90d8e3b94362862b0c7e099428a806309c2040c26e920701d61cac0de836b1c020c947478b271d553ba63af87631c2e1d8470a8d410d4e2acc310861d07d60f9c1318c57257637bc3638ee50d8a102c22f4ee58ec6187430783e707b21a5434c832d0a9e4c0a718c11d1c0137be7a78f33048e39423fdc3eb07ce00640098263255a4aea11bcdf5240a3502119c0e30ec64bdc559860f07da0f9c1ec80a703e24c2c5e140e3846e0f6407187630c1e0fb40f88bc30ec2385497b8ab3068615a40fc8755006a054c3db87b90ef61df43fd8819046638c477283cf052a37ba772c75f0ec6385c1f383e106f60bfc6a04e3187ce0f641cf93089bdf1d8c65c83eb07ce0b2c1328c56846f38c4774876307d60f9c1338236850349bc1e7427b8ec6191c34242378496315a119c76300f61d7c70b8209051a32e41bf828081c70ae43b18cf10466029c3b087631c2a4bdc55983430ad207e403d803501d6054c4fa87b9058e1df43cf80e2846708cc1468270846738c4774876307d60f9c1318ee5048e315a060c763046603043b087631c2a18841f683eb01f6012402392da84671d8c4fa8def0466013c6e984b7004a00d41f583e704ca08243b192f7156607e403d875f1c2e0a3465c837f059a09ec07487fb11721e72119cdef0ec60fac1f38267046608dc3424def8ec627d4005800525ee2acc0fc807b18ae00dc16792ff25764c343be879f01d2038c25680a71bde1bc4980530d806e1d843b18e15068615a40fc86210c3a1ee40a9811708ba002c00287630c1e0fb41ec86f1005a37bc71481f1015e2f0a97fc76313ea315c16792f7156600dc3b08e15068615a40fc807b0c1e0fb41f383d90042008c013802503e22f0c97f80e90f3e1df43dc815326170464984c32512c94bfe3b1862125fd4c1e0fc815501d24c163dc88ab0f3d4c0e700811d12c94c063b1862107d60fb407d89f525ff183c25684a71bdd4bde95c92f525ee4bf63b187611c2a04b409592fb9c02259437686d51edd4bde97b92f98ec6263c00852f78c3a0fb41f3801302c94bd61f683e70c3a0582939d27303614b8643887bca5bf0e7c1e74f79870206ca6c2c6a71b0939069708e41088e3de296dc76325b6194496f52db8ec64b6c6e952f387d60f9c93f4867a5da219a978c60725df1ee4455886a8eff1dfc3d052ed918a1f52975c1551bee06ca44ec8b111394ba61028f1ea5cf1d8432586eaa5cb190436252e38ec20f9c1ec8325064e1a5432585490dd14b862248e40a5bf195c62b52dd8c82088a96dc65318594b6622f92d58ca23762969c6d51c01030605f80c10d114aee3b187611c2a315c32b8dd2a4cb1b5477d52058d4e4812931c3e707c20bfa8eec7830f4910862108e49a3ba18a2722c7610ebe187430b86c50d8e1a6428a4de985f249943db4de78c4218741f583e7009e498a4bcc3690f810fee43a86288437380c72482e90ebe1d8c33b827712f21d846f48deb1bce188430e861704361a946ef8e45254618ac316863b0a261bdc3288dbb08b247ac7c483fb1e6d39163af8763051e19da10dce490ebe1d8c33b89790ec237a46f38e45043619c2724c75f0ec619dc4bc87611bd237ac6f38d251c061a9c1478e458ebe1d8c33b82771e664a8c31d8f830ca2194c1ff8c130419380e3b1875f0c7219c26fbc7cd11721eda446c77f111935163518308978f0f9c1f083088d9b259408c87630ec22f1c6a2811712ca047430783ed07b207c40f686cd1c061ae46fb4e419c9210fc7224df7822e4b4c3b0861d0c1e0f9c1f082ff257637dc37586ed0c9639042a64df7a5a637dc720c103002200847204df78ec61d8430e860f1bed20f6447883c9c07045c3b187610ebe187430786390d8a1a5434c8df78a9e38043288e028d9b259408e81170ec21d7c6fb92d50d8f1b3431686c69bef1d8c3b081091bea19446fb52d587ce0f8417f87630ec21d7c30e86170c1e0fb41f086410d861a5434c854f16a2070414d86729a8b045c4b281190c1e0fb41ec92d51a8a07c296bc10b02122c5a6a2c3e707c20c0c6a252d38c3a183c1f983f50a9a262a95dc219257535164b2811702324b4c1ec860f07da07b496b87610ca237dc0858d44a5af1d8c3b0875f0c2e0fb41f383e1131e385c70a8df50d4a042c0848e511a822d7401083090382060400c8010a5a7187430b851d0a2e183c1f683d925aa4b4c0f852d58ec61d845e3cbc30ca22f1a969c60f07da0f640f6810307e21d8c1f583e725aa194432b92d318ad4b561f887630ec20fac1f38e150caa316c969d2d10056004400e801704d14b461f583e704ca099c967c01523c54b3607f8010a5931a6431b52c784ce00cc32792c38566090a92ad1ed105d)) (q (ReplayFast.packedGroup 6 0x1a8c0608f7900fe086c06d8df50c3a494a060c76301b637d431083eb07da025407e89f510961d7c70b85b90c3a185c060851d07ee101410d807f09661212094c76300aa1dec45b875f1c2e0e042dc87550e7d03063b183ed07ce18740b28ab3020e350431083eb012a03f44fa8dd325760304109807d1971038e6e987630c420fac1f6809501fa27d430e83e702ca38b401c8ab281b71d8c45b875f1c2e0e042dc87611c2a1d54352873e81831d8c31083eb07da025407e89f50c3a0f9c712803902ca2aca02ac75f0ec6385c1c081f7012a1d8470a86210c3a0fb41f587b70182350402a8ab30ad20d0c0a98151006a042407e8df513ea00dc01c8c571ba6036c1048213197201f422f82cd07ee101410d84b3109d036e1f583e704d1015630e83ed07ce058404a87610ec6385431083ed07d601544fa878501f901563b087631c2a036c70080e30682015462b40e38ec603046a080db1c021d8c45387611c2a18741f683e702ca08dc95c83e70ec21d8c70a855b131e1d541f0801106f60c0c35186f880ab0fb41f3861d02ca4ae43b087631c2a156c434875f1c2e16e40fb898f0eaa018402a8dd3096e181c2ee8bc30252004206dc763102e1d7c70b838103ee1d8470a8755026204b409a81331786259419b839f079e1d8c3b08e150c3a0fb41f3816501b61e144fa40db8ec6263c1678c5700aa0042060c8170fae1edc3af87631c2e0e040fb80950ec238543aa862107da0fac19e80c11566038c2f8855b0aca38046e992f5026204d45e18965073e0f3c0ed80a701f227d43fd87630c3a0f9c1dd82cf01b6315c0ed8061178604c492647fb8ec61d8470a80e30aca374c2ad8e010be21edc0608ab3067a205c3eb875f1c2e0e040fb80950eaa39840988135178625941cf83cf03b60b3c06e8c5700c238923c2c05b00ba4b6a1bdc7610ec60dec70a40e38ec21d8c70a833d0ebe385c3538755114e1be43db80c1156618741f683e702ca058411b80e306f704b40958e010daa259211bc05700aa4b6a071d2b925f1030619e81f70ad2041c0a840958ebe1d8c70b87611c2a01ec97b8ab303f215a41a180e31a8208dc3fd8237101a1d8c04a8bc301824bdc55981f9131e185c1f683e1037a059c0c3837b002236c445a818907321e1470587d50bae075a1bdc75f0ec6385c3b08e1501c63504353837b101a03044c78755030e00446d881891c1616ac38c873a846f1d7c3b18e170ec238540718d410d4e203404a8bc301824bdc55983430ad201ec4c7875507ce0f6408b811b023238044b283290d9e1b9437c88a70ef61f347208b5d1c6200440818237164e18fc3624e4183f216e40838f789c63185c1f683e10379206637b8f128fef3b6c76b43a3911e1fda071c0e3101a0f9c1f0921705fe19041468220827707e497540e3901a1d8c04a8bc301c6030497b8ab30c42185c1f683eb07ce0f8417f83030412190412d82130d4632e409d83a312ca046440c824319e23904718814101fe06f404d82b101f539063b0927c9c631d843b18e150c3a183c77d854f25a533c63b0875f0a1a1a6436148198ec602545e192f71566259408c80e301821d8470a875f0c3a183c318864f0c9a1b0c286854b1c02052493243a38ebe1d8c70b837f012a2f0c07187611c2a4bdc559834303f201ec3aa823119e20e8c161927082771d7c3b18e1719720dfc40680951786038c06087611c2a4bdc55983430ad207e44c787550c4218741f383d908be374c720864f086e10e4718823119e20e8c16183cf10321df445486f90d9e0ca409d80109c631d7c3b18e1706fe02545e180e301821d8470a92f715660d0c2b481f90eaa25941218119073e38c44fa82cd00723a3e1e7815310321ee645587b89c6318841f683eb018e03ea406c3eb07ce38c204ac0c10ec6263c1f583e707b202544068329026e0044718c01900264ab413492ba901b038c060876325ee2acc4c786210c3a0f9c1f0864d101a0044904801900260bfc593869d23d6116c7208dd2964f1d843af861d0c2e08dc28a86c6901b1d8c1ec860f07da0254071832303da059c36787611c2a4bdc55983430ad207e403d875f1c2e1d54129810316ba08dc2dc83810d4606c495f86f8812b038c3b192f715661d8404a864d0dd61a5434e82378ebe1d8c70b87611c2a187430b83e707c20c0c28b8236812b02544b247fb96ba16e40838f791bee054204ac0951d7908ce40c83ce812b1d8c060898f046600441f083e700320bfc6a092f715661d7c0838b5d0126025433b43159ca2053c76b42338ec21d8c70a861d0c1e0fb41ec82330daa380409c854f020607b2119c76325ee2acc30e860f046603fc0818efb0a9e38c2119c60f07da0f6411981ec84a7185c1f683e1030206f2119c11701c6089c3b087631c2a4bdc55983430ad21d7c70b87550c2e0fb41f083d9046606f43518b5d0df216e41c088a5114e1e143bd880d116e0c5439d83970e1a0dac6d840e381821d8c4c787611c2a1fec071801104a62f0c09b813925f5094e3af87631c2e0f8407187fb0182263c00880ff0c2e0fb40de8b5d07024bdc55982330d46045c3b08e15068615a40fc875507d60f9c1ec8b270ef61edc40b88a702a61be401a86cf04ce0c9c62b896504a64b7a593c75f0ec6385c1f080e30ff603044c7801101fe185c1f681bd16ba) (ReplayFast.packedGroup 6 0x22a608485b30275229e02a875f05a20b4c62e805f13ed205e294875f0ec2386430e861707ce0f84184851d1a8e1aa46fc41638ebe1d8470c805525aa18843078163085e129a0b1c6210c3a205c0b1803108b9058e3af8df3102e202c4fb83ed0c3a183c1f383d902c607c455b8bc9015e38a401b8de718b92296448884f90e21e8a405c3ed0c420fac8fe47cd85a612e4072477d83e2074c5e441298ebe2adc4c883ed0c3a185c1f092cd037a2d8408481291bf114a63af87611c32015496a875f0ec20fb430e884f10160f8430b8529038206f431c89910c42117c22e92ad0efa0044129818901fe2f2470887cd0d2a192c36186e9080a10ac6f584611be5213e40583e10c2e0fb429481c1037a059c31c86a30ebe1d8470c899100aa1d5430e860f07ce004c00881870206094c0c480ff1b6e2f2470881610f9a0e640fa85d7156e1b3c34a83430ad21be436188a50a2a23143ea865103ae376408d8451109d205e3af87611c320154027880c90171d7c3b08e1910160152294c75f0ec2386402a852910171fec6ec8de710191fee3af87611c32194402a45298ebe1d8470c80550c42187429492d90a521d7c3fd8d470ec2386402a86210c3a19443298dd918ba116402c805f012a0f9c1f092c101351e7e00980108a531d7c3b08e1900aa4b543af87fb1a8e2d843b08e1900aa0fb4310861d07ce14a40b2845d156e025400d879f01464bcc406479f8efa18e43b0875f0c2e183c2028df90d86042434b8ed11dbe16642c28e108a531d7c3b08e190a520d041a18c5d00c22ada294c451006a1df4351875f0ec2386402a87550c3a183c40b8ab70ad2194c62e805f13ee0b4c25c879f0df21b3c2a58e050a5237ac2028df902123b444058ec88a5307dc2db807f01d21e943d08821111e21cc3dd86070a52054a3cfc05509720b4c3af87611c3215a40fb88a9115a22ac438879f0f7a03a40aa807f021237ac2028df8909f153470248178ebe1d8470c805500c220363298c5c90171d7c30e860f0d9e14842a58e048ff71d7c31c87611c3201541748e450d8e19446ec84051c051f7613b80a28fa719546ec47cd8ebe1d8470c861d0c1e0f9c1ec854f065238144b286d5023e3bea3bdc5b91ef21dec39f47858a7e050a3c1c3f3002e114420b477d8c7e33c204ac09505f11dee45f839f90e21f4a04ac39f051e0f8431c83f30ec21d7c30e860f07ce380c04a864f0c6e1a6434a82ff0d8e1dec722409587e61d843af861d0c1e0f9c1f092e305fe025436386c51c8a18c434c877b880a104421c801101fe153a1cfc3e107b20e7c1b586a58d2e1a92372c7630ebe19da366c3e107b20daa2adc63f0c6d10ee31c8636873f185c1f083ed037e156c1cf86a50c5a18c413a92a308763c1c070c0e116b22cdc0bb8ad288770fcc31086170c1e0fb41ec81ed252e032c21d8437092a04e4204801081c303845d5816d1b551a961f985658c7249222adc75f0d2e1cb21cfc6170c1e167a1bdc75f0e5d0c563c187dc85f31d8c3af82378c7219ca10dc45100cd04ce02a87611b6a194c60f40e182e205ac5e040958d2a4b9a02ac7630c2e0fb41f0809500aa07045ae4055812a1d8c31083ed07d60f9c1f083d900aa045c09980fd24b227d455980e1043601fc712814f1cb903863b087631c2a0fac1ec83e107ce015408b813324b22acc31083ed012a03f44fa875f1c2e038411b86a50d4e37d46a092891ba64aec01c8e2500fa4b2c65c423781c21d8c1f583d907c20f9c02a81170266496418a8ab281c3188404a8617092a18ec3b087631c2a0fac1ec83e107ce015408b813324b22acc1a1856907da03f44fa875f1c2e0e042dc81f70eaa187430786a319e21cfc45b877b10d2229c37c86cf0a9e380429285291cf6393407086068267015408b875f0ec6385c1c085b9012a263c3b08e150eaa188430e86170c1e0f9c1ec8035046e37d409982f9156615a41a1833706f61a8c1cf821b251212546e9850d0d9a1cfc45b92db0ef6229c37c86cf0a9e0cb47008025046a149429584391f210e7e23f8e0306f71d7c3b18e170b720e0401a82371bea04cc17c8ab30ec238542b48343066e041c90b8d40866f07dc19b413380aa045c3b1861d0c1e0fb41f383d902ce07b45e1816d0266382a11bc055022e1d7c3b18e17070216e43b08e150eaa187430b860f07da0f9c1ec86a50ac20dec0b381ed178605b4705859f0b361c34267873b11761df44308503021208da1bdc7610ec638543af8e1700aa045c1c085b90c3a0fb41f382370ac207dc1a18109066f05546fb81ae85f3015408b92f4826704cc11bc161156504ce3b183d90c1e015408b83ed03da2f0c3af8e17131e1d8470a87550c3a185c2b4834302360464700896509b6153c2ce86cf0dce1b94386863702661a8c35385131a82190c9314133870216e439d8d830df1030626d851480ab1d7c3b18e17070216e43b08e150eaa0f9c1f080550ef622dc0608d850e7e35146a04129a45a1452071c0490021036e32184188183030400a8763131e036c0718d41020e2acc95c801107da0f9c30e92fd02c1036e10480550ef6202c3af87631c2e0e043b08e1501b63504071c1290d46485a06dc6a7067a0be2060c0550ef61d8c09486a30182038c04a87630c420fac1f680fd13ea1d7c70b85b903ee01543bd87cd0252))) (q (q (ReplayFast.packedGroup 6 0xc9c31992d1156e307c62dcc11181d315e7c885251de93156290852b1ded30f63b18c3c9823304479f4c4b96fe1d8c3b08b270e2630546d686571b152c9e3b187610ebe2c9a624cfa30a463bea61ecc491bfe37225bfc76100aa4b6c5bf86551bad2fbe329865519b52fae3af8bf117de1c445f54bed99de2fb432b8cd8983f07740148c1f0f4530ee07f81dd033521ee43d84d8981f1d8c3b08c0f1afe35743298d5e98233dbc1898eec981f1d8c3b08c0f1822194460347eb8fd608b260fc63300220fb430e83e7028201440b24bc99aea30343298d76978730ec61e865118452dfe3b092db18b5229e3b088a716fe1b4c3688cca96ff1d8445389650daa33b25b0c02903ba03525aec65118952cde6fd87131bf921fe43f8628964f384c62a86571ba12ade31986210c3a116422e8ab3804248aa4fbc75f12ca353c3888d50814b1c7c38c80a493b304fc2a94799840e30623b6c76d139202d44ec476d815e02c45bf406d838a02f4001876d0f3101ae036800500d527d60fb8109067e05524c8c039059a01f4983498f871e070245bc2df01f1229e6668cf319d5224626682e701f5219e26185bd0c4904c6100813103e1205e26580f8901b1b042e2874a8ff71d7c1a886bd0e0d07060ff81c0817f02fc0c347f387021cf209ac1350692058a3eac63b082d1f4e31d841a8f7b15b42f484bd0c491e961fc84af09091e8e01480cc8f43181c43381da8ac3157c1fc844a8a53157408d8150896307dc1be807d0365094e17990c483530d0c2b4860725de05420b1c57102c102963af856103520294053875f132201541f6861707c2058c01a802101d600444fb84b103f60b4c25c80e716c21e6c0de818704a6062446281671b6e2f2470887d50732175c0ec41638a520f9c1f0875f0c3a058c30b851d1bf21d8470c87d30ebe0fb41f3861d02ca2adc29481630c2e14746fc81a9014a26441f08e511dae04240a78b611df206f43bec029259906a60b18013003206a22b0d2b709622d82270c69b0e5912c60b185290ebe187430b83e707c214746fc84b1021a1ef2258c75f0a5218740b186170a3a37e43b08e1907ce0f843e98ed688331fcc1164163814a029c294875f0ec2386402a86210c3a0f9c1f08163083237e42b086510ca6376462e845d00be018401a88a713ee2adc0fd84b901ce0d0c3d0888f0f76055408587bc8833058c05280a70a521d7c3b08e1913220154310861d0c2e19443298dd918ba1174202840d009e017c01a88a71bd600444fb84b103f6039c3d2882110e6145c26e84e11c0a38442d4929a83a318ec20c416383a2058a372c2b104e90746052802d0ebe264422886e5003a0044294875f07da187430b83e707c21df407f810302c21e8c181851703a22ada3bec5290ebe0fb430e861707ce0f840b287a3037a0c0c45b8ab68dcb1d7c3b08e1900aa0fac1f382691019074e32581d2835314a43af83ed0c3a185c1f383e10612059440b851d1a8e2adc3728ed6814b058c05281a90a521d7c3b08e1900aa187430b83eb07ce0f841848d470ca63174134845100c23af428e8ab70dcb042c6fc41298c7a4832052c75f0ec2386402a83ed0c420fac05289f701f604a496a44fb86060892094c75f0ec2386402a805f101902960d485290ebe1d8470c805507da187430b83e1014a005409481c116c2058c228851d0ff637e476b8e7f021a194c03e8d4718ba084c65e41638ebe01543b092d51c3104a601a805509720b4c0fd875f0ec2386403d80e90f4a1e84410888f10e61eec96a80350352058c294875f0ec2386402a875507da187430b860f07b2114428e8df90ac21b943fd8ea71f06194c27d8c5d0c0e018455b812906861df40a947fb8ebe1d8470c85290c3a185c28e8df907ce0f843e946e59dae3b0c3fb84f10c96074c76840a583521b9400c80a50f451f4e35487bc8f4714a476b875f0ec2386430e861707ce0f843fb864b0606351c3548df90a2e074e34e91ea814b1d7c3fd8dd907da0f9c30e8165156e035c0b185290ec2386402a861703a62d840848df90a3a029440646e58ebe0fb41f3861d02ca2adc104852900aa185c1f081c10f462d8408481071bf2351c28e86e500fa01fc65e8deb042610143e98c5c8dcb1d7c3b08e1900aa0f9c1ec8e250ca200dc6ec8c5d080a399c37247bd8606351a3d1ce5d1c5a036474441a98ebe18840d487611c32015430e865108ba37620e9c5290ebe26441f6861d0c2e0f9c1f08165037a2adc008810325160c0c0e8cdf90216351a0d4c1630ebe1d8470c899100aa0fb4310861d0c2e183c1f083d9006a19443298dd918ba229c22c806100be016455b89f703f20d0c2b484b90f7a03a498387a30f4a1e844388821111e207443987bb02a6045c0f88bc9023638142a681a9014a4a9c0de40a58a521d7c1f383e116c204240838df91a8e10141848213014906a63af860f07b20fb408b81f117921d5430b83e11cb207040e881d316c20f3c0d486068f7b1d7c02a87611c3219446ec865318ba017c4fb8061156e229c01a83ed0c2e0f8403d898f0f7a07045b0807d020e32f41098d468f7b015425c875f0ec2386455b8569068607e43aa81550f7a21c4448868e931f01ec02a875f0ec238643288dd90ca631740308ab71d7a14a43af83ed0c2e0f9c1f081c1061222de5b081071a8d) (ReplayFast.packedGroup 6 0x20123ffc88f0ffd218e455886290c322ac430483b915620ea425c8b91095204645c881090fb222c44a47c591161f123d5c88b0f551e4644f879090e722c4441478991621e22436c8af112521ae45788808c5321f4314460790e6181a434c86d0c0d20764358606903721a430343cf903a0f3a3bbc81b079d000e3bb800298331d8c0238682931f0fc490441d583ea07520ebc1f503ad07660fa81d881cf07ec073422d840e08b2115c2070455076e0fa81da826317ac09840938126263a406c75f101922de10188b6902f080c40b41638402058a06dc01d01b51f561f887d48fa70fc43e947cd83f61f325f7c20525492fae01892aa97930fc49434bc3869a4a725dcc019247103f610180fc81ef080c07b40fb840603ea20bc3f1082d03e610180f8837707fc0dd41b983fe06e20dfc1ff037d07c60fe81f083db07f40f6441587e2105220dc3f1083513a61fa84e889cf0fd427344e587ea1392209c3f1082510e61f98438886b0fcc21a443787e610da275c3f509d513b61fa84ec82cb08040b2415f8402057a0b0c20102c11c2e3b0870a8e131d8438447078ec21c1a382c7610e091c0e3b0870283d707f40f541ef83fa07ba3a5c75f0e9522461018890826b080409a427b84f60fb243ac64923a91fd645587f4903f0f3c3039277103d1f7e31487df10e9205640a83ce97270f3c410881e96c707740674b218c8e128c0169298956f03ac04f49f3840e482a462c0eb0199216629088589007231440149e1a3b61f824efc2b10056035242cc585244d202e00b845c900f2e846cb80af13c11c5e158802b04851a061b4827489c30da43af84e087db188402387630d06183c34282b9094d0b268ef8424837b1a54361404f8a5610a2023c6470c921a0438b82c90c661d8430e860f07d60f9c1ec864504ca099c19380151016201c02781bd020633ac0088c110aa6011c4b289df07da1b4424c8f9687db2e4c05789dc837b19144058807009e1a0438b86330c62187430781bd19d6154c27687170592185c30783ed1062167a0dec60f0c8a187438b81010aa630444058807009e0f641f3832707d61a0413282c90c2e0fb441888590b3e09cc4fb81bd1f590fb624c8f46837b259434082c9014e18c431587610ebe0fb431083eb051a084c07c86c50379201e34082c9014e0fb430783d903e2229c675404f87d61a041f3826504ce00541ec83270c661d8c3b0880719d60044608804f1ade35b43288d54900f0f641f383270e2e0fb430e860f020230442a9816117222a046b5811b100e3bea405c2c9014e188430784a6837b0f841f68617037a1d8440589df0dee1b443fb8f0f164239fa405c6d30dae2ee405789f280db01d403648078ec2201c6f88964900f1b4436b8d6e8d031924340471b804a48aa340cf3f0c8a3dbc1648ab70e2e20c432386810e36201c24c8f608e370b2405383d9156e19141f383270c8e1a04319876107da188430e860f08b2117400b871b19b200442a98c1103e2202c3a989650da235bc4efcb97015e277a38dc61d0592029c1ec8ab70c8e188422c845d002e0f9c340871707da0f840058101020605841b5806304e61c6c9504b5d8dee1b6a403c763100e2d7432b86531b792d763b187611bda19546df4ab78c8e2ada59bc10102952ade16480a70ec618843078cda92f310a436d88351143222c4504211840a0842453c3ed0c1e0f640f780ff03e11c5e32386490c8a1c5a403c7630ec22f0a3a9c7630ec22f2238bc3d907ce0c9c6748807114e1d4c38b80ff19b233ac5bf8979181d1c5e318875f0e5a2d7455b820707b20f9c19386170c1e16744fb8717166e091460c4b5d9f3630f47d64b3798ae32f44bcc6d71edd1d4e4538ab712f21d4a55bcccd1ea11d4e4538807022e33a41ec83e7064e18ac3b1875f0eaa0f841b5816701fe33646758b7f181e1b5c2ed83a11c3e3eb43a988cd10e21f6c0eb921f0ec22adc5f58bef031e2d8a453c61d0c1e152c1ec83e7064e33a44538681100e31249598b5d0c2e183c2ce8b371ee5312662483e107b20dac5aec0ff19b22d74675c63307d60f9c1328267002a484a66cc6330c42187422c845d1997005c90948a78ec6229c3448f971ea2125c66c480799d20f641f383270c3a183c2a582c9014e0fb460881f1100e0b2405383ed0c420fac6658b930d0235ac05789dd01f233ac676c29504e533ae665875f0ec618ac90f4ce98592029c3b186210c1e0a7c66dc4a70d112d7630e860f0a962d7266cc2070ec61d846748ceb0852194c9184ccd9e8e14847a44b5d8ec22d746664c3d8a423e9a5aec761187a37fc5ae42c98c920b22666cc3d1b96194c61342c98c8e0b2265ec76100aa383c3298c529973185c307859f18bb040c2cc49f793ee02943af896513ee1c4c6bd4c57a4363d9262ac7630ebe015470487131b490b2616486310ebe1cb4624c3690f823cfa5f5c76117d5307e00e822097d72fac5f78ab6966f1d7c59b80a51b461c446d047df915e1f7c1064b21833e2c825f6d1d710492cde3af8b371b3d0b2632282c8956f1d8c3b08bec845f081c11742c987b20f9c1938e9b0ec6187430783e1057209d41b58167156e03fc0c8818d0206154c60889650592201e4038c571f2d201e62a8c488593332c6ba8b931ae60e9416481f50bae076415187db10e2201a55bc3d907ce)) (q (ReplayFast.packedGroup 6 0x313a62ac65306822d4c5568d390b72313e2b4896f820e04ea440c7630ec21d7c7038e0d189e2ef45aa8cb3155e34ec16883a706fa0cec083888090331c3465c800b02520fb413d83eb07ce33b495b896f103227dc60ec87504c927de3b187610ebe27dc05287111b5e36cc3298c1c93ef1d7c62a89f70ca631443898c1693ef1d843af8e0d0e26369a40cc0951032138a4b7c00b07da011c1f383d9114e0ac40658327253227dc09c8c109033065c07088191e1d138e3b08e0f014a36d21fec4e31b9e1d8433083fd1f1204a437b896f10ee21cc32f887523ee3d121fec6611b9e1a8c13d87630ec21d7c1f383e10252373437b896f1baa375c3148713105636341358677060211fc68c86ab07f9373609487630ebe3cdc102862910560ffc23f84830cee0a5474144e389c60fb26c7c47f0825138e31d827b0ec61d7c271867304d6363a271c63b07e61c3413d80470ec61d7c30b860f0c6e19cc1358dcd0b32137c2719281000a10e26e7cdcf0cc23ccc102887f10f20fec3f3884323da3e7c8fa8f830c764a8c23f849108f601cc73f51f58ec61d7c1ff847f23ea496692c86769f3f09ec3b1875f0afe363c2c2858b04d63e7c78786770ce6040c23f862d0c7613ac9338f829b9f0fb41f98dce9b1f02943af8d8e9b9f18e4386827b008e1d7c30b860f05f218dc13586990b3237340528d8e9b9b1d7c6c48dcf0e263732799c1291e65363e6c887111b1d49be1029248a4d347b4200526789de0ff2915d22b0d1d49966d684288db31bdc36c52638c3a185c003851d09d1496613b820ca43f09ec3b1875f0cee19c4135862d0e590dee13d87630ebe1cac1bd862d243d3b267648400a4a3009c21c4163852a09c2096c3e7002201a40968162a493208c200523f8c7a18da40dcd81103548e62c284d89da313c427f8ed0810f01bc04352378fc2475c1165231852a1252916c8730cbd48ae44688caa447096c90dc025047d485e21f8e14a41b49542124e15884a3854417520b887e4af28fac20923ea21d47a7520786961c22902c1fb10d220743bf87b901ce0f140aa45718c26182c2bb8571250547f62e38387037d47be2dd859ea3d7007420b51d98066090a8eac3b303dd3a7e74e8e9f0c4942f628f810109d13e9e34f8597020613aa7d1c6f70cb53e6e06a80cf05b203f27cbc01504493e466c092849ef3149426a4f6189de15fc2754f51862608b27a4c51f1e8f13bc2744f138b2e040c70b4f0787ba0f8c1814efb87ea4a9a77cc38b05aa0fba73dc647086d39e673d8e7907dd3bde37b865e8d5f1bdc3574ef589e242f23f7c8a10fdd3bb683c84411f713ba6346865c9dcb14842134edfa4ce1d4276dc34d04cd3b5e26a8ec9887a147c21c4ec39056100a75ec01301f13a6e8f98e1110863332744c49d1bf1399e00980689cc30d2c3834e5d87fe30f6609820c865f126461e432b865e0f4c1954c3d987a109272cc43f07fd394636a865e9c9b0a7c8e94e49849608b2722c63f0a1a106a666c43d199938c6189904e9c5b386427545918b1a16443124e298036105a712c50d1c3f13a470cc0070835385e34f84ec9c2b47b41ff4d5189aa215c429884323da11e46a883fc9c231d9c1ff4e0ba3b211e2702c47d2496135a700c837084d37fe0ca81ff036e18926fec4f509a91e4e3c9882c9bf7005c22892809bf3113421b4df5848e08326f9c31323a51f6e3ed83ce9be3125c0e180d49bdb47c423e4deb892e1a2a6f3c30f061a207a6ecce49084d374e23f84ef083537468f784789b9710f427792809b9310fc2134ce999d21d426dfc447084d36f637b86b098af315c3144db7882e106c21e84ef1b63109c6d6d22309a936860a781250e4248ba6cfc1dd0f45365e1a383289b170bec12c92dc9893190c6244d858b9a0e4c0e042ad8c920ab412b823e891f123c20d4d83893247826bfd14f113e418a666cccd086d35ee27884f5215135d68ae84f3215d35be790881e9adb09441064d6b848a08326afc51f092e4a626aec587086e10e424b851f08fa492c4544d5590b61f926a9c2bf047d354621e8497086d351e3468686810f03648f98791010d351623c8d41a3de0ffa679c3f1002133c61f886970ab533be1f98647116133ae446868e99d31e044664cdb8c86106a66cc643003a106a455c03107e622aa666c49708f1315e42d84d4989300741124c3d88f210f423f841693eb1da48ed84269323135445cd219080522c634b9236915f114401380649157006496648a98b0e136244fc49908512256347888d10d1224e1d09268911f07dc6a9488b83ee4942441c4b7132107461f881d0835307e40d4477b83ee1dea440c1f7247d21c62b188a890cb158c4fa4561895e158210dc017043514a60fc85288f4b16bc3d247f38eb21fca410c75b1b09204e1a39274836307dc0d841af83ee06ba0d5c1f7035506b60fb81ac836707dc0d9474f8eae1d3a3a8c7570ea11be63ad86f88e731d6439c420d840a0832107c205041d03a60fd80e881cb07ec072415583f205520a8c1f902a1054e0fc81528e771d6439d473f8eb21cfa39bc7590e6d1cf63ac873c8d1f1d743474809904220223edc8710fb5000e40980028f93204c3e447b390261eca3d6c8130f591e4e40987928f1b204c3c647c790ca1f1a3c5c8650f1521464478850909b223c4264805911e) (q (ReplayFast.packedGroup 6 0x6c248809c9a33486426b4cff8a46489a65ec073052a39b250ec2051e35269610181fd04022a844d280af143932ee00e838d0cce203466d4cb98ce619d41c68cb78b921d2a659c837110d32c6159827498b71ecc41c4c598c8a1ba20c7c3ad0bce063c0f64c558cc2162c23e4c51a3ae476c21386d50459313e075801309c202741c79294989703f461ec2d904e130761a5870a98371b8c7304c198ade1c2260ac56b09b6153a608c3550e15303e1cb833325093006936827e97b704bc0b04bd986ae05925e3c2e701f92f162be81609757004c0e04ba18062152494c4b7f9bee05425bcc57d0e1505265168bfb02122b5a0a2c145001605225b8c69b248d2d7e159816296b712447144b5784e20eac1394b358b7a170c2754b278f2e1ebc05e8d5f024d2c9688084f121f9011e0238ef895cf011c6ff4591808e1642433c04710cd1ef602387bc95cb011c9474625808e49ea1f7c0470c490c1e02383ee860b0c1c1ed8304956f0a241384ab5808e09c411f824305120d1c1f74ab18ece100251ec35b04e9183e3078bbe93ef05b459a496580de1dca459c82b112d229e42d88969117355426b48818802304c107487b892e109243ac5e1074e4a42418c5e1074e207a3afc75f0805208e461875090332d045d7816b1b251fde081859703291fae55d8b7902e22dc23efc0eb00c91f0623487748ec70da413947618efe1f423afc20510451d5610387ea8ea7092c11546f191661c8a366c0131df51066103852b06261062310cb65181a046c517461d887a109230bc549064d183e6d4816b16ad138e29f84ec81771e5c05d44e180262ada210c58709ad1046278840087db00cc12043eb987a10021f3c29f04e10f86017823e87b3149443d437b804a00421a0cba1171e047450b433d8e222eaa17cc6d1084109ee019843883a70a3400c822083130e9c3a8412d8d9e1d3a094c015031102961f9863680b31a7c31b405583ee0df40419272808f21d479f8055087a04a443a83eb07ce0994023827b0c763c7c3b1875f0ce609ac13b81d316fe09241688c150cc20dd41cd84e30f82059c1af880f102222d4463873d0bde1d42023c33d02520fac1f3887504ca0fb41f98055087a011c310861707c20f6424a80591e4e112471c8027002604b421c405980b20cf423f887507da3064251827b053e188430e86170c1e029403b8e9f1d4e3a5c17c87e904350cf602a812907d60f9c43a826503a610f45bf827b0ec61d843af8677243e09ac2718c4b0e2619543288c1a814b081443a8c19092e382c330833d06820be47a280a51f190d0602c8f4f014a3eaa19ec8751832125c13d829f0fd220fc23b857f06f6086c7aa42f980aa04a41f583e710ea09940e983e107b247fc8f6840309fe1aac10782491d710b4610287de814b20c4052421b849208aa0e9c43d0ec21d7c59386550ca231620c4c25b044104ce179820e80b31d8c3af86210c2e18e417c92310ce101560c4805502660dec0e980591ee5074e09483eb07ce30720c4c055008e1d843b1875f04f609ac339862d0dd2147c33b863b07da0be423f81d31eca3d747b48ed1132104ce1f681d30c2e183c2cc84e10b35015613d875f00aa0b443b1875f00aa04cc26780a50c7619cc13b86170c1e0dec2cd83e702520f8418092e9243e124423f83ed04f61d8431083eb07b2306443a82b904ca0c9c07c833d043606241a08411181e2dfc36686d31baa30ac68c8dc50d5637ba366ce831d56021c729433d87ce0f64193842f0062316a0c4c3e707b20c9c1f5826507c20c0426783f30c3a183c008821b01fe06240b2854f18221d4c7b789650ec21b442928b25151233fc0838eae80ab015419e8fab05f2138e13b827b053e04a443a8f3b1eaa0ff6124820d06ff4884115433d80aa3eb413d829f0dee04a443a8f3b1eaa092432f822b0ef22222099c0551ee604cc7b242d18d2e0be4135872c82671d7c34f872b0b2e20c41fa875f0e5615fc023921f0c6e11fc31d813310ea3bfa099c0470ec601e43418875092e3d146a08476814b188430b860f243e0dec24a859b012b0da4676405993ee029202ac3fd0e1a1d8c3af86210c3a185c30783ed02520b4419e8ced026600141a0845f092a0164338862d00aa380c4fb859924c610ac60c40558e1a011c30e86170c1e0f9c1ec80550b32025428e84e90a7e0dfa1a0c63b08124a8a099c6f11831015602a83eb07ce138c329834108a209a4052c133014a32f21a0c3f30c42187430b83e707c2117c24a80271c06004402c83090a3a07043fb8ae718060434622433d87da0fcc13d87630ebe188430e861704d619dc339840708be1254013879e85a304a41fe870d04f6011c3b1875f0c42187430b83e707b2001c0058cb9103209ac33b82f90ce6101c5e3845f092a0cf404d80eb00be229c168834101fe0dfe1948965048230421a0c70d0d990cf6005800707da0fcc30b83e1030e4a52168c07b006a1d8c3b0875f0eaa026c02f805d06fe1c4419e8c591a8632ec7098b5f178a2ad41688377067205b41d3810711150cf63af888106822b9451e8c010b5a0df419e43418ec61d7c32983411a7e2ac45ad83770ad2041c2d6813a91031d8c3af8bdb0ca632da1bfc7631102313c1bf8cb10ca62f62627c7630ebe38243298c5086ff0dfc62a8ae317fe28ec2dc833d867a) (ReplayFast.packedGroup 6 0xba4103850d0d721b0485a91772406135c88f857f0b0a45f41b487308ddb0eac369c2d7060d0bee2e581c0842b1f2402788d1040e3b4415582b705720c1c8368ee120423bfc7938fdf01ee036447188f91e66007485a9173042a087c1a8834f05f623dc46991790da6053c27f917b21de23bc32286eb0dda14dc34e8518842b08541a988e111a6041c08588d711de171c0e04f33844a0d341104f27802a09841104f1f89ae3c3e4538dbc9dff0a3c0274efb88920ffa77cc04f08fe0a3c33a4ee1851a00640e9834d04493b460278eaf851e09c23e4c23d009e0a2c7418001040e189c757835b06c20e0c1b1911f044a45f42c58019003a408485a91730906485423d87c910913abe6bf804e9d4f03640204dff802a096c6ff4e978056192415f82429d0718f40274e7f8b860fba6ffc2210716088a6d7c033253135fe145827293bf0e24139423d8566242a027c205040e44fc02789df0c9a08f49614b37870e09ca3c6c6eb0de615bc385425d8f1a20b211ecdaf040a081c89f804f13be19346bf8033229e2cdc12e8429105e1e1c11e8245004a3f4c0178dff21cd36be1028207227e00cc8a78025088e3f4a6bfc04f040a081c89f89df0c9a00cc8a7802f21ce147c29191510d3a1bca59bc205040e0acc89f49df840a081c89f82b3040a4554103913f009e37bc8a789df04ba35fa4efc04f1b5e0814103913f0a3e14ac29090e722a200bc59b425d840a081c89f804f1bde453c6d7849713be097271cc353028135fe1028207227e013c6f7914f085219244178787040a081c89f804f1bde453c121823d005e009412290e71afe3f4a6ffceaf008537be32791d89aff429c2238989829e010a07ac6f71966197a027cdaf040a081c89f88d1061603d401582b101aa34fc24b804f22a2262431586310c9e193411a914f22aa0d141a58521085225e441a86f7241e454c26a84ef0d9126264c4820501ea081c89f802b0562234411f83471b9926261028207227e262407a4c5b8b0a38e2027c20511a2081c89f80f50562375c4688205040e44fc07a82b10056013c18f864d063239fa027c205229e2344103913f01ea36bc158802b1a7e45540278235047e37344c4c3a90dc908d611a8271121608ec16f8306809f36bc1028207227e03d4158802b01aa125c1858347068a0c5c1a5823f21ce18ac318804f0a5620bc4bc86f723da454c364850d09de45344bec43f080124b6158802b0c9237fc37240f5840a081c89f88d101ea439c017831d062e0acc741490b84ea0e1413840f59d4e08146f7914f20c636bc103913f11a203d4496852b22aa0c7c326831912160c1c15382711b9a0b7c143921b11b2405406c8fd2922b0a9c170c2e104e1242e6d78205229e24b42919151040e44fc4859111122a0e144a8c2b304e124566d7820504e60a441c79015122a067c853490b9b5e040c1b08111920a064a07ac1171d4e08146f7914f20c636bc0008627038a444412e80f507a20f6c1b08329022211f42bf8197120b0e3c1394111840a453c83181c522220d846d78841107e476c3d38d7f0a46046c8a881030d3a13a40c984ef033a0444853425d840a3a5a07ac20520c6071488881171d4e37bc8a7830b040e44fc468895112fa148c295915122aa040c34e84e9063e193418c84ed0b760c1c2c980f5054e24142bb924d04ba486a07ac8d1053e02b4374857507de03d425f868481eb242c47680f5249925f62148c5b0249254610290631d4e046c4be8951053e02b447984c11dc23b444c44ee185ce058c07c4ed1853e0814103913f0d1a19243424951840a3a9c103913f05662542753c205040e44fc15982051bde453c28f8ea7085220d4390830b040e44fc46886490d0a09d413883a9070a0b841838347062e486c8738fd3024a3abe0a790a69d5719243454ea7840a37bc8a78e978932418a741c6491cff373411f4e538ada219a71cc47d24961362714c6990875384e15986809c1f128494c4e0d8696481c38586df087538261498e0786c609ca701c38703164a526ebc64f0066375a6ffc23f1bef09c41d483471b8937be1028207227e00cc32788d10566375e11f834704ea0ea46e6cdcd04e937561d8813f1b9f17ac0f84daf840a2344103913f1b5e32c615986491b9e32c41d681f104e200bc121823f062e37126e7c5ed0d1536d614882729b5f08144688207227e36bc6da4dcd84e2371616e8385060d36d61028207227e36ce158802b0c9208fa6d7c2b10c921b941388717070a0eb416e8347060d363627f8400847708ec6a0c3a904e92876142827091a3081c0ff81fd04063cf450e8bb911fe39b471f88d101b23a6447dc02b1a7d234647d82071e7a287447f8e3f1d76187c10181fd03fe186410088d711a62344084814f11de3bac01780ff0022050c0ca801d018123ee1038f3d143a23fc71f81ff04062ee47368ebb1e0623ec0cf8d5f11ae036474c48ff8406080401280151b1923ee10181ff005600bc01288fb1d163ab47708e5f1c5e067c06c88d691f7080c10088fb1d6238cc7468e63029e036446948fb83fe080447f8e571c4e3a1c0cf814f11f523fe0fe81ff038a245447f8e23033e38aa47fc1fd0402071447f8d41029e396a6c6c25b00c5357e10181fd1a7d350610181fd038a036446c4d199a32100a69fc2b1019934ee10181ff1a73))))) (q (q (q (ReplayFast.packedGroup 6 0x1cea04bce6d0026396c002861f0c22080c0fe86230c3208045c28a191dc202a404b8e531a7e3a7a04bc20103fa2e1450c81ff140a396c7368ee102d202a400c8007000a0f941ef80971dfa3a4c0ca8f231dfe3b8c0fe81ff032a080450c83e507ae030454b811f14fa357c19240979cda004c71f820103fa2e1450c81ff140a396c7368ee102d202a400c83e507be3be42008825105a1e243d6804302260b3c1bc820b1492025c54885b7096606c43b080e49dc300647ac820103fe28144688ee1021a2ac2770c3e507be08047704f459e6e090279fc8d10eca47fc10181ff1c22084423f8f3b84ee028279bc61f0c22193432785529e4708040ff8a0507ca07f41ef814301823bfe54a8ef9821a3b8617f8a6c970b2e1472d8f58970b00140038e6d0032004c5c280371c7d2e165c283e503fe0fa4741826915b52e161f2820303fa07fc1f482011c6e053c01b8ee302822e145618adb04c608c40668ef915fd2e1610081fd1c6e053c7718141006e0f9410183e9020e3b845fa8b8504c608c40668cbf1df302b47494ee187ca0f7c17f4ed1a4d220ba741c109020e220273ac1fd04022d9c08c8a308183187c30c80c09ccb080c1008c0714fa00dc4ed4e5b803639b2729c3e503fe0f7c1f483d70402394c00e801b1cca098c72d8e231cd2091c56d8a31020e0bfc5fa4e53800e001430f83e503fa07fc1ef861907d20f5c1008e751e86390c00c8f2304c63b041238adb16ce28c40b4814f02123c247778c25032a03040a14e47889210fc7234e15869a0d141204dd58c5a0e2c1c686789ba3112437b840111da197a6a8c019053608926a2c441083135062e081c099df01a4031856d09960fba66dc00d05c60b5c0684bc98c6a18bc36186c9071a0d341834ba1868615a40a98555a60a039a2a8c5550c1615424b9c3f507e615b42a5494b87e20fcc306860b08b11be61a186f891f3008c0a548f78ae615ac21c48f589aa23ce90c8400901b0e3440648ed9056221a474c64d24ad23963c38040863b00bc18e824291c7148c26a48e18f5a20b246ec4cb01f523662e6929491af190c11148d388be10e2433c4c101f9000600082b31da121162208e14907f09cc13a828b050a0abc18346c1851a1b02413c67f1d5d1f26147863d0ce91e561a583068d831b0413846d38d2a491a23cc4f11a3111362bc857501b50d661d78d40843b007432186ec842f13d485a42158bc60fbc2b6856b01b5048e87780ff223d03de2f18e5280033b4415c8000809f120c1ff40019da20aac10386d3204211e424b804f0002189c836849922ea0adc32380f701ae02bc06c8fdf004e39ec958843d08a2147c8b9848307fe2094413884308f6048c8778beb22ee16146a8917d09e233bc8bc41238f5e009c027801511a2048c0a687c900c6098418340f79da2081c23c906d056e12648ba82ab053e1b4c00082170062009c7ef80f7042a2394218844d11e6087405b88d90f2a07c43c386090bce23d423088e911c2125210ac207056e013c1ac82150c8611248b94359864a204c1a488dd007a234a10ec20721de047c08d88e311a60d241924217840e11e4836849922ea191c1f98ed1056e0aac3698497009e234473d92b10ada205c28f8845107e47540f88dd5026203fc5d087c9042a00441838641042e08743818358908b081c23c849922ea013c2a28543065618f410a483f91b2081c23c849922ea1134468883f108a0fba226c2070da64084261844d11d2120c8b9484588f2081c42288f508c223a42e58195032e040c1b491770b0a45f2422c04f11a2219c2df828f0c7a19e241fc20708f212648ba86470da6408424b804f0002189c88f81c521de2fac8bb88a90b0e215c47a88430b3611ec24191730c8600745e446d3809e0a34138804f1d06234414686c1856e1b041394479809e234423c828d16ae09c4139863d0d83006414681d31dc21b4c1124479840e23e481088d722e623dc027801d0c860004313828f0442089479982e912e6252c4768479108220fc42286c110e621b490791790d661cd4339804f0c860074103828f04421a3412283f11f4645ec3228b71247e45f434e91771977161426b48ed809e190c23f8ef9010247ac17288ed00be099a4b9c04f040e23e446b91730c8600741478f33044a0884468897308fe19d433c82e519760e3433f830706ce09ba4b9c207009e0a3c47c88d722e6190c00e822511ee000431384790d8245e4174883f10da1acc39a8dd091f3081c27788f722e6336c810848311f225cc2248fde8ddb09cc1388221044a3ccc1c186ec92e7081c27788f719b645cc810848311f210f421f9175004e39ec66d820709de23dc8b9902109063514027828f12e612ec24a85c91ba337443394973809e0a3c4b986751ba319fc1384d45840e45cc6a2804e99b7081c27788f722e6013c66d8d458c8245e427f90b499b7013c00c828d11a2074c770822504e609c45ab86d387061b4a47cc0010c4e351247bc207009e000431383f10c86007406d8cdb087a11fc23c884123b61e24212917508a2238414681d31dc2099c16b827091c3114421e804f003a190c1f8828f11c123be323868691c3081c8108fdf009e0884799824504ce01041ea82e305ae0364836802d019a085400881370649235e00086270906374420146c189de2114907883f0f4e) (ReplayFast.packedGroup 6 0xe6c7cf8ad106ea1ce47d5c82311693e7e0fe820103fe27e435d86bd158e2af45ddc10b1db92d4e0fe81ff16a605ac5dd4da78da63d3a5aacf3b16aa369a307cf3b03fa07fc3074f8d8c3e0f941ef86190212041c18185171a0d3e26147826e971f480c3d3876496ab07f40ff8b5496333cec0fe81ff1a9e2e3c0b68b189f0707f41008005000e050a671c28f06112ece24b91f893e3080c0fe8bb313e202b46714f738c8a10ea7b7c69d0a7a13b27b4c2d30d1d225616984b911292f0622d8096876f0cfc1db471987ca0f7c181433d867a1c643898bc0867b0cf45d14f3b83fa07fc0cb8f02977b1efc8ee8f3a8f9b366433f8cd0831317840c441cf839e12e4169881f079e068c0d3884f25c21f340e28150839f0b4c0e741cb85a615a41a183810396073e0e781cd03920f3c42792e11779072e1c085b909720b4c2b48343103e181c0e581c723ba1f340cf81a89ecb07f45d181ff1ebb0e9c0704f3fa5c2213c2b38f3e96db187c0fe833f06762db45c686bf18211cee30f83e503fa233c460874f0d9e1c1c35186bb0e753d560fe81ff07360382791c33f059e00dc1e783b7109e3c8a7a7c61f07ca1c2239dc73b177d3cfe01c84b71e770554791c19f01d10ede01b82cf076e0552784c6bf16953bfe10181fd137e0b4c5d24b3383fa07fc5d3816d166527de0fe81ff13ed280e0fe81ff0402280c0b68a16977b1f340cf815096ab2d540b58bbc9df305ac2dc8bbe8fb707f40ff8201143e05ac50541db82320cd43ed81da9dc707f40ff871f0e26183a5d4c1fd03fe1c444fbc9f717513b862908dfc9da3387441c84249d9b002c21b9299087a35ee28f88f49aeb35ec6ba47718ee2135a469cbb111a52b0e0fb81fb03ea26bc02e8ac29d73178c2a64eb58f8605ea6ecc43f1bb138ee12882491c753ac60c28ead8b8206fa74fc5eb03d9399e07c8e6701f5026604c82fa9cb70d4435f870a9ca70b7c07e4e3380ea000a70ec207000534fe1918e96976310e425e9298970b22dc26084cd0d1110ee34a843a96cf1a6c39944239da2108a58dc6970e821cc257fc8730fc12b6e22892509537001c9574a8d89e236f210ac5bd01b6130c10a42b5856a0aa4183448f8036123a05fc29502c633b41f884910036027c05f80a2947b113c94049ed87fe118c21249eb89e6135a06dc3f101b5276e00991e28e4719842c284d724761c8a4d9c6970e821cb23ecc02d019d1f5e15c86808f0b001c04e461d8c3a105a3b5c76b10a91d8628f92268d57080c0fe88fa8c2f0f940fe83d7040200c40a086170285140e281806f00ea398a281ce5700e23a32131c29f147909360fe8201143604745d8423186d609ca0ebc1d700ee3a620ebc2b9197a09c20d6c441012d05a615c80cc818307f410081010f0902ce15c82748153191434e8636812f080c0fe81ff040200140038e5b1cda00640098097136626744e080a9021227a40b480c1032a27b40b68f091c6602cc77e4169840607f44e08201133a07fc4d9814313d6046c7718e2f1dde02ce1288e828153080c0fe8097138208044ce81ff136639b400980191cb6001c00283e507be0fa41eb8e2b1c3a3b0475a80a9035a030405989e90b66158c118826302d2075c2f089ee82d3080c0fe89c1040226740ff89b303e605a45468f3f067e09341bc8151076f1ee411942638fae1f6491e87b903660efc0a84231876e0ee40eccb7f036506b610181fd138207fc4d9819513da05b475840b3812e396c736800507ca0f7c1eb83e900323ad40098e2b1d82094405941ab8bc20e9c0ec40b3840607f44e08201133a04644ed83df07ca0fa41eb8eb5139e2a341318231019a275c0598e868153080c0fe89c1040226740a189eb02363ab204bce6d0026006472d8007000a0f941ef83e907ae025c7158ec11d6a140c01b86ab035a17e42d9888107d60de41668a9b151a02a40b480e50ec206aa54dce2b006e0f7c1f283e907ae3ad476081fd153506b600280071cda006400980970a0606b4355ce2b006e0f940fe81ff07d208045618adb04c61aac11881411636046475646ab83fe07f45618203019a1aac57f41ad9cda004c04b8e2b0a0600dc1ef83e500320fa41eb8eb51cb63b04003800503fa06b454dcb6704c62a3410181fd00ee34fc74341ad9d820f7c1f283e907ae3ad410181fd03fe2a3405481691d0e3ac40d680cd03261f443ff8a9b1cba0df4166827e9537080c0ff847f04d60282546c8d1040607fc3b28e1123fe11fc79d820c8a0739b404b8e5b1d8208040ff8a0503fa2864281816902d62a340028a9b11a2080c13580a108fe384254dc20103fa286410180cd14ba1aae0568e868a0708040ff8a0507be39b41f2801907d20f5c04b8eb5002638ac72d80050d5616cc28146ab840207f450c8ec111a20f941ef83e907ae100441291ed0f121d9402180a9048e3a1c6af8eb88a0707f40ff80071cda025c7588195170a165c00c83e507be186410085030d460c243a58a6d0d562a6a281c097040207fc50281ad0fa21dfc3e788610f964bb45c284cf1d6207f450c80070a0617c42ff8e5303b20eec0724e5383fa07fc0ca85971dba19842bf82011432234405480af23f12e1600381ff03fa025c7588193032a08045028e5b1d82187c30886191d9a145454a85b309e206b41cf88bf0b321c343948a9b0702)) (q (ReplayFast.packedGroup 6 0x80c4db8189006e2b8c0d18b5506861d6c59781fd15960e640f981c9902a230c0ff816b165e07f456583991e7603842f08750834708040ff816b1416187c6088b1b0d7a1aec5898bbb1695062609681a303fe05ac59781fd15960e6410189b70c3e0f940f980e7109e06240e48b550e0e06843fd8b1b162638841b783ce839307fc101816b136e068c0fe8acb0402282c1f283d71742045c08c8329164506260ff820302d626dc0d180e70f36230c4278b2f03fa2b2c1cc820114163cec367818916aa2e840e4874f01c1062609681ff02d62cbc0fe8acb073207cc0d081db079e0dbc0c441db83fe3cec0fe875701c1068610081ff02d6282c19d8189834a2c4a096c1a303fe05ac5978f3b03fa2b2c0b98399040626dc30781a10bde16d42d888191696073c070872f031212c4073879b03b6230c09644b1840207fc5058203136e234401c8b3b1c220cf62028f8a83b7073c0ff816b165e183c1ba875903fa2b2c1cc82011416187c1f281f30f3a213c6c083cf0e720d0c351870716a906260b581ff03fa2b2c10189b7015e2d140568b031e7603840e781a3165e19fc0c4922b16a5072e15c80d2834307fc0b58b2f0c1e07f479d81a10395073e0fe81ff1e76183c0b581a1165d072e0ff816b165e0dd43ac81a303fa2b2c1cc820114163cec30f83e503e61cf445a88bf1182230c5c9834306762d5458980e10bc21d3c3c086cf0ac63c2438341a383fe05ac59781fd15960e641008a0b040626dc4918f3b0c3e07cc30185f9096612e4256881916a62d1433586670c1e2be40d1873d11822e4c19a834316462d5433d8e0c83473cec0fe81ff03431c4c070416b9e7606840e5816b1eaa068a0b5c20303fa3cec0d0816b139207fc3ae875916a62efc3338669175e028403f8e1a8397080c0fe8f3b034205ac4e482d316a607fc16687eb0cd62ebc03f86690c1e1cbc19e8ced1d09068e0fe8f3b034205ac1b987db03e607fc1ef8619034617c42fb85630ad22ed45aa8b6d01c22e4c39d870d1dc61aec3a541a383fa3cec0d0816b0fb607fc0d1833506860cec5ca8b55171a03840d2860f1df23b8c3f988b51186072c2ed8bb70dc63d3a0e5c74f0d9e3d3a0d2c61f07be18643fd86bd16ce1d2a0d1c20303fa3cec0d0816b13920dcc3ed861f03e607fc311877717264a141e787ff109a2234460923d25c23cfc5d681a51e46072c40f85b7034616cc40c8155182e2ed20e5cf3b034205ac0fe83730bde1a3c5a981cb0c1e0cf439e41cb840607f479d81a102d627241b987db03fe19a433387eb175e01f414184b11d0612120d2c20303fa3cec0d0816b13920dcc0ff84b3097220645a9866b0fd601f460041a19e760f9410181fd03e607fc1eb820112ce2e8c54789e303421afc38c8b550eb615a40d280e1074e17840e78da50396366433f867b19a210ec16380ad0eee076c4028b19054a089c19341cb83e63cec0fe8ba30406278c1008a8f0e322d543ad85690d7e06840ff80e1074e073c6d285e10d4e12b405781cb059a322c334860f0b721e0445f873e83971ddc40f877f034e03920d2c201151e1c645aa85690eb61afc0d0820313c607f45d18f3b03e607fc0d28da51eba073a0d2c1fd17463cec0ff8f5d0e322d543ad86bf0d4e068410189e303e607fc0d28b9303962304645807d1cfa0284333860f0b721cfa0d2c201151e1c645aa85690eb61a9c0d0820313c607f45d18f3b03e607fc1668c8b034a19ac3078d9301c216e439f84b30bc2206a38cc61f07ca1c2c31c89671b4d1afe35381a10406278c1008a8f03fa2e8c79d81f303fe0f241a1833b16aa342c07085e10e321af435f860f1b3616e42b181090e7e1dec45f807d00fe1e046458819097219ac6d2471984022a3c1a18b55066a2c6430f8c1c8d4f0804547861f0d461a9c19a8343163230745aa46a78d46080454786a7020e1c6468546a78406278c3538c8b059a068479d81f30f9a18042fb84b1073e3d941e747cd8406278c3538c8b00fa0b341008a8f1e76187c0fe81ff0c46220c6c487cd0bf216dc2d993071032366c60bc03524a51f3610189e304022a3c3538c8b00fa0b3435181a103fa2e8c79d861f03e612c409d87cf073e00dc3dc8c1702a230440e38b550eb60f3a353c6a30406278c30f83e507be069430781cb059e305c3858b550d4e4b2c68541cb834a183c10189e303fa2e8c0e58da50cd6364c259807f19c61dfc07280ad015e1f32671c20313c6069430781cb1b4a19ac6c9807f04022a3c1f283df0fa239046718d0a83971d6410189e304022a3c0fe8ba31e76187c1f281f303961c2c5aa41a58342080c4f18201151e19a43378da51b2601fc2db81a50fa206cc67581071a1533ae1f283df19c5069610189e309720b4c67541a19e760efc1e0837d034a0de40d083811916342c6d486691b4a476410189e309720804547861f260e158c2b48d9b1cb62d528eccc8b1a16080c4f18201151e0f941f48035006e49fc60b4fad8e7e12cc40d4fab83fe080c4db8b2f1e760b341698af70cd22d4a7cfc66717513b760fe8f3b16363e7c39b816d14061aec5cf81091db91cde79d8f9f14062c6c35181fd03fe038439b86bb0d7a2cb4583810b1dbb162c76e473783fa07fc56083a70bae27dc5d485ab1f561cda7cfcb1b0d463cec0fe81ff02e205dc070871f0baa) (ReplayFast.packedGroup 6 0x7fc79d80e1025a3cec06e80df02e207f410081ff02ee27e41a18569040626bc3ad81f30e3e17541cd80e715a216ac1ba873d117e23043c08b93096612e41668ac5159a19ac3f540e781be0e6c06e85d50e3e04b479d817103fa08040ff817713f20d0c10189af0eb607cc07385a9158a199c3378acd0fd60b4c1b88ede81cf3cec06e80df02e205dc073839b0baa1c7c09681fd040207fc4fc85690eb607cc67440e783fe080c0fe89af096612e456286671599037e096875b01ba3cec10181fd03e607fc50185690686039c35180df02da16b44df80e10baa03a401c84b7031205cc3c083c1059a22fc39f87eb0cd227da074c0dd03fa07fc79d80e70c722c6c06f816d124a03842ea8203137e16b4351812d140615a43ad88d103e62e6407484b30f02162c2c3846108ce22b47d28b9d0df21a6417c8637085a3e62074c0dd1e76037c0b681fd173207fc0738639124a03842ea8203137e05bc2d6812d14060d0c2b4875b0c3e188c5cd80e903420fdc0b9866b0fd60df403e813b020e11645c1864710e218dc35c8b9e82e707f410189bf03e62e9477f84b902e506860fe8f3b01ce2c6c06e80df02da16b4351812d14060d0c2b48175173e10142c58f8a82eb04240b5c1550a0a217c3db40e983fa080c4df88d1006e1dcc07440df81ce2c6c79d80dd1406234410181fd03fe26c4560817501be00e4594816b0b52169c2c08b2b1c220cf4596416b81ba3cec0fe81ff1582234410189b11406037c0ba8773007200dc2eb812d01d3221c2b4875b03e6225432e40df83fa07fc79d80e701c2037456085d7040626c4351812d14060d0c2b4875b03e603a40b58b3101be0f041668aed0cd619a45958fad13ed037e0ff81f31406080c4d881fd1582175c0b58b31074e037c25981a51f3e2caa0b5c2d30972037a074c1ff1e7603742d585a913ee2cac337827281cf3cec06e80e9034605b40ff85a91656169c59680e7166204b40ff861f0c32194428e8405165103a610181ff01ba3cec0d1816d1362039c59885d7025a280c2b4875b02d5039e0ff80dd1e76068c0b685d7025a280c2b4875b03fa07cc0e480e715b2068430388690f02477442688bf03b62bb40748b2b0cce071c0e789f683b707240ff83e507be19a44fb882125962c1a074c20303fe26c430f8623059a02040748485006a00e41fb845f1651071e0e481ff0cd6199c57c873d13ed068606e8f3b034605b40ff8203136204b450183430eb607f42598b2b0cd62bb416680e1074e06840d240e79e7603740b681c9040607fc4d885d7025a280c1a185690eb607f40f980e709662cac33389f7038e073e38880e0838f05b40ff8203136207cc50185d70392039c2598b2b0cce27dc3358af9006e0b3c0d2873d038e22ec3dc8152839307fc2d585a913ee199c59540e7806e0b3c06fc0df0c0e477407341a5840607fc4d881f30bf212cc595866b0cce2be44fb8b9311821cf20d1c1fd040626fc79d81ff034a3bfc16687eb0cd62e6c25981a2834b03740fe81ff158216b410189bf025a3cec50183430eb607cc07081a1034612cc25c84ad17362e945ce866b0cce19fc3f589f716fa0df439e83a51f21068e79d80dd03fa07fc07081a10baa2b042d6812d140615a43ad861f0c220f940f983df0c320f5c1008781117e1fcc4fb874b16ce1ccc34f8f8d0352045c194854f068106861ef86190e1a1d2c5d44189807212dc0b9cbbd0c0d05ae0f98894825b037479d861f07ca07f4096816d02e22e9c38580dd1e7604b40b681fd02e22e9c2d681ff0d463b7407089f70baa2ea41c0873f116a230c0b583bb0ea105ae351812d1e7603740b8816d03fa2e9c76e89f7070216b439f88b5118607fc0708ba90baa187c1f2816b07721d3c367870882d71a8c0968f3b01ba05c40b681fd174e3b744fb83810b5a1cfc46081ff01c21d5c0f98b9302d60e8458c416b83fa249430f83e50e121b84706412d81ba3cec30f83e5025a1cdc385412d83fa07fc5998177159d037679d861f07ca080c0ff816b12462cbc4db812d059a0b4c57b8b530cca03745aa870b0da61c2206ec16b025a07fc10189b701ba0b3c57182c716060f140fe8acb0402282c1eb856902e6054c08b811910262c8a0b9c16b025a3eac30781ff040626dc1668af71e762cbc1698b530cd62d042da83c10f6e36040e7873c81bf07140e692f102a503760ff8203136e0b3c57182c716060b3457b83e507d200d406f80dd04d2099c14d82bf1cad04b60fe81ff02d62b2c1008a0b040626dc5978f3b07ca0fa40968189038a06841df837106de2bdc58981a516aa15a40b98153006a00dc93f8ae282e707fc0b5818903fa2b2c5978f3b01c205cc0e6839910461ed20d0c1fd03fe3cec0b5812d03122b2c070875702e607340e28b2f07320804505861f07ca07cc0d181c916aa068440a823311861ee43a781530d9e158c38386bb169507262b483431d1d068e0b981ff02d607f45658203136e04b459783990402282c0f9803715c6068c5aa875b068607220b9c1ff02d607f45658f3b165e05cc46881da831307fc0b58b2f1e7607f4565817311a206240edc0e10e3a1dd20c4c1ff02d62cbc79d81fd159605cc1008a0b040626dc4688189006a00dc57187730fca076c1b8836f15ee08345898bc304261b9474941db840207fc0b58a0b025a))) (q (q (ReplayFast.packedGroup 6 0x2be60058af89637111c12889889633148c21446b9800e0bcc35c4b0797de09dc581c2b904e11dae291876b11c51d9e3b381ce95f303ac8fd80cf076607b2576c5870e6e2174269473f8802495456c43eb887e092439f83e707d52b66291842682bb05740b0857b00cd2b462b58514959b1824309854c9597026c04f85cb2529124e24983ee958317948f74a8f8a7e10e2459c8b30d612a361d78274943b07fc101809a941706740be466b83ea19aa501c43f249127de4f0842493eb18b431586ea93e710fc03c87370eea278e41c882d13d926fe41c842693630ea418346a796be1a9a4b3c3a912cd24b6316862b1259259e1d58dee924b0e1c94a48d98e52249233bc67701460e2446c492d8a5e23dc274492587121d2a477c2511ba1234e01783171c720902468c3ab0485230630a861b0a3922fe0128240917718b431586830cc61caa456ccfd1702046c53448a58c5e18b4315860b0de6383437446cd804a1b3244ac8951716046453a4895823e047450a489394e6046c5c4429d89d20a74276488d893a1a444774883841e204e409907e853b16ec28e4297853a0a5c183487590fa1ac240dc2b30b691fce31591ff10da083c10886b3048a09dc39a823f0cfe19da3f7c12b00211fa68ff91ed10da083c20086570d611f7e13b895082770acc09d47dd805e18b43158323095a0904375853718211e6e2908c5688d318a443f882b2422100c23480028df31f941074281850209fa353d07f0df21a9a371c2490fd51b8639b885d11511a9e83f86a720c61b843cd86e3210241b41fb862d0c561f743ef904f020200c440d84e911ee234a3efc53f209d1f7618987dd105a222444c840308fe092437b822d1f461ab43f4868d0e6a47fc92c47dd8ef227ca3acc5750e051cde03c80028dc71b8c39b875920fe41f428f85250c56413c0188439087a1004412887304923bda3edc58713d51d6628f862b20e641c4292904d006210e421e87588e6f1b8c28f908d0e6e19848488ced052a1f7c1b4882920ba483c2104737840a18a441582950fbd1b8e3ee86e320fe1f6c124904505e604cc39b8dbc8dc741cc83884d510a621b43718a8c8fbb42343edc2050fb6315a3cdd06f2112422c1248dd11f761e6c84387ef04920c4c11687e923fe1f723f7c81b20a11fae189822d0fde2d723cdc163053e1fca3bdcea509fe3a1a370d0630d4e1e6c3bd86e08f371e6c3f58249087e10044128873059d21c621f840124aa3b923f5d08f0fd61c4242fc43f10634834200481b820218bc40cc0132425204e17990408fb708143ed84d48fd70bcc82447c1848e37d411583e784ee0f9a3cdd07520e610fc3acc401105221f46de86e385e640fa353c7590dc61a9c3cd86e102c60a7c15b907b04921fac83f868f09fe3a1c3ca87990cc2412a370c6e120e51e6e35387c10f351fee2dd83ee8f83058c14a907b053e1f043f5c53d20f91f063ef8bed04351e6e353906f20e214f43cd882b1d2a08143478163056e1e543f590768ebf08143af87c124211fce124820504361e643f887391d851f7609990428d4f058c14a829f056e1a9c836907b0d1e1f743ef8829241e135c74c85850f2a420a3efc68f0c56100c200847f087a10e42198005004e127407d809e8fbb147c26a885523ae086a3cdc62b039e10043ee8fb68dc7418483290690f36419c371853d040e3a4c3478163056e1e543ef906b10561fae33086288f2b12b435f879509091f7e31581cf08023ed43eec43d24a11e6e278879b040e135c90887db90a647b439c84028f9b14f4274479d880611a426b451b806210e228cc51b0c2614623cdc62d0afe16142c3906b20a61dfe1b487328eb31d6483990690ef7092421f877b053e058a3bdc79904561fc441b882b13d91d7603c89f48eb7083c354865e8eb341b40b1829f20c61be439fc43f04362fb4200473d9c3a21fa39dc47308f11ce6233846b0ee11cde43e87e28e3b198484147198b0a19849084711849210fc4404707a0fe1be627f90408dc713fc81e46e189fe40fa35fc2911c0d16762ce80dc8d7304545f7819d0fb91a9e27884f3208d1a3e14382ab04e10cbe03b832e8cd71d5c4184235840608d2307c0791ab9180e3ab889282eb158c0ba43b783f60eda2fbc0771b0517c60fa887480ab16dc02a421587e208522f0c36f181d0b4e102877283531d6c0d441c78976071a0d1c69903450626169818884770abc11d45d79ca6312a2dacdd71bdd16ae1538a1c8b47004c3ef45a18c7e3892096c6bd025916060158d5289c70404271456986922f6a28bc92d1d2d12e62f18c14896f07f465844b180f23152256c69b2485121634d8c58889b0acc75543c5875e204a09dc02f02750efe31e81d281330e3c04c43bb8aea396a060c03101810ee63278dae873318f46a8427b8c9e09ea1c0c35716f10dd61f8844c868715bc60d4341899a2f1a19ec63b16b50be61ab8bc48127171c04942cf887e0b1e628865e857f13c4109cee50a4236b20edc57f0a3e13b20e7c449080107261a98160838f185430d84bd082e10540d2c63f0a2d068e28684e9000e4a020d0c3d507c60c920c4c4b901ca22947b441778b4618242d0417389ea48420b7c52b084d04ee3268323048504b61c6835101d31d2c309870a81cf16fc3a540e187121c9c3a540df83f20cec94240dd83fa) (ReplayFast.packedGroup 6 0x1e9c3b987e50ed238cc41681c509ba1fcc315800b000e0bcc27f81330802044c122843d029a053c59380691fbd137608a87f30086431403c84ff040a010c5c7921d0ee61d94818847f0fca1e9c35c41158fe61a8c104873b022e010c3158d8105e613fc1828c011896089c08a8103110214f426e913506560c4c67d4881801610e421e8249110104568988d81022a010c6008077177e41f2625c73b1b26040c7818c4b223d364e39d8f6322ee312e021881b1801045627f82f3040a1dcc3b291e7243a1f943d3847f022a1ae40418c4a980344bc08191a68fe71fcc1028c01199b2e8c03c87729803333431c8c00999b33343f982050c5601d40e287730ed21f945958277041a0914593863922f133360218d3e9657081403a922f0f8a0714139827106b60a7c0bf806d08c211b45954b278016090411f830b164d2f1e4158847199a0ffa3f9cd9902061cec31c91ae8e7700043f984f1178e1e7439d8628978f00043f984f11b251fce31c863d22a6369c2788ded0f3a01cc03c8e0f0fe618e431e8ba31c36447c5df8bc69c37010c8ba4ded9b4e13c41028d929b4f1fcc31c8ded22f2369c3ce8ba29c1f383c27880770002364e6c9921c9c1f18f431c915300ee0814001885d1c1e13c426b921d08ce1d7a707c0771bdb08146d380030c722c6c6f64e078906100a5f6c5bf0b352ea61028bec8fe718e431e87f300ee01cc5d48bc68f3b20ac42d879c8fe7000431c863d07ee1fcc6ba8bed0c7a1fcc6fbc043229d364e001873910fd1fce6c9800100061d9490e847f10ba133c1fb86390a32010c0058b1b09ae11848d4863d0c720c1412987f29bdb010c8d44d938c7213c427980431b263b5440d473b8e721cea6ebc2050ee936be00080029b4f13cc6d34dad8a86383a6d4cc5710563b225d0c2491741366631c91329b2713c469f4d538fd21d9269fc6392351342e13b83fd853e0ff267ec7f1045932f60038e6d197a287262ac0eb01392fb60018b1a978f1a9c7ff4bc38f8a05fa593c29f164d2efe00580b30572128c0c680d4965718ac00580771d352c6e3158ab1801627ca22ac455087127ce42e882d0f591f6e279862b001620ac42d87ad9dae10023b5c52518ad072600584a301662c8415c80d5075a3a7a021c63d0085067600087748087010c0ce81c90df3454408090e6839306740218b5b214e18e431d9153229a07244be419d833a010c00091510c7218ec0819153229a444485384ff087e01e4558419d808618e431d915317864532021c043033a18e46cd86f90c761c1e87e8101233d1be66c482f318b2081427f843f0e221004440882d10520914719887d1b7a1be4080917720fa34fc8d846f9a1de36cc827419d808606720e4c829241e1f6a0cec205033a31546d4863b1656364a0cec205033a13cc685419d8c7243244be8829241e10845c140438ed6010c102862b001631546d4863b233e040c6d680790eca47fc0998245049245cc11f829f1aa62ea483c404387ee1dac102800713e610fc31c81c909fe0bcc021840110621c4441684990f5a1f9c39b8003022a2fbc039819d04ee2fb45e3809b02061be40758ff0839310fc08b8205083a46bc6cc810300f21cdc3b28e11107220b43c38483084a100458d9035092e126438381c91fe527ce10289f31b011dae1028cfd1b5e315427a8bbf08de1dac42e8471000536be67e8da89b5b18ec8964da98c76430a67ec20519f9369e31c90c89b4b13d426b4d9ba20604048d74b9982ce2e626ccd133020646ba6c9d0fd01fe44b262ccc59020604048714d89a18e040484a4d83893237b444f446f8a4611ba6c0d0c70206427258cc36704e911be314883710b62c6426c846f0ee9357642688689aa7126403647f38fe6349a6a8c2b902c5342e21f8401105220ac907862913d611b44184cfd887e148c5bc8ceb08e63762675d1df15b11086278842091c323849014ce3906e2e8a668c63d202932c6000921c991713fc3f447938f26022262cd10101fe44c262ac63b0c724682628c5ed03d9312e80681032065306e31e914c982f15b40344c158c7640ba607c5cb03752e2e2798b8a980341fc5d49178971f01c410282f3171d2e365c6910297db447c5d4905697b701c40014bc7a0422ea47ff4bc5837224161c38904978710fc2034bbf89ea238a4bec4f112f92ef6038877281731e5c05c47ed8ae615dc2d140b7816e1fb48e94677852a33b40b1867f0ced2eee23f86b8976b487491787e508fe1eac35c4bafa46e083a5d6c6f50cbd2ea60058b6c974f09241074ba5800218a25d1c2490fca1fc45d0c20d07ce086a5cfc243068e08fa5cec0eb00c52e6e075809a9733045c0824b8d81fe44ca5c5c4f121912e0e84a80ff21392e0618c824296b72d6c8884b7d8a6e12125bcc523244a2b625b6cd5f0c560ac438b85811bee1b925adc0ff21cd2d5611f8243068e09a25a9c24b227d2d16124813296770ac40b1475b84a21d6a599d15309fe429a598c44904a2397237cc6a721090b4e16986f8965f35540994af98882363239fc7e702651b8629186e0880f13c439f41c995f21824306860b189e07242038458839303ac005800703912cb622084248ee3161c03c87709657161c03c84f50ee107262d181c900cd23864708402965305740314b23888220c2021c251029e11240e7825d0085)) (q (ReplayFast.packedGroup 6 0xf643d385890226003c21f84011052483c5b88629180113ee3a086788463044c11884fb11c200042c48113001e429c75d8ccd216a23a48658521115221747198517208113ee1ec8007218a161c27989eb00f2215c42987c323da100c23f8483206233b414a835b1416028a118c58902ce133c082828f09f608c433e827089f713ec407c28f0e8219ca313c14d028911be278843f1b61096e2788db0847737fc47f825b02520a1411d4003800611bc313843f19d611cc5bc446f8006081e000846e80070f6486282070c4e203c001420787b243142798207235614944c8c4d511e7216c5d2420787b2431427985890226003c10388e922e9081e103846891730a3c3b1475f80022f6a2c4c5890ebe23cc599480f89e622e21afc80f06bd22e6239846b117123ce3af90cd09e60f648d685230002264439c8c568ebf1d7c3f9c4f30e33000438c47a7a25e03fc87f42bb863e0aec121423b84760c1a3afc5890ebe2e0c29187718cc21b060008dd88d6f10f456c46298a4213522c4c5890002433427987708b131adc330858900021e9c3f9800102263aec8538629177a1b0480047f38b1200043d390b510ee21fc8eb8cfa8d6f059c35b47a789e6484235bc00b047a0acc32482750d6e090a3afc3d921891ade1d4836a8c1f0f5c1b543d9899e191c1ec45b5a3ae47fc5d044798a4a1faa001c00309e62174416887f13d6119c20143d987b211e408b81050d6e16d42798ab10272000400180772106418c330875e8b6b044c007928d0ec613ec13b8ab10fce04e430780770b69183e83f8bef20c511e623c88e107b111e61ec80010d6e2d6c23c87f3166511e655887e71752044c0078637251a2e345f7827704e609c4393867f0ce50f661ec80010226003c0058479251a23cc866447980022e2c864860f0272381482043d988f22e0c089800f0f4e13c4864928d219a19841ec47a788f2432c5c185250002264439c83d917051ae6149836104e516d600089f288f3044c007843b0d72000492b84790b6a19842c28d9b163645e22dace1b014e2caa23cc113001e10ec35c84fb09e6495c2da8e1b0b0a27ac42987a723fe2ecc03b807320fe418c7ff8bbb08f12ece3308bb29c370004841807713e51ae6089800f000210ec92b90cd219213c433086b917651fce33087f28ed70b8c07d43d98002044c86583d90ed6161427890cd1c2a4322479c66111e53856007928c9c1f1d04365423181fe003c11848b9917227aa702c0770e724872092c14f024937de39386788d6f044c1fb800f000e1bb414786b709f537b689480ff21f11ade31b86190c46089450e84950d6e19e2479c62910b623ca118c6ed051e13ec45883d707be08c2479c8a90b0e01e447944fb800e13ea6d6c28f12a127ce00589f289f71bb414783df07ca13ea4f9c00313e536a6330916e8c1f002c3074da78cc240426c0c64b1b592ece6c08ecc975b0ba45d686c88f5b13c43d648f38a3e2ecc94c46ed800e0a3c376460f91e610f43074d9b89e24842479c4f111e610822cec3d70c320f7c1b5859c9b330c0c14782249b2719848604d899056073a6c0c585092e38126a9c77919f71f9c5d04b9d8016001c5ce4bc380ea0714390922e919701d40e28bc3245d201646588050545312e3df88ce980344d407f91048e431c840934ab189e62ac25dfcee70d82401a3edc8ff0fb52ed603b80731ff90c5618a88ce975313cc7664b33a20e03fc89b4b2b8272420a4f9c4f313e52c9e224824b039e09744c44b1b840e1fce279800b1b5218a23a1c6c90d8a1d0c28a47db9bfe488c12d81290482088c16a83af1c2a0c1a023ce15008d1dd6360828d143916d600581c99abe0ac42da413982720722358c6cb0d860d4460c411580f21dd2089c043022a431402181150d62044c07f912e8227010c089811521fd1ac60218115022643fc08091a709e618b4315800f1a7e48fc8a782f30fd2214c210467790da36f208ac113022a2e0c08981151b1218e45c587f3040a1dc22a4c2770ec50456089811518b213cc3f986b101fe366417986770fb6092444b911f1b7a152489a46b18226045462c84f30fe618e45c682f30fd21f6c429889713d613546de86b10b0a147c88286f5090a441a08ac079164e04522a4c62d0c56152419186f2822b1fcc0898b1b020218e46cd84dd022a40ca33bc7f302661f9c33b4b2789e62ea43f9411589fe081408a4b1b8fe6059c08284cf022618e46cd82f309fe081403c8d528fe71fcc31e90a68fe7044c3f9863d16b51fce08987f311c313cc440c0010ee11fce31e86f88f3b47b41fdc00107f51ae63ce86288273002c25182b9164204e406a467789e62c6a089c63d0cee044c6fb46778c7a1ae40008103022618ac005800722221cdc31c882d1666100c200847f090610f433b90148e770e0c18146b982261cec31e91508cef19dc21b4493889238420e4cbbf0391122e245849289bb0bcc27f86b8822b1dcc5da41138fe6045426e80790225137644084dd022a059c08b81c920811ae624188e0822713fc5c784ff05e6081400580070ee6000c3b2921d0fca20b43d3847f0266100408986b9048a10f40a6814f164d220608a820500ea1dcc5d18880964f01a47d94881840a045403a87730fca1da40e284dd0c56220485a8b27048a083413b8b2a9103081408a80750eca) (q (ReplayFast.packedGroup 6 0x17340298049030e06fa02ec1f9008a07dc0fa89f9070e07ec4ca83cb078e0f0c0f9830b006a01ec07580f1011a058c57289b114260a7c1a38a15073209fc50887fd04161fd4748825500ee02da02bc5cd0381012e0fd804503ea07e44ca81f303ee27e41ac827505b2285c5138ced04e6012c147834b068a0d1c5118a151422017402b81f503f20d1c508834b14460d140fd8995144a37643898fa91e72195c12486390d8a28647a98631102e0c5c2c0405d83f207dc0fa89f9071e285c2fe83c3077a1c3402e8a250e5e208475688b502ce0d7a02ec1f903ea015e33486531441013616f8c3c809709d413982d9071e0c1a022c349008a0ec42b4812f0c1607c4192802b065101161a481f703ea01142bb8161004604ac02587ef009a245c0084051899a2ea2026c5c7009a06ec0e083870221012e6cb80930b8e2cdc5d54045826a07ec0fa8045000e005c009805700a2365c4e289c713822f14025806109ce35040c58110809707ec0fa89c51b2e005c003805d0b822e2c025405d920a2eaa025c1fb03ea172c2e089c313920fe42688f7a808b07dc0fd81f500962714563892b008a01741a4801102560584309861b037607040c383d107ba0e3c1368325056203e202ec1f5009607ec4e281f7158e0d24026c0f1011a2b94139404b8096013409a810f00c20fd4090813500ba0134025810f00c206841a481f703f607d409581610c26023c02d83c5135e24945d99294811f058430982f9001607dc0fa815d03a60c1404781b901222b3a0dcc613124a0234139409183ee07d45618abd158a1aa41fc8f7e811f07dc0fa808f01222b3c55c8abd15761aa41058f2e821f0d241f8896480bb012c02681350692043c0d0806100ba4a020d0c3f50206048600884e906f6008c34e832a821f012c02681f703f607d4087806107ea04844d78ac300b62ae40d091e302560be417d41a183f607d40fb8121135e016c022804b021e0d240dc812b02c2186c07c82d9034208d411f41b983f607d40fb89af008a0fd4025804d026a236c27484e70d3a15c473086d0824304d41a481bb0c2617040b0812b09cd043e940841b087a303c561406180c23dec76584ff1f3901860308ebf09ea3dfa030c4f109e63b4a025c04d00c218bc02540618c5604d41a481f903ee07d4185800b0256010c0b0857b087206e47798ec51f26190c79482f3021e04843d4404d826a0d2467e80610c5618bc025800b025606e422a8160809707ec0fa80110046013402541b98086044c7ba4061869207dc0fd81f500c20f440dc89af122e0114008812b05f20abc1c681bd065106e64828061869207cc11d81b900c22a340e086130b9a0584365802324f101860f9823b03ee07ec0fa825f069201845648ae519d92b2614380f1013d2a360fb81fb03ea097e4d789171b3506e60f9823b069207dc0fd81f505fe097c18389b1075e2a340dc89af122e016c8f18b8504412a36146826c837306e46a0819a8da307dc0fa8ac915862b1c5678ac515a60fe43688f8484bf0a1412f822084770d2409582f9055e0bfc11d81a1064a26c454642af8d921a6434a810506560ca415789cb86ca09d2030ccfd069207dc0fa80611396236c095816105f2184c6ff805b011e2b0c55c82fb8cae2b3a047c08f05f61ae40dd4dff99fa01844e588db025607dc0fd81f5135e019c04c83c504e1272e0fd81f50046012e025804505f226e44e086571395236e0fb81fb03ea37fc0088917011e236a6ffc1f703ea1fbc26384950b96172448b91e3116e2ea433947ef83f607d446d801080c30d2402ec1fb03ea0174030804d11b61fba67ec34907e218fc4b2d28100ba018402687ef8fde05723d7c96519f904863d781209bb307e40fa925b1429366e02280108a17142c5c54d9783f207dc0fd81f513f201444d74205840a10fc90b842523b63b4423588769b071ffc13f4d5f8496111c20c49b1868a26c265cc693197133ee15e831c915b0c8c0178240912b04e4008437f912a22b215bc37f041d0aae15b82aa99d7161c2c591c4922b192448a4ccd98ae44742c2911698af162c92e4915922a1a12628c02f0281235e00e88d6980330048ca858b224930062c2858722552fb6009837a97b72f6c8c0918309ea42da5edcbdb1dea42ea5edc4ff09e646425dec0cd18a2034240ac36f10292eee2e681be97670e3c1374815867220525d4c2e701f12e3634c800b09d2001431f80f697171a642754b838af21c0a5c0c6cb0d8615e41a88708940708145014b6d8cea19c41c885c50e952cce34c850d09d10b2622382c8965716ec26d8ad081ef03dc9404b1b80e6120c23d4ab1899219c207bc41b01ee13aa505c5e507dd27ce94084170ad639fa457c1930bce066211cc64b087508d611c82348c07176c301423b804a08ea427c0771b0505d62d981748be31d5c2f847db804a1f6a10ac21519b11bb631e86ec80b30fd402c47178c924b0a0d1c63f0345168e01085a28d57005c45745a18d32168228bc6ab0a2d1b9600980eb0042019a072c84f01c9160638b85810dca00ac1d48d9691c31a2c413868485570aac18347a797da1cb2332c6650d091dd631c928c8b131d04395423188920944753402b8c9a00ac1588d5f170208c21ecc0190ee90aee0158b6c839300cc0e442318b020ac415d8dcc800708c40018b8309e6) (ReplayFast.packedGroup 6 0x80429589dd150a3cf401b822c8353008c77541a7840607f40b4417f80e206820bec07b0c3e188c00d8bc082f7091c1074145919608aa060c20303fe004c04e4023804639b40608f5f028a39b4009801b1c7e06b47ac40c18c2e3a6403b81fd040203040188f6302f6050c39c851f120a3c0a0bdc0231cda001c0a2c2951439008e308861900e6008c07f81011d763c0c7b1859b0b0e03741ad845a8047008c30b8e98804705f42bf80730c22080c0fe81ff0c460804053817b1e06064c39c836901823dc47af84a70cc2126443f847d028a050c420830b005e008c8ed91d71e7a38fc11680d9116e10920bdc0a702fa1844311861902ce166c2cf80c1094e15fc0608f5f093205ec419889f084a147c21e84471f061db471f417b8d3e0fd40608f5f093201cc30f83e5040607fc3e1884308ee120c7ac863b1d76491c02c819f03423db43848649052605ec4da8b470fe23cf436a80ad23a505f60398117040607f410080dd10420d6c78185411e7a00bc628832311f6050c1858f6d1d32147c3ec80c11ec6161c454885510ae22743e18843242a05f40bf81a7039a0acc354849708ee120403f86db0352269a3ecc20103fa150479e802f0286147c10188fb1d3201cc3ec8f5e8c2f080c0fe82b90f45150611386171ebe208478183d707be03741b5835b00e60f940fe82011d76387422d88390b0e3d8c70b85410a3e0c9c44f814100523a62482c58710f124067858ec7033e39da47ec83511422d7246dc4471ca9232e0d087f08ed3080c0fe8768917b21e475148b7807a268245ad1db055121fe28f80c1109e3d7a0d6c61f0c4610740d64879900a136243bcae913fa042c579445ba42a1f0c1ac41ad88b606b23b6c20304021db2410c1fd03fe065240bc1d70341036e1f283df003a190c06d850d1b310b4e12382d28b3b2dc42ce46d38c7e0fc436948059b5e21722cec6110b391ff66d789be8fdf120c38947d989320a4a3d7c5230a563e823d4c649247d1e6e29582928f0b0c4c7b6477389323aa23b7c4251b5e20e23b6c02300c91da666489d5015e2dea3b3c20303fa128c3ec424d838a07f41268b908ecb080c0ff87848d53080c0fe876d13e1195e1f283df061207fc10084491c6e393c71586a905e634c432b81488d5313fc715825108922fd43548c2a8ebb1264212473d85e609440a447398c2207f40ff8619032a064c1b485988e6f0f941ef83e907ae39e40438ea28e5f06843f2471389fe32c2370c203040206e41af843d23fe35ac035400180021eba164c00105911b46000879a88d3000423446cb80021cf208ac0010229124e00084928d8f00045e146b98002482a329c00123cd183e0008e328bef00043b345f580022bb22e0c0010e6d15c600086e08ad300043ae4173800205ca266c0010e71131600085f688ab000490843cb800247e21e3c0010edd0f160008e9a8787000470543bd800236821bac0010ed10d7e000876486b300048f942fb800248ba17cc00110fd0b7e0009200855f000443c42a9800221da036c00100d90a4e00091e084ff0004465426d888206e212fc3f70477188c30c9230846b204c74941f387be183a0f5c69b0e55074e128824b1e2d021e0008086837b00f44d141b9800238420d0c0010ee506362bf835b01b9058616e826682bb0dd4384413f888e197c6598426826f171c492412b8e123064090c57509d10446121802504d1043e22c845d002e1f4a071c56b0b8a0fba05bc3b1028e07aa04cc0230281024625d84950b9219ca047c63d04410236262849480bb24ac008404d924e0042025c6430441012604688b6808b01241d8804503e6012c676827504e60b54149830706960d1c026805d011e3ac40fc81fb134e02640e0899f0c1207c406584611341023e02281f903f601241d8804b19da09d4139829305aa07cc18383470696013402e8eb1068a008c09b813f00c6070400b80930b9a1b1c27380611345017606188b70c2a0702026c2d503f207dc0fd89930186205c048404b809201140fc81f703f6012c14a805d009a264a02ec1831789013602483b100960a24149826b008a0f2c1de85f503f207dc47e89ff009a023c053836b0e1a283c4028750809b07dc0fc80490762012c14481f305260c1c1a3804513f60d2c50688fd052a0634026805300b902460fb81f9141a27ec02ec6571409013600891e3004622dc30681f0809701241d8804503f207dc0f9827100960134061805d11fa023c0c686b9060e0d2c1a38a0d13f6195c502805301c5023e1d881e903de008c09b860d1d7a004202ec0c30762060c1c38ae503d207bc1a38023026e18243068e671756252c008404d808a17f41e583c303f207dc0f981fb132626640c1838715ca26c41a58347133626ac4cb820b04fa1ffc45e88210ca626b44d485cd0cce2eac04f81be809707e40fb81fb05b20aa44c9818303de18244924049808a07e40fd81f5132a012c026805d03f201140fb81f513f20e1c0fd8995120207cc57289b106960d1c50a8a231422023c509828f0122195c3298249143228840298049102e19a40c38db31bb247f43638f4a812307e40fa8a2303f626540fb89f91202195c3298a191442014c0248669030e37648fe86c71e5d023e0fc81f703ea27e41c381fb132a24042fe83cb0786082c13e87ff117a208432b8a251432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd48ed816f0ee6109212fc1ad1e1624040c68ea0835b097c1eb802302fa0f94194861107be18640d6829d86d60a720d6c07d003a080410186ab07e20f941f486470002103c13481ad07da10c4180425f87ae097c100807d04061aac011817d07ca0ca41f4832d258e023a196c647040201f410186ab07ca0fa413483df07ae03741b58169004605f41948cf107da09361268e9884bf0f5c011817d07ca0ca4100807d04061aac1f886110c320fa42cf859b0d3e191c67886370c8609a41f68431060212e412f430186020cb223cc3f10c7618da180c301035110c60e98e37049238f2196c1a903fa080431043018602047c08e924e860306a40fe8201147204645b5427f82d23a32131c1690a0505f603e863b02f9097e1f283e904d20f7c18081ff040238fc78d8f670e7a3aea0bec07d07e2167403e869d02f908ee29e83b883e701f4321817d87e2491a060c8791ec5025e21f81b880fb025c0fe81ff0c32188c03e84950476098c0c9836903ae11fc3b64097818201f47ac825f0c32188c24a843100f6187c1f2820303fe0fa45dc8a1d03e605f43ba845f04d21c2c28e8657012d05f63238e4702f907ce30c862300fa12540f98cec8183188c30c807d092a03047ac423b80fa187c308820303fa07fc3118619092a08ec57380070135098e0c88cec831b06a417d87c5031901f603e8f588143148c149406d84fe098c036407d840607fc03e832d08f2028473143c58c8e0f1223cc32d08f20f940fe81ff07be0fa41eb86e10fee1d943f546e183fa07fc3fb8738865b075c241847902d211e403e8f0300f607f40ff876306d21fdc13b819300060a3c373407d88f206a401183e503fa07fc1eb82010fb201c40b484830dc201f4743819f0e26247c5628a071d4a046c08c88b1167e2c7479b832c80fb06a40e2807d051e20ca0c6c1c502f2063440b46e180e20d7c3c7875f105a1b847438403033e1dec044827709f51b8603881a903fa07fc0e2807d158a021c0cf8e2b0dc23aca03ec20303fa07fc39b8ac500fa270a39bc20303fa07fc0418081135d1b9e79687370dc2392a27dc63909f5072e24b81ca865b1b9c19648418a4a21e2419c20303fa07fc5b98abb00fe26ea40bc1c51d6a0d6223cc1d708f11fae0018e7888f311e43ecc20303fe39b4050c295014111e623c8f5909061db61ac88430ed33dc4330847b03fa07fc2bf8585032a040c7b146db8c2207f40ff861901ba31740c946a98cc2316a332c52310f111e61eb83df06d6184430c829d8b3e0372060c013053a0302218c00914390b3e12482ce885f13bc932440d890632c214ec25f143909ee0838a94849b187c1f2870b04f609340d4427b80460f941eb83250c8e0fcc4fa9256849b3cf4126864700020fcc30f82030c46080413d851f035a10c4321845f002a018c008824502263e043f58f8684f73cf43c2802307ca0f5c192861f0e1607f41008f671eda1bdc5cb8a89023635da126cf3d00463bac1f283e904ca008c1eb83250c3e1c2c32383f3049a06b414e827b0c3e0f94385802307ae0c9412683f30c8e27d40d6429d8046187c30881fd03fe1fdc4fa854e849b0f9401183d7064a187c3858647081a1e14126829f23a6205c3f8427b8f0a187c1f2870b03fa0a74217827b1e0510be0fe8f351dfa1bdc0e28b96853b07f47988f0d04f709240e28b64849b191c30f83e50e16008c1eb8325081a1a0413d824d1e0509ee1f283e904ca1a04323800107e6187c1018623040210bc23c86370c76117c031829d04f511e6340861f07ca1c2c01183d7064a103410182010d3e09ec3558f671c7e3db47b181d308f1103634d86ee853b187c00384e9081a0a72126c20303fa1e1412681c50ed202c44de427b8c3e186428983e507be0c040fe8f031ece3d6478d8f631d76071427882f3171100061f9800104f6193c0d682b30cca09c20d6c0230c3e184492b86a88003080c10081ad00d638fc00081a9035a074c1f980230c3e0f941eb83250db639d479e84490f0a3d6434d864b0c6e33c438589f48db7080c1008e65139a00e45174001835a0004002808f851e023a000c1ad07e605a43b680110002190c3ec4001840607fc5dc8201035a01ac36d884110ae21fc00088331e8521fe4198e428003092c000485790663a72000c1ad0001210610181ff177239c4419c1130fb30a3c1104001840607f410080d91372265c08c80008db7080c100806b004638bc7738e5f1d161b6c12587d88edb080c10081ad00d60fcc0b48023003a191c21b88b1104e1db47178ee71dde20cc745476d8c3e186400e851d040607fc5dc820100d61db44208e3d1d6e39a474a8f4d0892036427f89e89083080c100806b1082389c743877b164d2106101820100d620cc10181ff1772388c7158e4f00de1c4c23f87c89067080c224824b012e1f6606c89ce8edb080c1008e431d3a3d0c7388ec101b2092c0a789968db7008c71784491ddd06b61f2820307d208041338265004e00540324169840607f40d6802102d106b63b381ac8d5301642a7461780e615060d08ba2890301cc0d041ad835a120400681a689030ae41388b710c8a19920e6c20303fa23ec01183e507ae0c920d6ce3f1ebe080c0fe88fb0046187c3088553102e1fc40d481ad0f0a3cf20d6c1a9040607f447d83e507ae008c1968f6d0406) (ReplayFast.packedGroup 6 0x21ba30ec0770795030e01a80c28c33175467443918722277a308c5f51486042463a45f5821a041c52745ad8b5a17d459e85a7168117d62d485af169516b62d985b70b5a37722d5c3ad03e1167654d877c823f16742d58a39023e28ba2d5c119023630322cecb6b142204745b243b986760ee22c8c11b02a5153e1c183ab02d1152e24192168a3b16141e3404b856609d43248717075206a2023c01d0066193c11f83ed11ae012c1d7804683e716ac0b4836503e5140e25e845c847722d477241e58a1a08ea065c1e503ba032c13a890b06d512763238bea891709445a9447b84923f8421f8fe2886b3f5c21f8fd4886310c47f6843f1fdd10c62238449233910b62f5854a882f43cc87c852121e90dce1b9837d06f231b2207cc410b5e30ca1f7c8b508490fa624e818c87cb124420d43df89a23df428040b7816e07ba1ebcd7522b645ac27f90ac877b0bcc80043b98216055207dc3850331031e1e7839f035d03161258e34818703ec06180c5018e2dba061cb750186319219bc171066d0dfe32783b9176217940c6407d8286052c2bb807c865b00a40ee8142860f00c454743018b9a0e4c94a42b59fa60aae7f982f31f850a762f484170976093214bc4e9158213b213fc6990a1a0002135c585079509a603b84990d51000600084e884c712f426492b481ef092c6e84001800203da023c001008d097e00082aa849b00044f940e38002038a11dc001171908d600089b0843b000424542158002206a101c0010dd90806000879483ff000414b41fd80022f220f9c001107d075e0008cee83a7000415a41d1800208520e6c0011b99072e0008dc4835b000410e41a980022ad20d3c0010b21065e00087bc83230004312418d80020fba0b4c001060d053e000862b253217945d884e9125a1fea06ec757074208ca06dc1e31f3503063ce8402815f161c1e34089828601f61a4816480470004080801708a214fc21a84390c5618c40b4928109c62cd425d85071415000603e81ff040634e473680af08fe075c0d480011b5e0d6442e8791035a148c011835b01ba09cc2bf8277051e134c75d80891e3604343294023883a184431180db099e1ce400581a7094e008c30f854d0352148c0eb8daf1092030410181fd100e3a62000c001015e075c06d81fd03fe15fc6d78849032e11fc060c36901b6075c3b440af832202bc0c8818d029e15fc060414f81b6053c41041919d32036c0c681fd03fe0644000857f032e0da40d685851ee106b60c68f628323036c0eb8daf10721ce4003807d0086126430e40c183ae06a47b185230181063606d81d703fa07fc08187f7104215fc6d7818d10923a6400081d71ee21264330847c831b075c6d7883903ae036c08188210afe00040d3802106b2210c0fe81ff0fee063423e866111b610920c6c1fd0406072a0bec3771725053e00581a6800300047af851f0352053c08d811d02fa191c100807d04061aac06d80230c220f940fe81ff07be18641eb8325157e2e540c881030b32063467883028323036c03e81a907ca07f41ef82010e722ccc75d8303020e0dfa0bec07d0c9e00cc10082030d560fa40be41698c5610b420b414f829e036c100807d04061aac28f802307ca0f7c1eb8169001600cc39c832516660c0c0c6c07d07ca0fa4133830111ae10c20b4c0db00fa05a4323868119e20acc126416980fa036c10082030d560fa436d81690c9e05f615988e116a905a606d851f00fa0fc40d4802307ca07f41f483d704020c941338301086200740088191143e047c543414f840201f410186ab0a3e036c1f281fd07d200b4066816911f6073436d826704d60c0421880ad8c86307a000c0ad03ae3aec0d4807d07ca080c1ef820106ea3d7c3c486ab0c8e000471f8cf1087a0ef418189890616091446b83ed03a502b60578f5f015a3aec06d81031042075c1ac88431ee2080403e82030d56075c330847d08f6125c23f8e3f03ae06a40a783bd061605f474c8f3d134a14f43c2417d840201f410186ab00460f941f4823b00660ee47a284b919b209a2057c7671ebd02b6011861f0c2206342a68767035a008c308861f031a153430c859902fa036c0fe81ff015a22f40398cbd032902b61018201134e07f450f807d0d560f941f480af015a2a8c532842b153219fc55686550ca228ec55782690dba07ca0d6c20100fa080c01186110c3e06342a686ab03523aec0a78e3e831b184430c85990352008c1f281fd03fe0f7c1eb820115522edc5a781191ae60c9475d814f020e34d471f88ff05fd05f60d480230c3e18441f281fd07ae08042a78aa9176e04641948d7281b718441ef861907ae0a7403e8d3b035a05f40d4826301b63c44785852b0526126413f40db80fa0cb4131817d0352097c1ba91db02d2036c7408ea91db2067c0c640db82de10f406d825f035214ac0b48263035a008c03e832d06ea476c0e8850d02fa187c308855307ca07f41ef83d704020c24194837f113e08d212fc26302d2097a196c26303a213bc0d6817d03520cb47ca8f8f1e1614942fa432d82fa06a43d7837505f6476c90784d5113e05a475141d1835205f430f80230c2206b42a981d1065a05a4281840f0f5e0dd474c91db113d103e281825e865b1a7c27241d1835a05f430f80230c22154c03e83f1035218640eb9283000e074421e816904be)) (q (ReplayFast.packedGroup 6 0x34cc69b8b1714f234042ac84d10ba60df40418109023a3b3c19bc1bf111d0376165820b01ba2d645a68b51141e134408590ac81bb0ddc041828310020e7c0d9810d020e2a9a063c21f018e378c61b8b431a4a328c6f28ddf04160e5a063c331043e031c06e424f84160ad4125901281bb31c45788c9d19422f442fa8c9f18fa07dc1bc84d10c06093c85640c7866e0d740638b0b167e281c58e837706e5031e0fb837d018e348467c8d1f14de03742ac81090f7206ba063c37d03ee1d5c10583c11aca376c6f083a1021a315c06343c183ee180c6b38d63072f043426890ac86bb30cc5fb8c0915ba0ddc0fb8602866f0f041658c3317ee302461a8c3115ba28cc08e810d0ab21344281858b21b503a61ee83e301d10bd6331863680af198c02b87050d6a18da02bc6630e6a1bd41ed833106ae0d441aa834b0cce19a431b821f0d6a2e0c38186130aae15bc2ba874b01c2104c386869f0e4a015c19b850105ea34346018d1b1a4a34f46808d331a6e0dc41cb82cb095e16a41fc85d309a23df440f42f587be0bd46b08d691afa35c4545835d1af10f7e61b8c53188a30b46268a3f06bb12bc1fc810b07bd0bd6165820b0b5a0bd46ce8d911b56368c6ca84d107f2456a17ac3971e3a45348a9835d05ea13fc0b3810706022d322d6ca9d153e2a9c1fc914c8a0307e453c8a3f04163c6219bc3370b5a181428086190dae3daa30cc1f9145e2a0c543820b09a23caa280c3770bb61d5c30c82cb0c0619fc6a78d4b1a9a29ec25783f90216140233fc7570736208c40a46198eae18643a888cd119e2e4c161867f0db71b6c2d485af18851b6e61a85a7186119fe3ab87810c4212bc617867f17c518661cd83a1180918162ed87570d5a1d4446686050c322ffc5fb85a9095e1e02302c1f90bfa18145348a6f14e60fe443146198596176c3568751119e1d5c5c9837114d600f430c46ad87360e8467a46198bb61d5c3a888c9119e1ee45c9815306e2047467a45ad8eae186416585ad1a6a348453a8d090baa16a425781f907360dc440f46198eae3034619840f1472311c1d084af03f218622d6c20b229a454c8a884f109aa229c35643378eae0cdc6ac8d151b862a5c6c38c2703f2042c165820b05e90cde3ab85db066e33dc6818bf514da0e841b882cb03f23b7a19bc337180e30944368c28866f0ddc165820b0b5a0cdc6ab8373152916b66ad8a9906e707e430143378bb613448b68f2b0dae35241cd86da80af228c02b85ad0e9e2264308837303ee21bc5288bd7195a322401e833690df1d5c2ed886f095e21fc40e8a4f17aa1ee401e8154914732d46578ca3193232ac26883f9233d015e02b889998f6324c64a886d192d015e3ab805714a2329c5eb8c9f195a31dc0fc803d0b5e12bc2ea92f10771015e02b886e90ff12bc3ab83f90b5e218c5228c8303f21402431c5db0eae0e8436b8f852525015e02b807b10c521be64e8ca118fa21b626886d72361218e2ed8757095e218c63f8a4f19520e8436b81f90b524a4a431c4af00c21e942d78d5c8e9f2bac5788aef15f616b457a8af3074212bc03087570bb61b5c94943a7874e1d3a2a6c60d0c3615321e3c073078d1cfe1798dbd04921cfc44c485780e60672427c43f1b1920fe5c187030a0e4a02419c6970c72383a090c3f5090a3dcc92381210959162634b8588868714345c5414f8c5a053a090c62f0c5a18ac1a181211c192086231819c903714240c645ff8bfe36f240bc62b0c621b220b5c56302d5204625e84cb019d202e089862d100f10fc389c7131b911fee23182a88fef167461d8387038109ae330826a8fd700a44c743e989420fa23d9c661093209aa093cb5d024e1ecc451478d863e1e323ecc57f109d1f162f1859e8f7b10fc1f747af887e3b923cac61b24d51e4603b81a0817301bc06c80b906e9116e038845a8f0b13a42f0d299176217942dd88f703190d761b785e110220d7219ac2cb06ee0f3a0c5c38703162eea0d7c335023a05420b6c16d035d08d61c182348977179425d818c839b0b5c1f183d503991df640284d48ef7191434247738dee48b415446e78cc2162c1e343ed8c9e0fb22a7c28f011e09cc13882251e660b5c2a745458c8e1b9c954844f0a8a06323b6c25f04e11da622389f71ad91d9e3b18d0b0d011d9643188c88ebf036401f473d9baa089239cc06900c6132c22c45ab832a16ac0cc47379b122e8a38fc44904a2083c57f865e880722cc20147138a3e3d1c200413d827a066a376c499242d024e7d385970ec60da404981988cdb19b439646e7806210da370cf4916b903b6076809c8bf314fc2fc45ff90da0fea0a7c14f09d917e631684ed0062053a0d2c1a50a290b6603882fa83b30b6446e41bf8bfe17e40ec4187871217340df8bab030d140e08485b316fe06ba215c56d0856140a36dc75706de1c7c76f46ab86d60eac13846578c7e1a6471644158a12105432b86150c1210ac31d848f083638b400280170c621a7c34e84a70572185421586090c26154c25386ab06821a12355c0cb0199105620a8413000e18b4275465789ca139c3168e188cab106c4058412814b191c05246518ada06320e5c3a9039515561c4816880ff01fc0838fae879b003400785ed0bd2050a1e4d20507920f342aa81548c4b01cc658462386ce05a2310c5df09561e0230fc55f07f2) (ReplayFast.packedGroup 6 0x3372074c1510f760e8c2b181f9067203a40fb8c99041604ac12a86a304521c141a58d6083ef1d5c2ef860681cb01ac64980e500f6020c07c8b3902fb00841c985cd175601a2074c1f90f7e03a40a88dc719260e940be41518ac60ee2074c7570c020ee46e340c59a2629b465f8d1b18de3444687856303f20cfc16283a50eae12a42ef85af103e0df41b88b091a06173470184611a2d02c60588d1314da32fc68d8c6f1a22343c2b181f9067e0b141d287570952177c2d7881f0f020dc4466875108c2118c37882ae81631a34062815101620b2c07440b19926274464c8c611922323c2b1810b006e02c425485df0b5e0f22074c377041607ec0748fdb1fae196444388371dca05bc2138fd9217a3f12074c1f9067203a401b81f70ac627bc4eb89e713ca13e43ab83a50952177c40f41fb9faa092c8a041518682224403d80a702a20b2c072415183f20ce46498c9918c23244647856302161d5c1d284a90bbe16bc40e929310d21ee442881510936118c45a816e81cb0ce41bb820b050620043ff80e51b8236ec232882081cb07e43ab8777074a335c6698cd50ac616bc25485df0f01031619c8a5d14922a745498a91058a0e941bb820b0eae03944ce8341112201ec05382830ff249b44019285018a0a92072c4a9058a0ce40fd80b10102039419a412b86720ddc105812a83ef0ce401b810b13de275c4e88757074a0ddc1059260837b082c7df81bd1672042c50241bd821a09ea0a4c757074a08ca095c10b1bd20ee2084c6930c8a09f416d82e1021e07dc19b82b50c6218ac346867b0cce19a433e86470c92104c10f81490c26182c2b781bd021230c46228a3717ce2fec5ea8c41095e1d5c1d285db05860cec1bb8b930c0606fc4678c0b0db61d441a5870d0b32167c081812a821309f416d81bd066e0ad437a810917ee2f8c5198c2f17a230dc619833b02160b0c25583770eae0e940df8603046616cc60487b915ba0d2c294839316d207d61d88168821312bc2d781f504f231345eb8be917fa30e43ab83a50bbe042213cc5af095e0bac13c841f17a630fc5f28bf906ee0b0c19d81be84f30fe48ac91bf22fe3ddc32d88890fce1de413c42eb8bb2176c61f42798b5e0fe425781af10d2083441e820f06ee09e42258de71c9107d62d783f9095e28b451a8a29147e28ac51c85df05860ddc3ab83a5083e207440f915910c20bac1768504837b07e451a8a37146628e41fc841f1ee9052613e82db066e0ad43848703240e0f6c19886a30e8e063417784af037a05240fa81f90bfa28445178a37147e17ac1fc8863147106f63ab85fb188a300c51f83f9021605ac2238f76829312bc2e88337037a16bc30f81af00f607040a4810b021a27ea0dec5d1037a31145f38bfb17aa0ddc16182f5103d0cde2af8567146d0bd62d786db1816178c301840e85df17440de8c3117ee2f8c5198c2f17a2302461b855f03f212ac16183770c061d5c40f8c330bc61b6a087c64505b615e43338647021d0b8632282b50c560b943348649049d07de0fb8667184107de322827d14620b6c612856303f20ad42d7867b0cd219f40fb42db8d761d6215ac3510d7a1c1213ec57d06ae1c22127c35504ce3e5c13241f7979e308c6168be117ea28c42ef84a90eae0e94084c2c3067604220dfc757074a176c40f41bd97be0e841ce8bf0836712bc2af85af0c3e0bbc40f41b186ee082c6b741af8b5e157c434884d0f4905c6942816da4da09f208fd141087e450a084c377103d03a607481bd13d103a601d80371529039e62282291ae1037616d82e080af451c1288fe680a3014402b866316e1014602b82f50c5a1a5434e86dd0dbe0e4402840c7a18e432427890c281870f5c124825117b622fc15a405181d219a43338381025a1b3c3a580e70b4a184c2e285cd18221c2c1e98331018e01440d880c313fa29445278a530c2205c2061c1f901ba32bc57a8c77194e32b4640875707420de430885630baa490494983b7118e232446784a913a648f43dc8b9302da219416280c281bb15740848c7915d231ac08f861101b904260848af315ee21dc0b8c4d1218d04262ae83790c22431c0b88c7f021232aa0b8c17109a2320a0b8c55d023a06bc28187b502ce230c1b5811f196a05c464641b197962f745e68bd715aa28a45ea85f50ab2042608f80dd989606ba028c6670cd2039c3a585a50c2617142e680c706620f4c30486cf00a203746018ad717fa2fcc5fd8149145a1d5c1be80830bb6156408e833681bb03745718ae115be27ec268810b218d03761bb808301ba04340d987cb0f9e1f4446187b9109a1e940848a2f147228fc08fc3a1248904262b18151022e047c0f88b21021e309c0d78c0681bb07dc6218c0b1882311451b85d5074204742ae8757020e06fc94940518cce19a4073874b0b4a17142e680c70662087c16580dd0eae04241bb820b00a207dc0418283100249b41cf928503660e840868107150501461058377059601441eb8b1f14120dcc5a440518416184c3048655091e106c1f68b210f0600140038051049e051c04085ab199a26da084c6cf02122c4c5888b0f14022c142ea855909a20e8408e92410eca14b2084c75706620f4c36781f706fa020c1ae81b10366059c1b586ad072e2e4c08488cf1a5e1754920439794ee05c4535435d9b061f4206ec0dd1a7a))) (q (q (ReplayFast.packedGroup 6 0x19a41f88667001206342e680a307ea03e402285bf01620fcc22c805501ce24ec49f893d126a039448c810d0106400a02ac00901460fd41f8895712b625644a2891d12ba157c25783f9010633ac739903b0b060152073c05107e20fd407c818d0b9a16fc1f984590cce19a4087894d128e039c4a7891b021a43442c290d4821f014433483f10cce00240c685cd01460fd407c804502160d6c31782250e6a082c08789751242020c80f87232035043e0c6805107ea002431780450cd2089410583f10e8e0f5a085c66904e504262ca873281f31aec2e28512816319a40228051001a18bc319835505ca3044127870900d60af4058824281d30394073820b12b60fe44ac40e7929a0fe44a440e5927e0fe449e40df801e22ba06ec3f5001a003c1f985510bd6050205ac3f107e610c2058c34b008a014431782e500d619a418f824e81030fc41f9894d010224fa03fc3f507e218cc4b480c312750176006800900d224844b4890d12ea256c49f88f1007a01fa022c051001218bc1c68351025a0eec35e82b507021c2c2b785790cce19a40228221061101162ab860b0c261b3c38683f50c6a0fcc31982e502d212b41ca83af07521e3419083b10d161ccc13387950b360114053816700ba02c44c585dd126502c62f985ef0be2176c497405d801a003c00480b501be03744bf805d130a02c448640df801a003c004896b009a25c4058890681bb16bc1f884af07f203144c589331226046c77887a0818b1d5c94940b592ee2424494897b0163046c1d3831503a90206105817080d71d240b4405180a218ac3188645056a0b6c170810f0212037433d86670cd219f432386490826087c058808103f2159c01e80c500d602d46388c7918ea31cc25785af01f207dc03d87bf10ca361457440b5856a0b6c072803d0ace0cfc0fc80df0eae0e940738c9d194a12bc2ef80b5103e0de41b78af3190e17347018461195102d61d287570b4a16a42db8ca915e6380c1808c8702ce061440a8b7725da02d40d540e78eae159c0fc815125c21efc1e7837906de039c64d8af1190a12ac0fb85cd1c06169c65040e782160fe42d7816b05e242a206fcca319560fe408590b7049242a2035c0c5056a0b6c072803d0ace03a4105811f086a01ac06f82db01ce0d2c382874902d20ea413740df86ee1d5c1d2816d01bd03a601e8567067e07e416d82b504fa03a468f8d331a4e12bc3ab83a50bbe04740fb881f0f7e0df41b88153161e341c08b830102aa060c4498d2c823b16942d485b71a5e2c3c7018d851a0e01ec1b8828081d300f42b3833f03f20ad408e87b70f721efc425812b1a4a1e9404180e8825705241be837101d21e9468e8b0b1a0a12ac0fb85cd1c06169c691411d807a159c19f81f905b60ad44328153022e03a408e8d2b1a3a2c343ab84af060206bc0aa85db1a5104762b38153022e07e416d82b502560e4c180815502fa03e4690811d0b2233e45c3834b03e905f62558d251a6e0fe42ec841f1eee06ba0aac56f0aa6154438185e302062e2a07cc4ab01f104ae2558b0b162e03e63ab85df035d03a603d8d85161a2c5c58583a50eae16bc25785df03ee2074404883b0ac2126415140c5856a0b6c072803d03f203140748cc7198a33046618757095e177c0d7807b0106361457e40e9807a159c19f81f905b6082c1bb843500d6337c6738ce1095e1d5c2ef80e902aa041c58083930b9a070403d8283100249b431092850b520e6c6728e03199d03a63ab837704161edc97087b924da0cd440e8283073616a42db807b199e33940c58b0080d709f403583770416054409587b70d4649b438182830ade01ec07c802100d2001c27483d6818b159c0fc80c481cb00f42b381f905960b14062cc6718c6319462f8c6902a212bc2d787bf03ed020613e808105960b14520408185b60ad413e808114c6295c5338a5f148229842af83390eae12bc1fc85af0bbe06c407481af07420e6c0418a5914b627fc1a58ae481030b6c15a827d018a05c471d80810416292c0728a4e810329cc0408a6e82e307ec2248434810312bc1fc81fb01d203941058a7914e21d5c2ef81af00f6020407e899a81cb16bc257855f1486295452683390eae0e942ef81b305e2207a062c2db056a09f403580c51486292c5278a55149a0ce4257855f07f216bc3ab83a50bbe03a40d7881f00f60de41b780f913fa291c0108186818b0b6c15a827d018a29cc53c8a6f14e20fe43ab84af0bbe03940d780e99e4209247a040e580d601ec04180f902fa2802062c27d06720ddc105811f045203a40628aa701ca2a0a074c22904160ddc19c827d153e29fc072c757074a01140b840c58abe09f425783f90b5e3c848ac8f25018a2a2c552834b083e306455540c5874a19ac0df881f0ba2177c5508a81143615bc4ec40b185c218ac32282b501ba19a410f810f05b6199c20986490c8e19f433d810904fa18c439a86f5016200d4062833901d2039452e8a49152a2a745498a9106ee082c2d785df0952095478a8045046509561d2875704fa052440f87f50aae09549038233845229f2074c2cb058a3182072c1f904fa0ad416d8035018a0ce40728db9191e36ec669815106ee1ee40a440e583f209f415a82db006a031419c80e502a21ee40748cd51b8232441bb814881d305443df85af0ac607e425480e903ee) (ReplayFast.packedGroup 6 0x4082071c0430c5a13bc27887cd206502d631d86390156010c3168e6f1cd640d481790370dee02d4819816d2012038c7d9844904a20b9c38f88ef056a197c44d82f105da13bc27c84f70622221c44484eb09d21e2c41587e7057a147c0208efb1ada40e436c84b3059a1d3440f40e38c7218ec81a902f01c613fc80040e3a06e18e481a80ab0c7602d4819816d0086009c0a7851f0a7224b438186f7205e0824316830520020bcc6458d3111360fec25c88c101c61b646a1870f0e5640e205ad02f206a18ac27888ef1f66009c05a9035205e13c444b83bd1b790b9e43591ff089209443ad8dd0856b1bdc15a865e85c3198417c42db9ea21e443f842cb8a4a1df2055c0ab182906ce0d982a793c236fa055c639206a40c416580ab054e40cc21f862d0c5613c44be8407104a21cc81b9009115a0c8c122865f0dea35ec37742cba06230540558639087e40d415f9032858f010c316883710561c4a09fc251027d02ae60a82a701560b16012804a857b165c2e0900c81570af41fb90311f6610c412881cf106220943c48873008219742fb80ab03110af627782bd0c5a010c274851f20621dc481c42bd8c5a010c274851f1f4e4034818843f0ad10ad6021862d110e221441588a10dc21002153d0210492305481882a7040b209472c87fb04090a9e8eb822b053e21cc8ed862b087e109432e84971a8d0a960b4825f156d0a8e24c80770edd0a0e021862f002a0dea13cc04304f10a061248313175d09fe29084f50ef909f624c885884f72ccc1a1851f0fb109e629e814e84df048495a853111761a440d3425580ee010c31684c51e9232c2129c7e50fe21f02127c3ab0aa9035601480d484871904964423f889e14bc21c423d900a3692021c63b008508de330819c846704cc6aa8dfc8443161c2c591b2843f090c5cf8b5507aa0ca209cc06f05f5044e5978da4808704e4089804320f204b48b980770a81080603b8dae8273044c60d40438226010c09c919c83f704b48b941f98b0e36920fbc62d1b021e9c5b341f58b0a04720eac6ab04e5072e223824b10e60b1a0e3c2750d7e074a0e0c18d0a2a121c3488670831716ec47b818a837f071c6fc41bd80e6120c24941b384a2083a08dc6a3023500e62cb80388363198428e40db8c1a036a0d7c02d112906ae34782008293052462440b189ea02c2025c23d0095062e019837e8127001c04941878a1a195a0c2c63d0a9d008e01380228307191c744417d854e24520bac0150fb50186251806082e316f425d416d820217e20b5c5bf11b1059e3248cfa82ab145c25b41538d2e1d0a0a8cb5d1b7a1bdc7d186af0db2197c25a85b10742157c21483fb0bbe1c3c674405f8996017c3b54149803a190c3e9880d0cf1050637986eb159a15342f5856f031904b6324800b0e2e0acc4a8823f173e072c13a412b8c8e146a08fc2ff0d91047647984d881d3033c25280e88237031c27a84ff233d044627986d0821f46a4129914e821b1d04362410b882e042c8c685232325042e292852b231103f60d38e1681d3127c0c640e79066039c34b86390e821b0c1a880e881f3184c30d849481d30e2c144816906ce1cb2073c7410d2e1cb441986970c721d04361867307060d44349862281cb38045d240c98b260632062c25f04e9030e18f831902d102d6415885b0f5902c64458bee815f01e405740838c7a0f62040c3f521ea020438c90fb010643841f890f1012a401c054c0730819020e04083f5110243d2040c3f521ea0fc487884f3212501ae22383ee80c300b473d405d804203ac5de405580e6120c1e1405195f2304c099404d8e8208da022c3f5015100f631f827e80771f745b8403987ea024c1b486810022066c06483b31b9d00de088826480130144319862f001a0114334810b071200241aa82e5049e05a41d488d080130114028800f001200e42bc857d0aea15bc309810b0cce18bc334822507ea0034034803705ce399c07e80a30602380c0c1832d0076255c4a3893b12d2241c4b5896d009a082c08d84d121d500ee01c8051001215f42bc800d007500de01c857d0af2014400480450aea199c334809f1b0a00dc0068009007701a405a403982160e2402883f10cce002431780450cd208941fa800d07e6116405880f900aa1824030874b0d460204033809f01062f646c2805d006e00e401e9206807300343198241007624dc46f893912062464199803902e900f602a860902160e24030874b0dfa0ea4349806a80770fc41f9817108f600ec01e88d48107003400480670c120e243a583f107ea03e404186fd02ca002404f800d00ce18bc11283f107e6361402e803701ca03a41fc8435007623aa041c009013e003403383f107ea03e4317822507e618cc13e92070482361401b80e501d205c201bc009001a019c317822512ae251c49d88e7037a00dc4834081816201441f983f108b2003400482e7010209f439c8e671aa203f2040c2e700aa1824085838900c21d2c02886350c661bf403583a907561bcc03fc5e90d1501863a0810b0e5201542e8805107e20fd407c80b107e6116433380090c5e01143348225001a1c0c1c0870b0d9e1ce41a5807f12ae256c4ac895f12aa01842af84af0b5e020a03fc00d0c6609041fa83f100fe020406180610abe24f436d8943127212bc041c3a1018901560c6874500a2)) (q (ReplayFast.packedGroup 6 0x426a175c4f107250486179865280ab447c02a83c307be0bac1e18055099e446488e8ccd079d0156090805507db1a6c23c43c382420fc402a86950ab50bae898812105d601521d5d23921490bae34e8478824344b41758121226e161433082df241e27ac84e4393900a32ea1bbc0770f650bae8969131024201541fa869d0c6e010c14b91370cc244bc15483fb23b647b440542978a7a1a747b7829709d217848f7802705d50486090912c84370aa42da83fa82430154090911106ee0e4c124912f087e086c24183ab09e2403c15181630572416a1d5c43f0756118c41843ab940644ba1c9c0e709de0b1a1bbc3f308760ef489942f780ee01cc353818a82430484898421b887e396490b8825092e21cc77492b4824344b402a911105ee1a6c02c8043024214c413783930ef60a7c1bb821a8727198c25f81a70e5509be021869b04dd0dde3f888371056202c89742f780aa0b9e02c869b0a7a010c090417b872601620b6c07720ad015688f913502da015488882e7099e05ec350847882f718fc17b83ab226e198416f920f06ee005c0bd43aba26e19841d2912e85ef18fc14e8fcd048e44dc33083fb05be0eac435920f078600c417b9239087a39420fac66103e90fae039900c86ef0ddc7e742e7a22205b417383df86720f5617c87e722662d1484e42e7a2620b9c02a43cf8cc205cc84c43bb8a4221e2173c3f10c7e4b22119c50d16660d0c0c387c481c3124418f829519da038433c416da26a0154888823319e209240b69132853b005c0138adb08a20a7421b423380aa11e434f913082f70c44897416d8466427202ad12d00aa0eec0b68055099e05ec8958c010cc20b7c90789eb213505ee0b6805502f60b9c2c2866105be483c4f5909f079319841e743778a4248e2173d0a5058713cc163417b879205b402a91370cc2161416f920f13d60fec43591ed23fe05ec7de802705ee10f41ff847f0492083432e82770d1a0b0c31c867482f747fc173817a85ef0f5421c42c3874642820bdc247075605ec6fa8799061a0c3c1bb82f705863c14780925e87ab147c91c43c982da01542678ccd07910f3e29081f48793447433082df241e27ac84c4055a26a447c02a816d22220ce418583b6878f120c806405582da44c4888805506720b3c1544055867201541e183b680ab0f1c02a83b68673198489b405587862fac19c84970bda01548ea816320190f1e5f580cb06710b3e43982cf225d0f0e18990e28783120c3764097890601cc04b43bd89e20b1a0b6c16d22690eee16384f321450b1e23484cd196211cc68c416d82da447c163825b225a44bc29083bb08de44ca1ddc0e709de0faa12dd113222a148412d42c7a25a44441dd913100b244bc124843f058e221c77b913287771dd41fa913082db05b489a911f225a44441f98775226613c439f909c82db05b489a43b9806214fc27181010f090ede124875482db447c1f98775222244cc898805902da438c14082f321390ece14a8df719d90eae1238754874f192467843a5888e08ea188c5210621093600d84911b6d083e17c83fb24de1f9c43584ef175a083a0dfc0170c9611440138439037e150c1264151841e1f843f191ff23b621cc44e887d02a103d6290844701ea36fa119c4f505e604cc1198baf0fc61b5443a41258a4a0c4c09287b11ea104fe290813e874710444768ef687431e7457c439f8bce01f21cecef715fe083a121c3f504850e6e32083d885e31a74178439189de15fc1c8425b887e1b046d8825b0cc213bc88c80e722390e5e2c6850a872b009c0c683e908a639ea1c9c0430c5a053c178816d0a7a3dbc7e4910f21be13a42778393008618b42748395114a47ba1cac645090a15d41bd439396664264593911280cb15dc2b98064872314fc08084e6871b10fc151438b8cc216141e343898bc619420f1c1e3019d0e0624c905c816f02dc0a1437f89de22021bec6491c510a0e141817486f71ba460e86f2811314fc08080310111057e0b2815f06920ce21b9c4a125610dc67f282491fb1065e31f850d0b42065c209436f8036028a1b3c1010a7600a40f3807c85d718341754339820248d20a5c8731f4505261478148811302240a540c982060ce42618405089e0324273435d803a061219fc02916c50ce62de85c309cd0cde286869909c90cd6013801719e50cce6248f330e750cc60218636865b130c22c43238ad6206a0c3c63f0d321ac42e485bf030d0c7e284848e8633001c0219280862b121c22b80170fa90c464c88dcb04750c261478c488603143407342ff8c761a7c24685090b1a38b217ac69f031a069c29d84ec81c7193c27480e309d90bc63268f6f0a7a038c27442ef99723b6a176c5c30a290bae30585e308be10ca166c4f319610af63c983fe818313fc06042ab84a20aaa12bc25704b205a215acad91b96238a13cc521113d08068c385852301073e02985d6831701e403b8ffa829f009c13c40ef82d2074c01080ef1779038e019818a815702ac66840b5862614ac47e8dc8815718e481a80b5015618ec81780e3029e3ecc01382792066009c31d902f0c56080426a851f087210f459081cf1ffd080631d902f10a60ef43f441cf88020804416414f8c7640bc07181cf029e40cc31d902f039e20ac5d28829241e47b41af847309ad030e1b180c2829f20b413c80331aa6) (q (ReplayFast.packedGroup 6 0x18429f803106e6008c0af9157066645320afc307087a09240af8661237246dc1ce82f32199057e183843d07f60df443591a31dee4682030c07700c208dc8ab406184920f7c330910705b646e2011cbeb060e00c4080853f004608fc03080b702be09440b243f7852e432a1c8c5c105c10cce330837c839f085483683330d3e073c1f9837f8c8e48fa1becba510560c1c5f5843d092e10041c883ca85d719041bf41cf86fa073c34f82eb22e5073e836913f06fa1a9403b917906be073c85a43d58cc245f21bfc69901490df6836833382fa45f2198c78f06bd0cbe18586c68577190c199429780e61fba063c3f7018d08e6037829681c318b407041878a1a061a0e7c2f3191500060808000835f132c0e741918c72203a0c5c3f506f90326039818a81170fcc11c408984120aea030c0310a7e008c11f80c9011217b40c8858f0829014e24186b8805b191c1f981af0946018415c802d0d0e034413884c900a6022c72942cb80860cc20dfc32f057606fc1bf86f8837f0f54197804305760ffc001840520c6453403b81bf1bf6455427782ca880b418c1ca914e87ab0cbc15d83ff07aa0dfe001914d16b6010c202914f06fe37ea202cb5b00f2161c021800f077610121eacb9907a90cbe19782bb214d0cbe15d8fd30576101c5ad86f90b0e01e40d08daf0fe220e442e8e4903f20c2c8a9832f229e36fc1dd851f095a4552203c24b0086003c15d83ff024a10165b8915487ff0aec8a8401182060042137c26f00890cbe021832e87df13bc44080f4815f02bc6e9888087db004c0758b2887d70da407a43d58fae03d2063c0c7023613cc8d743cf8fd60f1e2ce85c70fed0f0e238846b10890f066d7884909062c6c7b08cb087730fc455943b389e611521d5c1a104a5071e35f8623038d0e5629184c4872711cc238922885770aec3b380f484b7232c6f9413d87e2096a049c2c3218900e61b489b280230fd42cb8f1301260da401c813d00210e062488163052a0ecc23c867d0ce90ce65b891a28663191c14e432f8c8e385218ac52b0dc5000600b869f0c760c5417f80010a0e0ac203ec07d09d10ca6277857f080210f4219849700d9049e2958313024d08ee1f8823a863b126467f42f784be2c640b441c983922e920ecc1d9013d0bd6143816885e318ec20942eb8c8e11e215dc0790a81097634d864b08f108c6118825d1df50a9e24184f30c490a5e06c844704960a06472835e84b703fc665425187a607ba126c29f01a108ee31d8b70845b18a46e58ee4840b201426b40ef81de074c58c41a7919608b209fc3130d8d0436015817b01ea44dc33082eb083a18cc88b8ccd0576096c13e852120a62e9411d885b087a111c2698fc909de005c18c91e281eb00ac07a82eb021a444414080030c5644b432291350a4209345d183eb034104360bd913081eb05ec01586332222069c15382050c8a1924894852101ea131414b9121072621c207ac5210c6218ac128813f01ea06cc37a912705d20432102c6492249069e015817b22220bc420e82490c6644c43229135040a148489682f51f9a005c8f181a685eb1484318862b036604fc07a82e90dea043489942f180560bae323912e859f10bc07342bb8c8a446a0bdc17b0c8a00aa0bdc02b050244d415d83390576444416782eb04920aa41ea91d702f63d4487142eb840a44b2167c64700550aee015815105010a5e7e58ab320a90a06324911e82a300ac322802b2222191c15d84cf0c623c147809135225a44bc84e829702a20bcc1408c58857700ac8888647040b44d489782cf04090ac608082f4854f1924323912282a30bcc124873f1e9205420eac66f03a90a5e1809132843f22d459641f787e21c6a02ac5850c3900ae0158055226e415c0bec66107bd015628b8054805700ac1f683c3222200ac0be8054839320dc423832e82fb33c40be912f226a44cc89885210dee04fc7e680250a2e1c5c82b830b093225e20d3c4c520ad05f634f847882f70404119416d8dee094432f40e3854e35b2061c69f077100ae896802b00aa038c019807316be062a019cdaf10720d7c8f6843f13da0672015c055005605ec01980e3225e0fcc11c816d226e0bac8994033a25e015401983f302f600ac26788e903ee1c5c0be80c282f70154015817b034e44e429080e3098a41620d3c1a700aa072489e85850cc2145c82e83810c39072629084c50392198428b905e839314845d286d110b613cc1d541a780aa069c89a41a9805e012a0d3c521098a038c21f8871057e13bc073905a82f70f0c897402b805644c2055c07704d900ae896817b00aa02ac88881a90d3a0fd421d86370056069a0d4c69d07ea0cc414b912e82f702ac896805507ea23a402182f1057605ec21d912f034f0bdc21f8dd70ede118c0dc417b82f60fd40d388e8815702ac89840e383521602055d12d00aa02ac07181c90cc244ec5af85171b4e0f0482f41c9974a20dc0e441a9805e0ac418e890b03510726897843f0d721d74241905716764032071c0ab067201545d281c90066415c03b8b5f078e2f1a055c055225a0fd434f863701c644bc15d905709322d7c90b84830155069e15d9115071a414a071c2b30d3e0fd431b804301c614e4019892d077237bc10f888d173e0e540d383290e8a0f3a1efc79117490f3e4b387308787085402a439389e6) (ReplayFast.packedGroup 6 0x18ec0c5804520fe4204154887302d901661d38f130a3e204c0d94055807641f40048e132106198401282070352413a01dc009004a015424c80590242076c116821f088219845968b5f105e00ec81c422d89323fdc33087bc83b710747898fa70a3e13bc2188422824312647f68011234a19840354055804a04840c5849900ee0fc47b9805523621e6c1ce405587e23dcc1d3839503b6126403b822d09320152116c2432371076e330804b005e441a09dc83904590486012813b024106e6348818c827712644a882770ed104867f980771f861f7c090405980b204ec0be91b282770164012849900ee25440258277005e1da47fb8fc70a461aa203fc49903b501667098008807747b4027400986660024012807900763bb483c81b909062d7c7ff403b804a00ec83e807903ee08dc841403b80f2161c2b883bb209e04ec8404009804a00ec12a805900ea10743078839109208541be837f0276002488391b304421992004c2b30c921a5c3bd844d097e129c2f2807f03d60024374437f89322cb48cf827923450df624c860f109201d47f88fed0b0e1dbc23b83f9058d095603a860f1092126410a82c9074e3fda01dc02500760df402cc60f109208541bf8fed1fee016412a848316be3eca1bec03b00ea00941be83b282db111c0b643b38c1e212410a81f71fed00ee012803b0c1e21741bf8ff31fe210847f6439d8352440201dc02507e2183c01d837f80ea0df624c82c88077212441c8ff104f208542b88ff51fee00ec7e342ab88c61dba10ac499096102a62c59214804b08548a7821520f601dc1bf80a906fa00943668fef12a2021e13b813e804b431403b903100962544002802504ee3fbc043812108fe120c8d48e4505550df68d6912f0b160df21bfc2150152469c83d91ad0b0a0df633080770796125c22643738cc2215a19fc1030e350cf62bd845c829b01bc0a6428187d215120afc01b0c760f920a6c0d9050102a60968215029a02a48d3815f0d4634fc02c415f8152469c1fa907b229e467419a815f1fde2fb481891a909ba43120afc15f16be40c2054d19d067a039c5af84ef015240c219ed1a909e2220419e414d842a05348d381f78c7601620a6c21503ee3fbc0a6833d9c2644ba0a6d07b00ee0fc42c3837510f21e2428f864902aa0acc11d91ab108243fc017814307c248240a682450ebe40c219ac01101e90aae861818b0242468202cc64900b108462918ba5132220dc19a420d841a0aac108433589de1adc18c43338c9200aa04ec5bd0139036e2f280da865301e41dd40a58a561e6c6f880a481cb111c072431f81d6004c03141798f8e05e2183c3d70e310bbe2c3845a817701bc04383e701750bae2ba86e8857b01e40cf848305790b9e18f8491052a33b4492836e85b71bdc58a42cd8982175a0edc077098a076c1e542cb850e09c20ecc01b09220cf414a81d902c50a7603780ba84a30fd41e384ea82e3131c0b8833e849b161c1dd40bb81b202ec1ba42438a420a4a07ec50701f908b642e822c842710fc2798212847f21c48584127838a049a06bc49701ae0932118c4470ff9088e03c81a082bf120c118402782be0b2c013415f866a009e030815f004e088c001914d011201b48d24223804645440af80230112073e03691b2804f057c0138073039e088c24181b1090601cc11f8089059a429a11fc48300e60b348664223804e01cc8a68089046e4692013c1cf004e0fcc3cf902f202a022481c86610b0a0ecc80041cf8046467c01383f30f3e008c8a8808923661984819848300e60f120afc15f05960cd40afc1cf02be07ee00181fa82bf00b401383f30f3e057c0e7821522e6408485a84830599057e03b815e839f008c10a917682c3120c0d8414f84064b3a063d035018e02a209fc1a10fca35b2052c72105f5008e01680228123092c3cc406d9aa60b82030c0150309008e3238061039e089c31e80a500b21a6409f802300da01848278091093901b603683f3029d01b60e7802300c20584840806d00f2004482b416180461c740308023033a01cc0418ffe82bf01cc7ff415184460584112402380c2008c32383f30d3e48fa061c79d0801008e03082eb0c8e030c03081cf02a214fc0188beb06e6008c048c63d0121054611391072206054409f90fc82a319841fd91ed030a006484a900909fe381a048c827051e020c04887c881870fcc061814f8d3a0dfc03040c3839e0184061864700ee089c121813f234601b6465806c827f0a3c31e864706120a7417780ac8187018406183f30c8e1a7491f40c380c218f403083d90c8e090c0e780c3206e0fdc8da40c38f221fc4036cdf3053e3aba030c061039e022483181cf00c202240af864701861a7c0a7806d08f243a2036c15f011200440a8813f0c8e016402180890d3e385c274857f00da125c219840b2299057e32382e6829f073c03086470186022487381cf00c202240088151029e04fe28f813f22a9053e307882d0c8e0164021869f1c2e0ca4274406180c20fcc34c856480c3191c0e780612106418c330824905f21f9c441406180c21a7429e804508f2010c0a784e909de057c8ab914d1fa619840b2cd891749057e29e869d008613a4277814f039e0f7c33091a50e6e3fda030c1cf00c24204841906320fe092433082e10ee61de421e8f51060e413a030c1cf00ee))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc06183ff1b5105f6323864502c30bcc27f873f0e22472a0a8c2c3235d04ee32386450276051686b90dd21b242bc67187ae8277431c323864509e204ec11f90aa8277191486582490c8e0e8c21f90c48273430c8d08111233e191409c901722be01cc13f41398c8a0486179808909ea092439f8133022647243f191ff10fa0fec38a86b282370bcc7878ee082231924322864701d203e6322864901b503a65ed9189228645fc8c6918b21720bcc37b8f1f0bfe119c20140dba2e645dc85a821322f5035e1ee82dd159502ae3de84650d71029604a9020812313bc8c580e7231d02361c38b9a81170b041d687a280670c4c0d08033014901f61dc802902fa077406d858f00fa136c299818d01d2127c09c881106824a7c209403ba0fa41ec08890788033020c01d8023003202441ae808d2002431c86181c121990066041801900e602ac0118185003a04ea00cc0ab004e0244113808b01f200641cc83bf053622ac06b40f98156009c0118091051e061400e827103b60a7c10f8fb31fe23fb40b08ff6811702ac048828f011609c414f80ab004e087c7e3825b1fe9035e17e8edb05c62b2a056c69304cd02ae01d839b012100860758021094a078a01dc35d00760244818919d015602348d640ab890601cc0d891a701221a64330848300e61b9c1e08103225d01fe0ee80d4807701fc1ae8091051e2c0c046803b0906485c35c84990e3900ee7ff803b2071023614780e7011a03e203fc35d00fe40bc0398e1d1072467c048828f160641e41bb8279234a468c34b81ea80ff024434c835d051e080c581907900fe0236101828f03220e5c04684fa80ff01fc8d2404186ea1e24223824b05921d4c06b8040812302ac0118091044e432486380ad077a430a056c28f0c7a009c00e830902a202b2055c08300c20244862828f01822c0c04890011f86430c82084830155031e038833123c9024604180c10236024406391a0823703040a2828f0122046c1168719052e04820a2c0c1012204ee81782c3206504868d288810365030600e864302750246041802306ba024481a91a9012e4682048c35d004602440609031052e4672060c2030182048403983f50fde01cc147863d1eae3d6c89683391c3a0dd40e588391fda00540a78f272466089483c824505d20c0c3ae889f034e05140e4836d088a110c293830d061e0a8427e881e82431a7c817900d00f236bc09040c181820dcc03987ef2349030681c8391201902461ae802300220244818919d042a46b2048c28f04e2061400a801106ba08e414f82b9012219848d28ff7210613fc24c8b22812303042418090818303040484239a05e40e47d98661074104ee147830902763ccc6bf8302846f03240d041519db60f8c7838150845b0a5c8cf421f91961d4a10cc0eb00420b0406681e1159507260e482d8842b120c33080c081530d6c05441eb8e8207ac07340f981f213ea0fbc60b0ada167c19b41eb8c8a07ac2dd8b2b05d614520edc6970e82039c07c84fb04324b942ba85150b76162201ec01d007903e607c82ec83931eac90140d581aa0b343d141c189060e2a0d9c763225902460488fec81db122407641a584be1a2a018c0310c8e060c14088f71479067615482df241e476c15a419b80420fb20c5c63b05cd05f607f825082e703fc1e7417180120dc209dc01d057504e630d817081c31a6407040bd80420c7a05dc0210fd901ae8a280098a2e002201fc1a5038100ce3f88e4c8003418c0009151001244fc019914f007e1a940c5403f8066453c01f806b00020f5c03b8daf10ba135c2bf888101ea1a0414f836906ea1e5c8a680030336070c05e846d033901d634d866d16e100fe1ef806b001204e4013825d00ee36bc42e87910fe23f4c8a99015214e02ec8aa80751c9237f4092846d0a3e00fc8734139817201aa05dc48b1fa501d670e885d1b4901ae035807500020c1a03ad171077a4582035c17d00d601d4323917100ee407c85981391b5e483c6d28dfd0a3e2b6c7ee82f908da119c05d406b806645a4330813a806700048a8806b006605cc24c91550a420b3a0d4c57f0b0e1dfc07a417380d600cc24c806f063a1d8424286fd095a439c1908e090549049e1b08db480d700048a8806b0932454c8a684f110bd01be2bf858707d62d9a035c06b00de000400483ff228902e631d838080df01bc8aa852104f220d490791531bfa429a037c23b00d500fe185806f06be1e1c06c829d017208a40e18627007d01d631d801b092233b414a841b06de19e42e383870e9501ae000915100670ddc8ab400180ea00cc004863b008a01ac008830102f60b9c89f915522a64054093823921ce00047e9406b82e618ec0e4801700d63f4a03ac023229d00ce011914f229a062c19a80750065062e0b983de809f013c80f41738cc2455a03fc66100fd04ee85591650b0a05ca050c2070726210423680a080771984012c4990f790026012800920c600ec24c8b5f0a96405201dc0250012418c01d813a80d7455c330849900d500ee24c8077229a0d64421818b22ae0854888803b05923f4a0c5c1f7229904ee012800922a2012c01790e70a4613148314121905a20e440340598cc2433202acdaf027500ee1f8833e80130b1401d8fb9001241e45af89511ffe09dc2418b308013015401d8fb90012009402c90830cc2) (ReplayFast.packedGroup 6 0x5400c81330c760fc431b869f0a12141c34c8b6d02720384129807f002a00d4348818d06ce08da09cc015006a00041b381b88267006403f802b09de04e444081328273006403f802b09de01e409c81111b5104e600c82050222315a090c07f002a00d40ec80c88117022c1b541138c7a021c3d482990e7904461d58014810f00bc156816702d20c5c324816704ae090203fc1390512021c00a807f048e09dc6fa87e123ae08ac14f8295006a044c1298089024101fe088807e810f0444043807f800204e414a8015006a0ae403f413b976a04fa043c111001204e414a9021002a01cc043813982221d8c13882b90002002400a827105720f5412981218f221c7208ec6612349046e330919482272d844338d9e82230a3c3b18dad00320f52083c661231d01863309076802f1104155826c802b19840838061002e00548418077020e044403080170a820002088c015018a0f52083c0150cc23fda074c17b00a600aa062cdad0011005e00480150572058c33091572072185c8be4015818a005c074801504c2023a074c0e9002e00647ef40c5802e041c6bf80c4820f005c1b180b1050a1db2074cdad002d02c61b18622802f005c044800105721a0407a806f81660d6c5818277052a013e80a90a708b6119c0634017820e01bc07a8027001202c400b80b907e218ec5b8913f22ea42d48bd9021033e013c18082ff107e0c148bc81bb05e60b6a027c05322ee1dd4027917881630024083806f01ea009c0749175216a02c421f8b0304ee0a5415e902081d300248b940dba2e602c68ba838d20d901d606d810e80df0da44d9868105720024008876306d2009c03783f1027a01d40859175098a41b2037c009002245dc0048011012a1a0415c8bdb176a08140138009002202c403780da81631a0415c80010ec609dc0088009231603a485c918900de02c2083c0091fbd03f628c80f681f3243c08c892e81ef15445ed810b12fd0126182800d0012004c05e8063000201240448bdb12b6243449081072169030e34f80fd09d102d6044806c815f46dc8668ff705e6044c23982d280db00b40004053807e00640578631000201b40298645016645541e4915706d206a4194810c815f00fc029806d0c8a022410d80af0cc246e2057c3930a8101b601f80af0c8e022403691ac815f191c01f8019229d00fe32480b5007e44fa027c4f5023500fe3248645009e02bc02980b5018602e4318803f204201cc07b84c51b5e148442e91970352369485f40f7809e192405780b90c8a00fc81080f7232e41d485f80730e5e2c1a01fc04f015e014c05a80e7007e0fba07bc053018602d405780f701f100fe07385110e82143c01f85950b1103e629086310352047207bc0530186148405a80af0c620e4c0d48878815f1924323917500a6013c3228649015e006c00b80f723360dcc81540f78a4203dc0fa8fea81ef148408840af80a6013c32286490c6618ac05780f90a4203dc7f58111874a0e4c11840f99fd2466c22385850cc20ddc5bc811520ea37b48f490f8815f014c02786450c9218ac07c919b0cc20ddc057819d20ea37b41dc40f980a6013c324862b22fa03de3308310816b0d7402740538c9245dc00c915107fe073a027c04f01ee014c07c80892349014e02780f700320b846a9914c809f014c07b8647009e02d4044811100da4732088c2490c6218ac21f820f087e354c4f14053809e03dc00c86470c8a18cc8b18001087e04840998053203604444ed413380320ffa029c0f70032013c32391631b52014a090c645009e03dc00c916d0c8e458c7ec81cb07fe36a41544111803245b4000916302420914125811102e1048600c84190df104460058007173a1b942bd832d08b2315430a88110302313a027c111009e03dc00c86450242000415c809702c64072090c0f7022210fc6a98ba3107220b42128e5908ca0682088c04f01ee191c322801922ce022403691ce812702248a7404f8c8e024c07b80b50a4210fc3d78db1105e13bc8ff886b009e2e9c12482e90cbe1bd440b404f8f5e20d4907882f23da10fc29080f70032000458182b902220a541e4804e8223006434088a901e903e600c914c81ef191c32480f922e9030e323864922e902d632386450c92030c0888121016a03dc86390c5087e0afc86540f78032051205ac019016a0b0c8b5808900da474205ac4ff0032191c3228633026600040be916d22c603dc05a8fd90df2276a099c4ff0112058417982490e7e1c440898585239d048632486450c8e030c08880190c6604848dd915b238643448e0831504921cfc59281330e0e1f840e588191ff1048632486450c8e030c0888019024204ec8ac41218c8a192432380c30222048409c90c309ea4682090c01921a6457c09091c68273430c00c862910aa214c8eb91ff02722e848ae4139803204848a6411197b604e48c19185216e45fc8c081111dc2450442982f30ced04e61639189232642ec8c8843f109e2094414887310fa3bdc6de824505e60efc03540c38c92191432380c3022200645ed8139232e4644438918a82731924061801922ee192432380c3022200645ed917500321914324897d1052483c314917a822300648b940c38c8e191408880c3027245648dd813ba19e04848de40c3822204ec0a880c302fb13fc16340c382a213fc323817d22c6)) (q (ReplayFast.packedGroup 6 0xfcc31980130282021c04682cb02d1022e04581b70139022e1fa86350c66022a046c3f5001e18d431981b5032606541c280a30b7a022e2cc85e30de5021e1fa863507e618cc0a0803701060d941da40378106021c00a8036810f0fd4006863507e618cc075805d019a01440a0403781060fd40bb8633005608844a9807104e2258c1438229006e2502041c0850106049c12f40858026074c148808d04e5020e319802b00f20184000407f836a03ec5cd407184ea242c13883a905e901be4ae89410416253a035c005045d01860028dd680b30d241a380bc80af0d3c1a680bc80a300341d783b10199013e00283de808318bc3198175001100fe1bc896e806347fc017c00507f5007e0028ba4803b001427f8a02802f001408a4015803202240004005818a005400e800521dd005600b801d22ee00c400e9173002a00b401f802f003a02e412e8bb51b5e21747bc801e807f005401786a5003a085c8bc4015802a00748ba4031802e0054330801d006246241de8091058d00c601786a5002e00748bb83bd22f100be330801d018a45f200bc023002a00740629174802b005c0628661003a45f400a801d000a00bc04a808301ea15c405c90f0805f005400e8005005e43c4811852300e60a4c2368878805f18ec1f8801d000a2dc4877801d014245ea00ac0150cc200748be4015802a0074002802f21ea43c40408011060202e431d90e121ee401c5b8817f21f2221c0b680c121c900be00a801d005e4604008912100f2170422382c91072125c0b7826f230900be00e91770c760fc400a80110602030407a807916e2007c2958230803f45ec00ec01d003e022402c401f803a018400c8661216600760178019003a0004059835b16060a5413b82b90cc2007c027817a805f006400e91510032007400080b306b62c0c14a82b9005a0014330801f021a01e42c382ef20321994802401f8d02455a00ec01d002a091c04480350cc2007c8d980af0586049408e86d32371007e3308089000a441a00ec023003e007431d8015011200140228661220e357c8dc401f811219848d6401d802a091c044801d0cc2469402891b6803b0fd47b98661002a091c0448005234a441c6a291b8800b01fc002801d003203a40708000803b00bc002c01d02020fd40028015006a2c0c8f4828f052a007a017c01d018a001401180da803b0314002807f002a007401f802f006244948c080790bed00fe03f8019011203a40378000806300740628005005e0314002807f11020b1c890402f89de039c5ed401d818a001400e8661005e43041619186805f0014330807f003203a44408079022242cc2799160803b19848d94017802e0f0c00a4017802e0052002c005091a121c02b806b006211fc31d83f100fe0104038803f005e021400e90ba805f42e4324812d02aa0acc017800911a63e2415680b0807f426c07a808706c600fa042c0790b0e0d64126884308ee12640428b71217d02164748517209101c61ae8041000a1234243805700d6124423f83f100fe03d402987750012005403c82fb241e01c481381f9205101c603c82fb241e0d7c3c7819f018e021413b80d9160641c40fc907280d7040415885330185010602b8031008101860448019214d015e00a8035000a1244243807f0bae022c02b8019000a124403f80010192044202bc01d000a124423f80571b26018403f8661225501860388015018e067c1af82770f1e2c0c04280d900c1015e330902c803b002431d801d010e0a641128383007f0acc7c44031800a121c246863b00620a0420485350255001631d83f1002a00d40478cd905e2106c002800900ae039c5b8803f0306113c14080ad0e8a09dc338868d016a01b410687e1091645ec0a59178807f01fc0478cd901d201e402b863b0836002403580890036005401f8273016609dc09d403f80ae01ac044808f01ce0bc431d81070c6200fc71682ff1c3e05ac5588388820f0d6c0478cd90012015c073863b07e201ac044841b00364084003807f01d200141788015006a18dc08987270caa0cf433c856d028609dc0e1813280d7015c31d808f0836001c00d82f1035e0fc45b88cd90012001421e8015006a000415c80d1092e12f421580c3008245248a1806b07261dba02bc08f19b2002403f863b0836006c00282f1087a005401a81af178a022c00081210272364c03082fb241e04f408380230306113c0bb811b18020a042e78da50e8e40a402b814c827b01fc0478cd90c76106c00d82f1035e022c00480010272018421e82a2811702cc5818385011504e6047807f19b203a4070c0790221023e070808f02910386330808f01c213bc03f80e90012452c09c8881023504e604780e109de01fc286818b1b2646645c7902c8267005401a820d216a1f940cf8178811f13bc0708133011e002403f80f5110245da089c4c9097a1a0a056c63b002a00d433a86790d221d14140845c811f0fc431d8015006a0074089828f0f92023c79980ac8267141c17f82b10c761a4433a8277026601fc10480f5002a0c0401a80790e5e0832099c691051e000424f82b90d110386070813300a6008c020c01901120004014807f01ea01e400a81a10fe2006404480010082453a099c0e100a618ec2868b6d0a0e1424080802301c218c400a80350d2211740c687d50a7600141cf84ec81c3) (ReplayFast.packedGroup 6 0x860028474803b001423e4013800a0be2006c9db0c5e0f64015802107ea18d41f9863300263544012800d02ae0d241ab815b007e3ae4377400d808200846a8906d005600341f98013006e10f40348347003a01fc01f4037854645d2012c02107ea01046a8906d005600dc00683f107e6004c01d804902ae080400e8069087a009402b84011052483c0288cbb11ea463c290919a804b0014012918880af134427990b904d2430200ec02b1aa200041e9802106aa0194046801c80a3004c01580830c6618d4024831b0dde055c0108d5100020f4c00e808d011500761fa804107e20fcc5ed83050a32256c087917322f2007485a40499aa200ac01086350c66004c01f808300921bac1fa83f30a9a004c015800d068e04d4034856d010d0126009802b0042354401f80830c6a18cc374403f87ea01041f9832b0aa2042c4b083f307ea0104085855101020f4c006804900a200fc1a6834f121e01a408c892f129607c2028c00d07e20fcc1aa835700a101261fa83f107e603f201fc3f307ea042c2a8808107e218d4317803f0a321b142e285150c1615dc0f880f8807f0fd41f8863507e618bc36480f6807700ac01b802107ea01041f9803f013a01842a8803a807f00840158001009233b41f183f500820034007863507e618cc009803f052a0164037823506a2022c02b405987a60fd4006800f0c6a0fcc3198355068e023402bc1470dde00ea01fc3f507e200fa028c7010e7101261a78353052a01ba01fcbdb0a32260201dc10b130d00ae34783f50082008401d8037180205dc319802b002601ec01a80490522242c0488273049e00041c38383131a026c491895d00de16e402f805b12da24442b3833b007d0126006863304be01c40338931034a1a1425f88c50082003c1f9906d094e07142f488f9010100ee093868f04be272c0b44037806e1afc34782f6806f00ec00980510076055c01b800100ae0d1c1a58345001a004c03483f507e218bc02485190ae6054a024c00d0026018c079802107ea01041f886350c5e1b245ed804912b624fc105894c80af055c1f183d300420fd4020800d001e0fc41f98013028e026421680dd0c2615bc2b581d703fa0d345ed807512b5014631a863300d500ee35f80210c6a18cc01d868f05ee0d241ab834f0dd6014201dc6bf00760bdc006801301e20734031403b80420fd40208081006e41b431a83f30c66004c1e9803b012a00ac0e280570a3e1544041832f0dd5015e1fa83f30356042c497403b8c6a07a40f88369021100de01083f500820fcc01b83d300ae017402c803b010201842a8810b12c201442d1890f0232252c49787d703d901461fa804107e20fcc317815b02a603f201bc0850596071a010c021006e027401dc0b30d1e02c40ab805d00762df4028409d857203ac8fd80cb0f4502461ed80851215023e00286ca80a3168c1f883f304c6116201dc0eb0082003400780bd0b4600ec4b9814700ca0144193403b801a079c1e680ce806f00dc0028ba50f22420400283f507e20fcc01d9040811700341f883f3182e1ce2033c90b04ea0eb40b44065801a003c0ab8347028d00de01b829516ad00de01b827100ca008400980670116023c2a3853703de02440ab829102d10246020800d001e0fc41f9873901320c6c132408f801a003c31a8633011e02dc305837a811f18cc31a815906f5022e033827700ca005401083f50082003400783f10c6a0fcc3198013011605a4132838f070a064c06f81990b32184c3858739025e04c4377408b87e20084006863507e618cc009831b02ae020c37785370e72091400282d10001019e0328021001a0fc431a83f30c66004c14881690636055c04186ef0a6e023439c406587c607fc04580f107c60f74033800d0c6a18bc00980650df6047a033c01301e2027c010800d001e0fc41f9832d00ce091406b821d03be151c47c830b000a1d52045c0f107ba0054317801301160b74172809f196e19ca045c01301e20034033802100c6056414383f107e60cb404f4037804200341f883f3002600dc07882d505ae018c033809f02b20cb201bc08b053e005400083f50c6605a409382911b6a00ac0bb8383011e00dc037408f802a0fd4110408d87c60fd41f886350c5e0d340fe86c50b8a2b42045c0210c6618d4009806b81060c6c3754037848a00143cc40218026008401b807f0616058c14f806a810f0fc41f9845880ff01fc041c00d07e20fcc1aa83570dfe1ce203fc6350c661baa030c6350c66017402c86ea80bb0d541ab80bc806f0fd402083f30aa20cac030803700c20fd488083f321fe017404490e680c301fc876808900c101fe1f9807f23560014103407f87ea46c2010c021010a058a030c3f507e24434884910b0fe6425a02ec3c9220d00de1fa83f3062625842958525234d00860028037004200041db83f507e601741898e31220243fc13e910680bb0fd41f991b1235646e41bb9080809b01e40304021802a0084026808500b90136010801507a203ba010c01501d6003401081e105820332010c015011207fc07580a707ea0fc4009807b09c22e6c2e581b5033608640b48cdb05ca008424f818d017601341eb88f10312260a01bc00d010600dc043800101d603340f0868100820c94075800f0026022c03f868f02d1021e0418071011200dc04183f50c6a))) (q (q (ReplayFast.packedGroup 5 0x36001800c806f000c27440338006139a00dc00309d5002e00184ec80130fc40b94007803603b2001c00b0096002401c80030066001c01b91748013000c004802d805a00f2004c0390066133c0044039800607ec0194003800e00cc01c8523099e00640df8003007607d48d2403b800e00cc01b8039803200ec024914e8067010400c80390206008c0038043001605ec0238001229e01e4022803322a9011e02080190072040c026817a808304b401c801f0206088c88f4039807201048a84039825a00648bb40098012001c08b8105008e096401c4017802e447a020c209001201248bb403b803201240364007802e01040038019007501060968122807703fc074400f803e01040d04007800e43f40018c5900f2003c004808f21dd009e00c8bbe801f006409690ee800f001c027904e800f001c0c2800f005a43fa007c00f017e009a007c009001e40140249006801f00248778043001e00ec0228f7316e242548809103220e01cc2c2823c8077010c003910521ce4254039808900aa0d6488380b318b21f0c0544039835a0a2c0f9402f80124392013c15f092233b414a813706dd005600a80390112009c45c802f229a3f4c04a81bd202900e600a80270046384c017917722e63f7c01d84ef09e2039c8bc40159c26005401c80190125005600a8e13005e45cc04b80a4807300e40089188807300bc8bf8095204a0a9c85c402f80a2005401c835d001245d40138fdf005e47fc2a48d6c80a300540284039807200563eb801480730d740048057007245e202bc35d001200448bb835d001208ec8bd801f10b63b8485a405186ba002489f403d809e41b2015c0590da61a6431f850d03ca008c025815f007a1ac402b81030686178c02882f10ada154c03e802a80a300f436986990c7e143435880570206079402c804b004619bc581802ba0da00ac8ba403d807a1c3434c86d30c7e143402840598da600f438686990c7e143402c805183462ccc70f8b810206014202cc6990da618fc28686b1030e016458182b90cde19a40cb868880b31b4c34c863f0a1a1ac402b81030686178c00c81870002092402c818d090e1a440cb867504ee0ff434440598c7e15b42b784130d9219bc1748271053e0ada02bc03d0e1a1b4c1198051000e3912028c74903a900f6028803d00a21a642868023000e0c6472280570012130c31f8d8b08ba0a0c094864d0cde057436140578a1a0c6408183010c2607da01ec03d00110146028830122f9014618080130fce1de400c8ba122ad001600288568093001410d4041800a02aa01fc00501c900ee0028164806f0014108402b800a09ea012c005055d) (ReplayFast.packedGroup 3 0x1e40098497000d004e21491f10039001e15c8b0301660a5401040038d3e00dc0018137000e127c010400980261f9c00f8837004a210c002803d160602cc15c80350012111c01f851f00160a5443d80218d120d0406880d30052063a004d17d057218c46f5862d106e12c42128429087a00242bf84df1b1e0082004c51f0d3a18b45818277005645e401984810012009c295917a804f009c8498bef005d002601c80092015001601e83f5160600c4146814f000a3ec2018c0411f82003c0208fe1005645e47e88b0304ee00c45f74041801e00ec00680052045008e01191748007000c061403b80060ee201cc0030fd5)) (q (ReplayFast.packedGroup 2 0x1e01e8007227e0024002800b160609dc7ef90ef0a46038a005c01703ba0ae40b180d48013000c8bb4007851e2c0c01e4005805a45d2001c0230006003c8b94003800a00d401e80090d3e000c00d800b000e127c2528322800f1a7c15c8b030e5619a4344400380220ae4059857f0006147c26d81d1066a) (q (ReplayFast.packedGroup 1 0xae424081632029000e0628005000e000c039807720da003401d800f2045000e00280030012125c24c906d0572014c3454009802e0024135801522f9) (ReplayFast.packedGroup 0 0x30092007c00180190002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31504 : (runProg 6 (evenMask 217) (s31504,get4 s31504 0) p31504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h52 h57 h69 h74 h85 h89 h101 h117 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s31504 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3533,(R (R (R Z6906 u25 25) u74 74) u89 89),(R u1 Z13 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4908,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5350,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z5859 u127 127),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z263,Z3793,(R (R Z7126 u25 25) u89 89),Z263⟩,⟨(R (R Z1120 u21 21) u54 54),Z4994,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u37 Z1928 37),Z5448,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u119 Z2832 119),Z6094,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4056,(R (R Z7346 u25 25) u89 89),(R u65 Z447 65)⟩,⟨(R Z1355 u89 89),Z5108,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2158,(R Z5597 u127 127),Z2158,Z2158⟩,⟨Z3094,(R (R Z6305 u25 25) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z645,Z4656,Z7590,Z645⟩,⟨(R u32 Z1535 32),Z5235,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R Z5704 u127 127),Z2305,Z2305⟩,⟨Z3337,Z6558,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z6960 u25 25) u89 89),(R u65 Z115 65)⟩,⟨(R Z932 u81 81),Z4933,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5373,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z5951,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3855,(R Z7199 u74 74),(R Z297 u69 69)⟩,⟨Z1154,Z5030,Z1154,Z1154⟩,⟨(R u119 Z2020 119),Z5476,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2942 u89 89),Z6134,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4164,Z7413,(R (R Z533 u3 3) u9 9)⟩,⟨Z1405,Z5132,Z1405,Z1405⟩,⟨Z2203,Z5619,Z2203,Z2203⟩,⟨Z3125,Z6361,Z3125,Z3125⟩⟩,⟨⟨Z677,Z4743,(R (R Z7694 u25 25) u89 89),Z677⟩,⟨(R u32 Z1579 32),Z5262,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2346 u101 101),Z5741,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3395,Z6646,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3663,(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z986 u81 81),Z4952,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1822,Z5397,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R (R Z5988 u25 25) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z333,Z3879,(R Z7226 u74 74),Z333⟩,⟨(R u119 Z1194 119),Z5062,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2065 112),Z5512,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R Z6194 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z559,Z4296,Z7491,Z559⟩,⟨(R u32 Z1431 32),Z5160,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,(R Z5649 u127 127),Z2231,Z2231⟩,⟨(R u118 Z3189 118),Z6409,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z723 u74 74),Z4774,Z7751,(R Z723 u74 74)⟩,⟨(R u32 Z1633 32),(R Z5306 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),(R Z5767 u127 127),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3443,(R Z6751 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3710,Z7082,Z187⟩,⟨Z1029,Z4971,Z1029,Z1029⟩,⟨(R u37 Z1873 37),Z5421,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6040,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z366,Z3997,Z7294,Z366⟩,⟨(R u96 Z1242 96),Z5082,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2116,Z5559,Z2116,Z2116⟩,⟨Z3034,Z6234,Z3034,Z3034⟩⟩,⟨⟨(R Z614 u74 74),Z4492,Z7530,(R Z614 u74 74)⟩,⟨(R u85 Z1500 85),(R Z5192 u127 127),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2254 48),(R Z5671 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6500 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z764,Z4853,Z764,Z764⟩,⟨(R u96 Z1651 96),Z5330,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z5802,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,Z6808,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z6921 u25 25) u89 89),(R u65 Z23 65)⟩,⟨Z883,Z4914,Z883,Z883⟩,⟨Z1751,Z5354,Z1751,Z1751⟩,⟨(R u112 Z2472 112),Z5864,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3800,Z7142,(R Z272 u2 2)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4999,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1963,Z5458,Z1963,Z1963⟩,⟨(R (R u119 (R Z2837 u117 117) 119) u127 127),(R Z6104 u74 74),(R (R u119 (R Z2837 u117 117) 119) u127 127),(R (R u119 (R Z2837 u117 117) 119) u127 127)⟩⟩,⟨⟨Z472,Z4088,Z7360,Z472⟩,⟨(R Z1359 u74 74),Z5117,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2167,Z5602,Z2167,Z2167⟩,⟨(R Z3103 u116 116),Z6310,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z651,Z4677,Z7598,Z651⟩,⟨(R u96 Z1549 96),Z5240,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z5712,Z2314,Z2314⟩,⟨Z3352,Z6564,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z6968,(R u65 Z125 65)⟩,⟨Z941,Z4937,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5377,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z5960,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z302,Z3860,(R Z7205 u74 74),Z302⟩,⟨(R u85 Z1177 85),Z5042,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2032 48),Z5489,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,Z6162,Z2962,Z2962⟩⟩,⟨⟨Z539,Z4220,Z7421,Z539⟩,⟨(R Z1409 u89 89),Z5138,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2208,Z5626,Z2208,Z2208⟩,⟨Z3141,Z6365,Z3141,Z3141⟩⟩,⟨⟨Z690,Z4747,(R (R Z7702 u25 25) u89 89),Z690⟩,⟨(R u96 Z1599 96),Z5266,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),Z5745,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3413,Z6705,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z174,Z3670,(R Z7051 u74 74),Z174⟩,⟨(R u52 Z993 52),Z4956,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 Z1834 52),Z5404,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z5996,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z343,Z3883,(R (R (R Z7245 u25 25) u74 74) u89 89),Z343⟩,⟨(R u32 Z1210 32),Z5067,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z5524,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2996,(R Z6200 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z563,Z4336,Z7499,Z563⟩,⟨(R u96 Z1445 96),Z5172,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,Z5653,Z2235,Z2235⟩,⟨(R u118 Z3202 118),Z6424,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z737,Z4779,Z7768,Z737⟩,⟨(R u32 Z1638 32),(R Z5312 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),Z5775,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3449,Z6779,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z191,Z3759,Z7092,Z191⟩,⟨(R Z1041 u116 116),Z4979,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1880 37),(R Z5430 u127 127),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u118 Z2775 118),Z6050,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z379,Z4013,Z7310,Z379⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2133,Z5573,Z2133,Z2133⟩,⟨(R Z3046 u127 127),Z6244,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z620,Z4564,Z7538,Z620⟩,⟨(R u85 Z1512 85),Z5199,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2261 48),(R Z5679 u127 127),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,(R (R Z6524 u25 25) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z771,Z4861,Z771,Z771⟩,⟨(R u96 Z1655 96),Z5334,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z5815 u127 127),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3498,Z6816,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3591,Z6945,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R Z908 u2 2) u50 50),Z4921,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1756,Z5360,Z1756,Z1756⟩,⟨(R u112 Z2476 112),(R Z5868 u127 127),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z289,Z3831,Z7172,Z289⟩,⟨(R u85 Z1129 85),Z5012,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u118 Z1969 118),Z5465,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6113,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4104,(R (R Z7400 u25 25) u89 89),(R (R Z481 u2 2) u9 9)⟩,⟨Z1379,Z5121,Z1379,Z1379⟩,⟨Z2179,Z5609,Z2179,Z2179⟩,⟨Z3108,Z6342,Z3108,Z3108⟩⟩,⟨⟨Z663,(R Z4732 u127 127),Z7615,Z663⟩,⟨(R u96 Z1560 96),Z5250,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,(R Z5716 u127 127),Z2333,Z2333⟩,⟨Z3375,Z6576,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R (R Z6983 u25 25) u89 89),(R u65 Z129 65)⟩,⟨Z967,Z4942,Z967,Z967⟩,⟨Z1800,Z5383,Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z5968,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z3868,(R Z7213 u74 74),Z310⟩,⟨(R u85 Z1186 85),Z5052,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2044 48),Z5499,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6174 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4236,(R (R Z7437 u25 25) u89 89),Z545⟩,⟨Z1413,Z5144,Z1413,Z1413⟩,⟨Z2218,Z5635,Z2218,Z2218⟩,⟨(R Z3156 u117 117),Z6390,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z695,Z4757,(R (R Z7716 u25 25) u89 89),Z695⟩,⟨(R u96 Z1604 96),Z5286,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R Z5749 u127 127),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,Z6718,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z178,Z3684,Z7059,Z178⟩,⟨(R u52 Z1005 52),Z4960,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1848,Z5410,Z1848,Z1848⟩,⟨(R u52 Z2645 52),Z6020,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3894,(R Z7250 u74 74),(R Z349 u69 69)⟩,⟨(R u32 Z1219 32),Z5071,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z5537,Z2084,Z2084⟩,⟨Z3005,(R Z6208 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z588,Z4397,(R (R Z7515 u25 25) u89 89),Z588⟩,⟨(R u96 Z1452 96),(R Z5182 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,Z5661,Z2239,Z2239⟩,⟨(R Z3235 u55 55),Z6444,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z741,Z4803,Z7831,Z741⟩,⟨(R u96 Z1643 96),Z5318,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z5784,Z2401,Z2401⟩,⟨Z3455,Z6793,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,Z7100,(R u1 Z199 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4983,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1887 37),Z5434,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6062,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z391,Z4024,Z7322,Z391⟩,⟨Z1325,Z5093,Z1325,Z1325⟩,⟨Z2144,(R Z5583 u127 127),Z2144,Z2144⟩,⟨(R Z3050 u127 127),Z6255,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z628,(R Z4588 u127 127),Z7565,Z628⟩,⟨(R u32 Z1521 32),Z5211,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z5692 u127 127),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R (R Z6530 u25 25) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z775,Z4878,Z775,Z775⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5339 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2457 48),(R Z5836 u127 127),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R (R Z6832 u25 25) u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3616,Z6950,(R u65 Z67 65)⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨Z1762,Z5369,Z1762,Z1762⟩,⟨(R u112 Z2480 112),(R Z5872 u127 127),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z293,Z3849,(R Z7188 u74 74),Z293⟩,⟨(R u118 Z1139 118),Z5016,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1990 37),(R Z5472 u127 127),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u113 Z2927 113),(R (R Z6126 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,Z4128,Z7408,Z518⟩,⟨Z1395,Z5127,Z1395,Z1395⟩,⟨(R Z2186 u74 74),Z5614,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3115,(R (R Z6357 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z669 u69 69),Z4736,Z7631,(R Z669 u69 69)⟩,⟨(R u32 Z1575 32),Z5258,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2342 u101 101),Z5727,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3385,Z6598,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3651,(R (R Z6991 u25 25) u89 89),Z159⟩,⟨Z982,Z4946,Z982,Z982⟩,⟨Z1815,Z5391,Z1815,Z1815⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5976,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3875,(R Z7218 u74 74),(R Z322 u3 3)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5057,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2050 48),(R Z5505 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2982,(R Z6184 u74 74),Z2982,Z2982⟩⟩,⟨⟨Z551,Z4268,Z7451,Z551⟩,⟨(R u32 Z1424 32),Z5150,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,Z5643,Z2226,Z2226⟩,⟨(R Z3180 u54 54),Z6397,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z718 u74 74),Z4768,(R (R Z7732 u25 25) u89 89),(R Z718 u74 74)⟩,⟨(R u32 Z1628 32),Z5300,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z5754,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R (R Z6737 u25 25) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z183,Z3703,Z7072,Z183⟩,⟨Z1017,Z4967,Z1017,Z1017⟩,⟨(R Z1865 u116 116),Z5415,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6032,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z354,Z3981,(R Z7275 u74 74),Z354⟩,⟨(R u96 Z1235 96),Z5077,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5547,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6226 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z600,Z4436,Z7522,Z600⟩,⟨Z1463,(R Z5186 u127 127),Z1463,Z1463⟩,⟨(R u48 Z2243 48),Z5666,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6494 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z748,Z4821,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5322,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),(R Z5788 u127 127),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3463,Z6799,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3769,(R (R Z7118 u25 25) u89 89),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1107,(R Z4990 u127 127),Z1107,Z1107⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z5442 u127 127),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6074,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z403,(R Z4045 u127 127),Z7330,Z403⟩,⟨Z1333,Z5100,Z1333,Z1333⟩,⟨Z2153,Z5589,Z2153,Z2153⟩,⟨Z3075,Z6284,Z3075,Z3075⟩⟩,⟨⟨(R Z639 u9 9),(R Z4617 u127 127),(R (R Z7585 u25 25) u89 89),(R Z639 u9 9)⟩,⟨(R u32 Z1531 32),Z5217,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R Z5697 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,Z6536,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4904,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z5344,Z1723,Z1723⟩,⟨(R u48 Z2462 48),(R Z5852 u127 127),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3527,Z6841,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3536,(R Z6907 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4910,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5351 u127 127),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R Z5861 u127 127),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z267,Z3794,(R (R Z7127 u25 25) u89 89),Z267⟩,⟨(R Z1121 u54 54),Z4995,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u37 Z1931 37),Z5449,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R u119 (R Z2834 u117 117) 119) u127 127),Z6096,(R (R u119 (R Z2834 u117 117) 119) u127 127),(R (R u119 (R Z2834 u117 117) 119) u127 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4060,(R (R Z7350 u25 25) u89 89),(R u65 Z450 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5110,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2159,Z5598,Z2159,Z2159⟩,⟨(R Z3099 u116 116),(R (R Z6306 u25 25) u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z647,Z4660,Z7594,Z647⟩,⟨(R u96 Z1546 96),Z5236,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2306 37),(R Z5706 u127 127),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3339,Z6560,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z6961,(R u65 Z116 65)⟩,⟨(R Z933 u81 81),Z4934,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5374,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2485 112),Z5954,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3857,(R Z7200 u74 74),(R Z298 u69 69)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5031,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2022 119),(R Z5480 u127 127),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2946,Z6142,Z2946,Z2946⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4172,Z7414,(R (R Z534 u3 3) u9 9)⟩,⟨Z1406,Z5133,Z1406,Z1406⟩,⟨Z2204,Z5620,Z2204,Z2204⟩,⟨(R Z3130 u57 57),Z6362,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z678,Z4744,(R (R Z7695 u25 25) u89 89),Z678⟩,⟨(R u32 Z1580 32),Z5263,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2347 u101 101),(R Z5742 u127 127),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3397,Z6648,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3665,(R Z7044 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z988 u81 81),Z4953,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u52 Z1824 52),Z5398,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2558 113),Z5990,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z3880,(R (R (R Z7238 u25 25) u74 74) u89 89),Z334⟩,⟨(R u32 Z1203 32),Z5063,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z5513,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2993,(R Z6196 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z560,(R Z4312 u127 127),Z7492,Z560⟩,⟨(R u32 Z1432 32),(R Z5164 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z5650,Z2232,Z2232⟩,⟨Z3190,Z6410,Z3190,Z3190⟩⟩,⟨⟨Z724,Z4775,Z7752,Z724⟩,⟨(R u32 Z1634 32),(R Z5309 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2385 112),Z5768,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3445,(R (R (R Z6753 u25 25) u74 74) u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z188,Z3719,(R (R Z7084 u25 25) u89 89),Z188⟩,⟨Z1036,Z4972,Z1036,Z1036⟩,⟨(R u37 Z1874 37),Z5422,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u118 Z2771 118),Z6042,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z374,Z4001,(R (R Z7296 u25 25) u89 89),Z374⟩,⟨(R u96 Z1244 96),Z5083,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2121,Z5561,Z2121,Z2121⟩,⟨Z3035,Z6238,Z3035,Z3035⟩⟩,⟨⟨Z616,Z4496,Z7532,Z616⟩,⟨(R u85 Z1501 85),Z5194,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2255 48),Z5673,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6506 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z765,Z4854,Z765,Z765⟩,⟨(R u96 Z1652 96),Z5331,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z5806 u127 127),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3493,Z6809,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z6933,(R u65 Z25 65)⟩,⟨Z894,Z4916,Z894,Z894⟩,⟨Z1752,Z5356,Z1752,Z1752⟩,⟨(R u112 Z2473 112),(R Z5865 u127 127),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z285,Z3823,Z7143,Z285⟩,⟨(R u85 Z1126 85),(R Z5001 u127 127),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u118 Z1966 118),Z5459,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R u119 (R Z2839 u117 117) 119) u127 127),Z6106,(R (R u119 (R Z2839 u117 117) 119) u127 127),(R (R u119 (R Z2839 u117 117) 119) u127 127)⟩⟩,⟨⟨Z475,Z4089,Z7381,Z475⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨Z2168,Z5603,Z2168,Z2168⟩,⟨(R Z3104 u116 116),Z6314,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z654,(R Z4692 u127 127),Z7602,Z654⟩,⟨(R u96 Z1556 96),Z5241,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2315 37),Z5713,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3357,Z6566,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z6969,(R u65 Z126 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4938,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1796,Z5379,Z1796,Z1796⟩,⟨(R u113 Z2506 113),(R Z5962 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z304,Z3861,(R Z7206 u74 74),Z304⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z5046 u127 127),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2035 48),(R Z5493 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,Z6164,Z2965,Z2965⟩⟩,⟨⟨Z541,Z4228,Z7422,Z541⟩,⟨(R Z1410 u89 89),Z5139,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2209,(R Z5631 u127 127),Z2209,Z2209⟩,⟨(R (R Z3152 u117 117) u127 127),Z6373,(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩⟩,⟨⟨Z692,Z4748,(R (R Z7703 u25 25) u89 89),Z692⟩,⟨(R u96 Z1600 96),(R Z5267 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R Z5746 u127 127),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,Z6708,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z175,Z3672,(R Z7052 u74 74),Z175⟩,⟨(R u52 Z999 52),Z4957,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1840,Z5405,Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z6002,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z346,Z3884,(R (R (R Z7246 u25 25) u74 74) u89 89),Z346⟩,⟨(R u32 Z1212 32),Z5068,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z5526,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2997,(R Z6205 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z564,Z4337,Z7500,Z564⟩,⟨(R u96 Z1446 96),Z5173,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,Z5654,Z2236,Z2236⟩,⟨Z3207,Z6437,Z3207,Z3207⟩⟩,⟨⟨Z738,Z4781,Z7780,Z738⟩,⟨(R u32 Z1639 32),Z5314,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2389 112),Z5776,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,Z6780,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z192,Z3760,Z7094,Z192⟩,⟨(R u85 Z1070 85),Z4980,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1881 37),Z5431,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u118 Z2776 118),(R (R Z6057 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z380,Z4016,Z7313,Z380⟩,⟨Z1321,Z5090,Z1321,Z1321⟩,⟨Z2134,Z5574,Z2134,Z2134⟩,⟨(R Z3047 u127 127),(R (R Z6250 u25 25) u89 89),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z621,Z4568,Z7549,Z621⟩,⟨(R Z1515 u89 89),Z5202,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2269 112),Z5681,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R (R Z6525 u25 25) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z772,Z4862,Z772,Z772⟩,⟨(R u96 Z1656 96),Z5335,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R Z5816 u127 127),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3500,Z6817,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3613,Z6946,(R u65 Z62 65)⟩,⟨Z920,Z4922,Z920,Z920⟩,⟨Z1759,(R Z5362 u127 127),Z1759,Z1759⟩,⟨(R u112 Z2477 112),Z5869,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z290,Z3842,(R Z7175 u74 74),Z290⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5013,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1970 118),Z5466,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6114,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z4120 u127 127),Z7401,(R (R Z483 u2 2) u9 9)⟩,⟨Z1380,Z5122,Z1380,Z1380⟩,⟨Z2183,Z5610,Z2183,Z2183⟩,⟨Z3109,Z6344,Z3109,Z3109⟩⟩,⟨⟨(R Z665 u69 69),Z4733,Z7616,(R Z665 u69 69)⟩,⟨(R u96 Z1561 96),Z5252,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z5720,Z2334,Z2334⟩,⟨Z3380,Z6589,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R (R Z6985 u25 25) u89 89),(R u65 Z130 65)⟩,⟨Z968,Z4943,Z968,Z968⟩,⟨Z1812,Z5384,Z1812,Z1812⟩,⟨(R u113 Z2513 113),Z5970,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3869,(R Z7214 u74 74),Z314⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z5053 u127 127),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2045 48),Z5500,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6178 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z547,(R Z4252 u127 127),(R (R Z7441 u25 25) u89 89),Z547⟩,⟨(R u32 Z1414 32),Z5145,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,(R Z5637 u127 127),Z2219,Z2219⟩,⟨(R (R Z3157 u117 117) u127 127),Z6392,(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩⟩,⟨⟨Z697,Z4758,(R (R Z7717 u25 25) u89 89),Z697⟩,⟨(R u96 Z1606 96),Z5287,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z5750,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3430,(R (R Z6720 u25 25) u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z180,Z3697,Z7068,Z180⟩,⟨(R u52 Z1008 52),Z4961,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1851,(R Z5411 u127 127),Z1851,Z1851⟩,⟨(R u52 Z2646 52),Z6024,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3973,(R Z7255 u74 74),(R Z350 u69 69)⟩,⟨(R u32 Z1221 32),(R Z5072 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5542,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3006,(R Z6221 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z590,Z4404,(R (R Z7519 u25 25) u89 89),Z590⟩,⟨(R u96 Z1456 96),Z5183,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,(R Z5662 u127 127),Z2240,Z2240⟩,⟨(R Z3236 u55 55),Z6445,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z742,Z4807,Z742,Z742⟩,⟨(R u96 Z1644 96),Z5319,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R Z5785 u127 127),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,(R (R Z6795 u25 25) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3764,Z7104,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4984,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1891 37),Z5435,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6063,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z392,Z4025,Z7323,Z392⟩,⟨Z1327,Z5095,Z1327,Z1327⟩,⟨Z2145,(R Z5585 u127 127),Z2145,Z2145⟩,⟨(R Z3051 u127 127),Z6257,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z632,Z4589,(R (R Z7578 u25 25) u89 89),Z632⟩,⟨(R u32 Z1522 32),Z5213,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z5693,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,(R (R Z6532 u25 25) u89 89),Z3325,Z3325⟩⟩,⟨⟨Z777,Z4891,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5340,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2458 48),(R Z5837 u127 127),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3506,(R (R Z6836 u25 25) u89 89),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3617,Z6952,(R u65 Z68 65)⟩,⟨Z927,Z4929,Z927,Z927⟩,⟨Z1763,Z5370,Z1763,Z1763⟩,⟨(R u112 Z2481 112),Z5879,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3850,(R Z7189 u74 74),(R Z294 u69 69)⟩,⟨(R u118 Z1140 118),Z5019,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2002 u55 55),Z5473,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2930 113),(R (R Z6128 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z519,Z4132,Z7409,Z519⟩,⟨Z1396,Z5128,Z1396,Z1396⟩,⟨(R Z2187 u74 74),(R Z5616 u127 127),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3119,(R (R Z6358 u25 25) u89 89),Z3119,Z3119⟩⟩,⟨⟨(R Z670 u69 69),Z4738,Z7632,(R Z670 u69 69)⟩,⟨(R u32 Z1576 32),Z5259,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2343 u101 101),Z5733,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3392,Z6600,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3654,Z6994,Z160⟩,⟨(R Z983 u81 81),Z4947,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1817,Z5393,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5977,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3876,(R Z7220 u74 74),(R Z323 u3 3)⟩,⟨Z1191,Z5058,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z5506,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R (R (R Z6190 u25 25) u74 74) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z554,Z4276,Z7460,Z554⟩,⟨(R u32 Z1425 32),Z5152,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,Z5644,Z2228,Z2228⟩,⟨Z3181,Z6400,Z3181,Z3181⟩⟩,⟨⟨(R Z719 u74 74),Z4769,Z7734,(R Z719 u74 74)⟩,⟨(R u32 Z1629 32),Z5303,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),(R Z5760 u127 127),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,Z6739,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z184,Z3704,Z7079,Z184⟩,⟨Z1018,Z4968,Z1018,Z1018⟩,⟨Z1866,(R Z5416 u127 127),Z1866,Z1866⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R Z6034 u74 74),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z356,Z3984,(R Z7277 u74 74),Z356⟩,⟨(R u96 Z1236 96),Z5078,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z5548,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6228 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z611,Z4444,Z7524,Z611⟩,⟨Z1466,Z5188,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z5667,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6495 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z749,Z4839,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5325,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),Z5796,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z6804,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3771,(R (R Z7119 u25 25) u89 89),Z247⟩,⟨(R Z1116 u21 21),Z4991,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5444,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u119 Z2819 119),Z6076,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z404,Z4049,Z7331,Z404⟩,⟨Z1348,(R Z5101 u127 127),Z1348,Z1348⟩,⟨Z2154,Z5591,Z2154,Z2154⟩,⟨Z3081,Z6288,Z3081,Z3081⟩⟩,⟨⟨(R Z640 u9 9),(R Z4620 u127 127),(R (R Z7586 u25 25) u89 89),(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),Z5223,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z5700,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z6541,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4905,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5345,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2463 48),Z5855,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3528,Z6886,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z6918,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4911,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5352,Z1749,Z1749⟩,⟨(R u48 Z2469 48),(R Z5862 u127 127),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z269 u2 2),Z3797,Z7130,(R Z269 u2 2)⟩,⟨(R u85 Z1122 85),Z4996,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1950 u54 54),Z5455,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R u119 (R Z2835 u117 117) 119) u127 127),Z6098,(R (R u119 (R Z2835 u117 117) 119) u127 127),(R (R u119 (R Z2835 u117 117) 119) u127 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4065,(R (R Z7351 u25 25) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5115,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2162,Z5599,Z2162,Z2162⟩,⟨(R Z3100 u116 116),(R (R Z6307 u25 25) u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z648,(R Z4672 u127 127),Z7595,Z648⟩,⟨(R u96 Z1547 96),Z5237,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2312 37),(R Z5707 u127 127),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3341,Z6561,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z6962,(R u65 Z117 65)⟩,⟨(R Z934 u81 81),Z4935,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5375,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z5956,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z299,Z3858,(R Z7201 u74 74),Z299⟩,⟨(R Z1173 u55 55),(R Z5035 u127 127),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2023 119),Z5481,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2958,Z6158,Z2958,Z2958⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4212,Z7416,(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1407 u89 89),Z5135,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2205,(R Z5624 u127 127),Z2205,Z2205⟩,⟨Z3137,Z6363,Z3137,Z3137⟩⟩,⟨⟨Z679,Z4745,(R (R Z7696 u25 25) u89 89),Z679⟩,⟨(R u32 Z1581 32),Z5264,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2348,Z5743,Z2348,Z2348⟩,⟨Z3399,Z6650,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3666,(R Z7046 u74 74),Z172⟩,⟨Z989,Z4954,Z989,Z989⟩,⟨(R u52 Z1826 52),(R Z5402 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z5992,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z335,Z3881,(R (R (R Z7239 u25 25) u74 74) u89 89),Z335⟩,⟨(R u32 Z1206 32),Z5064,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),Z5514,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2994,(R Z6197 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z561,Z4320,Z7494,Z561⟩,⟨(R u96 Z1440 96),Z5167,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,(R Z5651 u127 127),Z2233,Z2233⟩,⟨(R u118 Z3192 118),Z6412,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z735,Z4777,Z7753,Z735⟩,⟨(R u32 Z1636 32),Z5310,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z5771,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3446,Z6765,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z189,Z3756,Z7086,Z189⟩,⟨(R Z1037 u116 116),Z4974,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1875 37),Z5423,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u118 Z2773 118),Z6046,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z377,Z4009,Z7307,Z377⟩,⟨(R u96 Z1245 96),Z5086,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2130,Z5567,Z2130,Z2130⟩,⟨Z3041,Z6240,Z3041,Z3041⟩⟩,⟨⟨(R Z617 u74 74),(R Z4512 u127 127),Z7536,(R Z617 u74 74)⟩,⟨(R u85 Z1506 85),Z5196,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2259 48),Z5674,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3317,(R (R Z6508 u25 25) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z767,Z4859,Z767,Z767⟩,⟨(R u96 Z1653 96),Z5332,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z5810 u127 127),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,Z6811,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z6935 u25 25) u89 89),(R u65 Z27 65)⟩,⟨(R (R Z906 u2 2) u50 50),Z4918,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1753,Z5357,Z1753,Z1753⟩,⟨(R u112 Z2474 112),Z5866,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z287,Z3829,Z7156,Z287⟩,⟨(R u85 Z1127 85),Z5002,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u118 Z1967 118),(R Z5463 u127 127),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2840,Z6110,Z2840,Z2840⟩⟩,⟨⟨Z478,Z4096,Z7397,Z478⟩,⟨Z1369,Z5119,Z1369,Z1369⟩,⟨Z2170,(R Z5607 u127 127),Z2170,Z2170⟩,⟨Z3105,Z6338,Z3105,Z3105⟩⟩,⟨⟨Z656,Z4704,Z7603,Z656⟩,⟨(R u96 Z1558 96),Z5242,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,Z5714,Z2327,Z2327⟩,⟨Z3359,Z6568,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z6970,(R u65 Z127 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4939,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1797,(R Z5381 u127 127),Z1797,Z1797⟩,⟨(R u113 Z2508 113),(R Z5964 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3863,(R Z7208 u74 74),Z308⟩,⟨(R u119 Z1181 119),Z5047,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2039 48),Z5494,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6170 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z4229,(R (R Z7434 u25 25) u89 89),Z542⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨Z2212,Z5632,Z2212,Z2212⟩,⟨(R (R Z3153 u117 117) u127 127),Z6374,(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩⟩,⟨⟨Z693,Z4749,(R (R Z7704 u25 25) u89 89),Z693⟩,⟨(R u96 Z1601 96),Z5272,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),Z5747,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3420,Z6712,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z176,Z3675,Z7055,Z176⟩,⟨Z1001,Z4958,Z1001,Z1001⟩,⟨Z1845,(R Z5407 u127 127),Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6004,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3885,(R (R (R Z7247 u25 25) u74 74) u89 89),(R Z347 u69 69)⟩,⟨(R u32 Z1215 32),Z5069,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z5529,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2998,(R Z6206 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z565,Z4344,(R (R Z7512 u25 25) u89 89),Z565⟩,⟨(R u96 Z1450 96),(R Z5177 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,Z5656,Z2237,Z2237⟩,⟨Z3223,Z6438,Z3223,Z3223⟩⟩,⟨⟨Z739,Z4787,Z7781,Z739⟩,⟨(R u32 Z1640 32),Z5315,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2390 112),Z5781,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R (R Z6782 u25 25) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z193,Z3761,(R (R Z7096 u25 25) u89 89),Z193⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4981,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1885 37),Z5432,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u118 Z2778 118),(R (R Z6058 u25 25) u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z383,Z4017,Z7318,Z383⟩,⟨Z1322,Z5091,Z1322,Z1322⟩,⟨Z2135,(R Z5576 u127 127),Z2135,Z2135⟩,⟨(R Z3048 u127 127),(R (R Z6252 u25 25) u89 89),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z622,Z4572,Z7550,Z622⟩,⟨Z1519,Z5203,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z5683,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R (R Z6526 u25 25) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z773,Z4863,Z773,Z773⟩,⟨(R u96 Z1657 96),Z5336,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z5832,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3501,(R (R Z6829 u25 25) u89 89),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z6948 u25 25) u89 89),(R u65 Z64 65)⟩,⟨Z923,Z4924,Z923,Z923⟩,⟨Z1760,Z5363,Z1760,Z1760⟩,⟨(R u112 Z2478 112),(R Z5870 u127 127),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z291,Z3847,(R (R (R Z7177 u25 25) u74 74) u89 89),Z291⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5014,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z1972 u101 101),Z5467,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u113 Z2921 113),Z6118,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4121,Z7402,(R (R Z484 u2 2) u9 9)⟩,⟨Z1385,Z5124,Z1385,Z1385⟩,⟨(R Z2184 u74 74),Z5611,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3113,Z6349,Z3113,Z3113⟩⟩,⟨⟨(R Z666 u69 69),Z4734,Z7617,(R Z666 u69 69)⟩,⟨Z1572,Z5253,Z1572,Z1572⟩,⟨Z2337,(R Z5724 u127 127),Z2337,Z2337⟩,⟨Z3382,Z6594,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z6989 u25 25) u89 89),Z141⟩,⟨Z971,Z4944,Z971,Z971⟩,⟨Z1813,Z5385,Z1813,Z1813⟩,⟨(R u113 Z2518 113),Z5973,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z320,Z3873,(R (R (R Z7216 u25 25) u74 74) u89 89),Z320⟩,⟨(R u85 Z1188 85),Z5054,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2047 48),(R Z5502 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2973,(R Z6180 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z548,Z4256,(R (R Z7442 u25 25) u89 89),Z548⟩,⟨(R u32 Z1419 32),Z5146,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,Z5638,Z2224,Z2224⟩,⟨Z3158,Z6394,Z3158,Z3158⟩⟩,⟨⟨Z705,Z4760,(R (R Z7730 u25 25) u89 89),Z705⟩,⟨(R Z1624 u127 127),Z5293,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2362 48),(R Z5751 u127 127),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,Z6734,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z181,Z3699,Z7069,Z181⟩,⟨Z1010,(R Z4965 u127 127),Z1010,Z1010⟩,⟨Z1853,Z5413,Z1853,Z1853⟩,⟨(R u52 Z2647 52),Z6026,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3976,(R Z7256 u74 74),(R Z352 u69 69)⟩,⟨(R u96 Z1229 96),Z5073,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5543,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z6222 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z591,Z4424,(R (R Z7520 u25 25) u89 89),Z591⟩,⟨(R u96 Z1457 96),Z5184,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,Z5664,Z2241,Z2241⟩,⟨Z3264,Z6448,Z3264,Z3264⟩⟩,⟨⟨Z746,Z4814,Z746,Z746⟩,⟨(R u96 Z1645 96),Z5320,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),Z5786,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,Z6796,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3765,Z7105,(R u1 Z205 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4985,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5436,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6064,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z398,Z4029,Z7325,Z398⟩,⟨(R Z1328 u25 25),Z5096,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2146,Z5587,Z2146,Z2146⟩,⟨Z3052,Z6260,Z3052,Z3052⟩⟩,⟨⟨Z633,Z4596,(R (R Z7579 u25 25) u89 89),Z633⟩,⟨(R u32 Z1523 32),Z5214,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z5694,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z6533,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4900 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5342,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2460 48),(R Z5849 u127 127),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3510,(R (R Z6837 u25 25) u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3618,Z6957,(R u65 Z71 65)⟩,⟨Z929,Z4931,Z929,Z929⟩,⟨Z1765,Z5371,Z1765,Z1765⟩,⟨(R u112 Z2482 112),(R Z5887 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3852,(R (R (R Z7191 u25 25) u74 74) u89 89),(R Z295 u69 69)⟩,⟨(R u118 Z1141 118),(R Z5020 u127 127),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u119 Z2009 119),Z5474,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2933 113),Z6130,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z522,Z4140,Z7410,Z522⟩,⟨Z1403,Z5129,Z1403,Z1403⟩,⟨(R Z2188 u74 74),Z5617,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3120,(R (R Z6359 u25 25) u89 89),Z3120,Z3120⟩⟩,⟨⟨Z671,Z4741,(R (R Z7688 u25 25) u89 89),Z671⟩,⟨(R u32 Z1577 32),Z5260,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2344,(R Z5737 u127 127),Z2344,Z2344⟩,⟨Z3393,Z6641,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3656,(R Z7039 u74 74),Z161⟩,⟨(R Z984 u81 81),Z4950,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,Z5394,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5978,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3877,(R Z7224 u74 74),(R Z326 u3 3)⟩,⟨(R u119 Z1192 119),Z5060,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2061 112),(R Z5508 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R (R (R Z6192 u25 25) u74 74) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z556,Z4280,Z7488,Z556⟩,⟨(R u32 Z1426 32),Z5158,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,(R Z5646 u127 127),Z2229,Z2229⟩,⟨(R Z3182 u54 54),(R (R Z6406 u25 25) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z720 u74 74),Z4772,Z7738,(R Z720 u74 74)⟩,⟨(R u32 Z1630 32),Z5304,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2376 112),Z5764,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,(R Z6749 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3706,Z7080,Z185⟩,⟨Z1021,Z4969,Z1021,Z1021⟩,⟨(R Z1869 u116 116),(R Z5417 u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z6036 u74 74),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z359,Z3985,(R Z7290 u74 74),Z359⟩,⟨(R u96 Z1238 96),Z5079,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2113,(R Z5550 u127 127),Z2113,Z2113⟩,⟨Z3028,(R Z6230 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R Z612 u74 74),Z4452,Z7528,(R Z612 u74 74)⟩,⟨(R Z1489 u25 25),(R Z5189 u127 127),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2249 48),Z5668,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6496 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z761,Z4843,Z761,Z761⟩,⟨(R u96 Z1649 96),(R Z5326 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z5797,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,Z6805,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z261,Z3773,(R (R Z7121 u25 25) u89 89),Z261⟩,⟨(R (R Z1117 u21 21) u54 54),Z4992,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5445,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u119 Z2820 119),Z6090,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z405,Z4052,(R (R Z7343 u25 25) u89 89),Z405⟩,⟨Z1351,Z5102,Z1351,Z1351⟩,⟨Z2155,Z5592,Z2155,Z2155⟩,⟨Z3082,Z6294,Z3082,Z3082⟩⟩,⟨⟨(R Z643 u9 9),Z4625,(R (R Z7587 u25 25) u89 89),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5224,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R Z5701 u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z6543,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4906,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5346,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2464 48),(R Z5856 u127 127),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3530,Z6888,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z6919,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4912,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5353,Z1750,Z1750⟩,⟨(R u48 Z2471 48),Z5863,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z270 u2 2),Z3799,Z7138,(R Z270 u2 2)⟩,⟨(R u85 Z1124 85),Z4997,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u118 Z1962 118),Z5457,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z6102 u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z471,Z4084,(R (R Z7352 u25 25) u89 89),Z471⟩,⟨(R (R Z1358 u74 74) u89 89),Z5116,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2164,Z5601,Z2164,Z2164⟩,⟨Z3101,(R (R Z6308 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z650,Z4676,Z7596,Z650⟩,⟨(R u96 Z1548 96),Z5238,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2313 37),Z5711,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3351,Z6562,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z6964,(R u65 Z118 65)⟩,⟨Z936,(R Z4936 u127 127),Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5376,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2501 49),Z5958,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z300,Z3859,(R (R (R Z7204 u25 25) u74 74) u89 89),Z300⟩,⟨(R u85 Z1175 85),(R Z5041 u127 127),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2025 u101 101),Z5488,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2959,Z6160,Z2959,Z2959⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4216,Z7420,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1408 u89 89),(R Z5137 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2206,Z5625,Z2206,Z2206⟩,⟨Z3138,Z6364,Z3138,Z3138⟩⟩,⟨⟨Z680,Z4746,(R (R Z7698 u25 25) u89 89),Z680⟩,⟨(R u32 Z1582 32),Z5265,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),Z5744,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3412,Z6652,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z173,Z3668,(R Z7050 u74 74),Z173⟩,⟨Z992,Z4955,Z992,Z992⟩,⟨(R u52 Z1828 52),Z5403,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z5994,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z336,Z3882,(R (R (R Z7241 u25 25) u74 74) u89 89),Z336⟩,⟨(R u32 Z1209 32),Z5066,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R Z5520 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2995,(R Z6198 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z562,Z4332,Z7498,Z562⟩,⟨(R u96 Z1444 96),Z5169,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2234,(R Z5652 u127 127),Z2234,Z2234⟩,⟨(R u118 Z3201 118),Z6416,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z736,Z4778,Z7766,Z736⟩,⟨(R u32 Z1637 32),(R Z5311 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2387 112),(R Z5773 u127 127),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3447,(R (R Z6768 u25 25) u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z190,Z3758,Z7088,Z190⟩,⟨(R Z1040 u116 116),(R Z4978 u127 127),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1879 37),Z5424,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u118 Z2774 118),Z6048,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z378,Z4012,(R (R Z7309 u25 25) u89 89),Z378⟩,⟨(R u96 Z1247 96),(R Z5087 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2131,(R Z5571 u127 127),Z2131,Z2131⟩,⟨Z3045,Z6242,Z3045,Z3045⟩⟩,⟨⟨Z618,Z4536,Z7537,Z618⟩,⟨(R u85 Z1507 85),Z5198,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2260 48),Z5675,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3318,(R (R Z6522 u25 25) u89 89),Z3318,Z3318⟩⟩,⟨⟨Z768,Z4860,Z768,Z768⟩,⟨(R u96 Z1654 96),Z5333,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R Z5813 u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3496,Z6815,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,Z6943,(R u65 Z32 65)⟩,⟨(R (R Z907 u2 2) u50 50),(R Z4920 u127 127),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1754,Z5359,Z1754,Z1754⟩,⟨(R u112 Z2475 112),(R Z5867 u127 127),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z288,Z3830,Z7170,Z288⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5007,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1968,Z5464,Z1968,Z1968⟩,⟨(R (R Z2864 u54 54) u55 55),Z6112,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4100,Z7398,(R (R Z480 u2 2) u9 9)⟩,⟨Z1378,Z5120,Z1378,Z1378⟩,⟨Z2176,Z5608,Z2176,Z2176⟩,⟨Z3107,Z6340,Z3107,Z3107⟩⟩,⟨⟨Z660,(R Z4720 u127 127),Z7604,Z660⟩,⟨(R u96 Z1559 96),Z5247,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,Z5715,Z2328,Z2328⟩,⟨Z3372,Z6574,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R (R Z6982 u25 25) u89 89),(R u65 Z128 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4940,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1798,Z5382,Z1798,Z1798⟩,⟨(R u113 Z2509 113),Z5966,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3866,(R Z7212 u74 74),Z309⟩,⟨(R u85 Z1185 85),Z5048,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2041 48),(R Z5498 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6172 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4232,(R (R Z7435 u25 25) u89 89),Z544⟩,⟨(R Z1412 u89 89),Z5143,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2217,Z5633,Z2217,Z2217⟩,⟨(R (R Z3155 u117 117) u127 127),Z6389,(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨Z694,Z4751,(R (R Z7715 u25 25) u89 89),Z694⟩,⟨(R u96 Z1603 96),Z5280,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z5748,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z6714 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z177,Z3677,(R (R Z7057 u25 25) u89 89),Z177⟩,⟨(R u52 Z1002 52),Z4959,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1846,Z5409,Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6018,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3886,(R Z7248 u74 74),(R Z348 u69 69)⟩,⟨(R u32 Z1218 32),Z5070,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨Z2999,(R Z6207 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z567,Z4352,(R (R Z7513 u25 25) u89 89),Z567⟩,⟨(R u96 Z1451 96),Z5178,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,Z5658,Z2238,Z2238⟩,⟨Z3234,Z6440,Z3234,Z3234⟩⟩,⟨⟨Z740,Z4789,Z7796,Z740⟩,⟨(R u32 Z1642 32),Z5317,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2399,(R Z5782 u127 127),Z2399,Z2399⟩,⟨Z3454,Z6784,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,Z7098,(R u1 Z195 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4982,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u37 Z1886 37),Z5433,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u118 Z2780 118),(R (R Z6059 u25 25) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z385,Z4021,(R (R Z7321 u25 25) u89 89),Z385⟩,⟨Z1324,Z5092,Z1324,Z1324⟩,⟨Z2136,Z5581,Z2136,Z2136⟩,⟨Z3049,Z6254,Z3049,Z3049⟩⟩,⟨⟨Z627,Z4577,Z7551,Z627⟩,⟨(R u32 Z1520 32),Z5208,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z5684,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,(R (R Z6528 u25 25) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z774,(R Z4867 u127 127),Z774,Z774⟩,⟨(R u96 Z1658 96),Z5338,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R Z5834 u127 127),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3503,(R (R Z6830 u25 25) u89 89),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3615,Z6949,(R u65 Z65 65)⟩,⟨Z925,Z4926,Z925,Z925⟩,⟨Z1761,Z5368,Z1761,Z1761⟩,⟨(R u112 Z2479 112),(R Z5871 u127 127),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z292,Z3848,(R Z7186 u74 74),Z292⟩,⟨(R u118 Z1137 118),Z5015,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1977,Z5468,Z1977,Z1977⟩,⟨(R u113 Z2924 113),Z6120,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,Z4124,Z7404,Z512⟩,⟨Z1394,(R Z5126 u127 127),Z1394,Z1394⟩,⟨(R Z2185 u74 74),Z5612,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3114,Z6350,Z3114,Z3114⟩⟩,⟨⟨(R Z668 u69 69),Z4735,Z7630,(R Z668 u69 69)⟩,⟨(R u32 Z1573 32),Z5255,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,Z5726,Z2340,Z2340⟩,⟨Z3384,Z6596,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3649,(R (R Z6990 u25 25) u89 89),Z158⟩,⟨Z972,Z4945,Z972,Z972⟩,⟨Z1814,(R Z5389 u127 127),Z1814,Z1814⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z5974,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z321 u3 3),Z3874,(R Z7217 u74 74),(R Z321 u3 3)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z5056 u127 127),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2048 48),Z5504,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2979,(R Z6182 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z550,Z4264,(R (R Z7443 u25 25) u89 89),Z550⟩,⟨(R u32 Z1420 32),(R Z5147 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,(R Z5642 u127 127),Z2225,Z2225⟩,⟨(R Z3179 u54 54),Z6396,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z706,Z4763,(R (R Z7731 u25 25) u89 89),Z706⟩,⟨(R u32 Z1627 32),Z5298,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),(R Z5752 u127 127),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,Z6735,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z182,Z3701,(R (R Z7071 u25 25) u89 89),Z182⟩,⟨Z1016,Z4966,Z1016,Z1016⟩,⟨Z1857,(R Z5414 u127 127),Z1857,Z1857⟩,⟨(R u52 Z2648 52),Z6030,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z353,Z3977,(R Z7262 u74 74),Z353⟩,⟨(R u96 Z1232 96),Z5075,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5544,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R Z6224 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z599,Z4432,(R (R Z7521 u25 25) u89 89),Z599⟩,⟨(R u96 Z1458 96),Z5185,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z5665,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6493 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z747,Z4816,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5321,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R Z5787 u127 127),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,Z6797,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3767,Z7106,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z4986,Z1095,Z1095⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5437,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6066,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z400,Z4037,Z7329,Z400⟩,⟨(R Z1330 u25 25),Z5097,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2150,Z5588,Z2150,Z2150⟩,⟨(R u52 Z3054 52),Z6268,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z634,Z4600,(R (R Z7581 u25 25) u89 89),Z634⟩,⟨(R u32 Z1530 32),Z5215,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z5695,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,Z6535,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4903 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z5343,Z1712,Z1712⟩,⟨(R u48 Z2461 48),(R Z5851 u127 127),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,(R (R Z6838 u25 25) u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3619,Z6958,(R Z87 u74 74)⟩,⟨(R Z931 u81 81),Z4932,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1770,(R Z5372 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z5946,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z7193 u74 74),(R Z296 u69 69)⟩,⟨Z1148,(R Z5028 u127 127),Z1148,Z1148⟩,⟨(R u119 Z2013 119),Z5475,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2936 113),Z6132,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z531,Z4156,(R (R Z7412 u25 25) u89 89),Z531⟩,⟨Z1404,Z5131,Z1404,Z1404⟩,⟨Z2189,Z5618,Z2189,Z2189⟩,⟨Z3121,(R (R Z6360 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z676,Z4742,(R (R Z7690 u25 25) u89 89),Z676⟩,⟨(R u32 Z1578 32),Z5261,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2345 u101 101),Z5738,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3394,Z6644,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3661,(R Z7040 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z985 u81 81),(R Z4951 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u52 Z1821 52),(R Z5396 u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2556 113),(R (R Z5986 u25 25) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z332,Z3878,(R Z7225 u74 74),Z332⟩,⟨(R u119 Z1193 119),Z5061,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2064 112),Z5511,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R Z6193 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z557,Z4288,(R (R Z7490 u25 25) u89 89),Z557⟩,⟨(R u32 Z1430 32),Z5159,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z5648,Z2230,Z2230⟩,⟨(R Z3184 u54 54),(R (R Z6408 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z721,Z4773,Z7739,Z721⟩,⟨(R u32 Z1632 32),Z5305,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),Z5765,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R Z6750 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3708,Z7081,Z186⟩,⟨Z1027,Z4970,Z1027,Z1027⟩,⟨(R Z1870 u116 116),Z5418,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6038,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z365,Z3988,Z7293,Z365⟩,⟨(R u96 Z1241 96),Z5081,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2115,Z5552,Z2115,Z2115⟩,⟨Z3029,(R Z6232 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R Z613 u74 74),(R Z4468 u127 127),Z7529,(R Z613 u74 74)⟩,⟨(R Z1490 u21 21),Z5190,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2253 48),Z5669,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6498 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z763,Z4846,Z763,Z763⟩,⟨(R u96 Z1650 96),Z5328,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R Z5801 u127 127),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,(R (R Z6807 u25 25) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z262,Z3774,(R (R Z7125 u25 25) u89 89),Z262⟩,⟨(R (R Z1119 u21 21) u54 54),Z4993,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1924,Z5447,Z1924,Z1924⟩,⟨(R u119 Z2823 119),Z6092,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z443 65),Z4053,(R (R Z7344 u25 25) u89 89),(R u65 Z443 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5105,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2156,Z5595,Z2156,Z2156⟩,⟨Z3088,Z6300,Z3088,Z3088⟩⟩,⟨⟨(R Z644 u9 9),Z4652,Z7588,(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),Z5230,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z5702,Z2295,Z2295⟩,⟨Z3335,Z6557,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4907,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5347,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z5857,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3531,(R (R Z6890 u25 25) u89 89),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31504 ok31504)
